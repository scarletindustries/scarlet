use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use include_dir::{Dir, File, include_dir};

use super::{SOURCE_EXTENSION, STDLIB_MARKER_FILE};

static STD: Dir = include_dir!("$CARGO_MANIFEST_DIR/src/std");

pub(crate) fn lookup(path: &str) -> Option<&'static str> {
    STD.get_file(format!("{path}.{SOURCE_EXTENSION}"))
        .and_then(|f| f.contents_utf8())
}

/// Every module the embedded stdlib holds, by the path an import names it
/// with: `scarlet`, `scarlet/string`, `scarlet/net/tls`, ...
pub(crate) fn module_paths() -> Vec<super::ModulePath> {
    let mut out: Vec<super::ModulePath> = STD
        .find(&format!("**/*.{SOURCE_EXTENSION}"))
        .into_iter()
        .flatten()
        .filter_map(|entry| entry.as_file())
        .filter_map(|file| {
            let path = file.path().with_extension("");
            let path = path.to_str()?;
            Some(path.split('/').map(str::to_string).collect())
        })
        .collect();
    out.sort();
    out
}

/// Writes the embedded tree to `<cache>/<hash>/src/std` and returns that
/// directory, canonicalized. The hash is of what the tree holds, so each build of the
/// compiler gets its own copy, and a copy already there is used as it is.
///
/// The tree is written to a staging directory and renamed into place, so a
/// tree under its final name is always whole, even when two servers write it
/// at once. Its files are read-only, because the compiler never reads them:
/// an edit there would change nothing.
pub(crate) fn write_out(cache: &Path) -> io::Result<PathBuf> {
    let files = embedded_files();
    let name = format!("{:016x}", fingerprint(&files));
    let tree = cache.join(&name);
    let std_dir = tree.join("src").join("std");
    let marker = std_dir.join(STDLIB_MARKER_FILE);
    if marker.is_file() {
        return std_dir.canonicalize();
    }

    fs::create_dir_all(cache)?;
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let staging = cache.join(format!(
        ".{name}-{}-{}",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let written = write_tree(&staging.join("src").join("std"), &files).and_then(|()| {
        // A tree goes into place whole, so one with no marker was damaged
        // after. It can't be used, and it would block the rename.
        if tree.exists() && !marker.is_file() {
            let _ = fs::remove_dir_all(&tree);
        }
        fs::rename(&staging, &tree)
    });
    let _ = fs::remove_dir_all(&staging);
    match written {
        Ok(()) => {}
        // Another server renamed its copy into place first.
        Err(_) if marker.is_file() => {}
        Err(e) => return Err(e),
    }
    // The spelling `find_stdlib_root` gives from inside the tree, so a file
    // reached either way has one URI.
    std_dir.canonicalize()
}

/// Every file in the embedded tree, the marker included, sorted by path.
fn embedded_files() -> Vec<&'static File<'static>> {
    fn walk(dir: &'static Dir<'static>, out: &mut Vec<&'static File<'static>>) {
        out.extend(dir.files());
        for d in dir.dirs() {
            walk(d, out);
        }
    }
    let mut out = Vec::new();
    walk(&STD, &mut out);
    out.sort_by_key(|f| f.path());
    out
}

/// FNV-1a over each file's path and contents. It has to be the same in every
/// build of the compiler, which `std`'s hashers don't promise.
fn fingerprint(files: &[&File<'_>]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mut eat = |bytes: &[u8]| {
        for &b in bytes {
            h ^= u64::from(b);
            h = h.wrapping_mul(0x0100_0000_01b3);
        }
    };
    for f in files {
        let path = f.path().to_string_lossy();
        eat(&(path.len() as u64).to_le_bytes());
        eat(path.as_bytes());
        eat(&(f.contents().len() as u64).to_le_bytes());
        eat(f.contents());
    }
    h
}

fn write_tree(root: &Path, files: &[&File<'_>]) -> io::Result<()> {
    for f in files {
        let path = root.join(f.path());
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&path, f.contents())?;
        let mut perms = fs::metadata(&path)?.permissions();
        perms.set_readonly(true);
        fs::set_permissions(&path, perms)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests;
