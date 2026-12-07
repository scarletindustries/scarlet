use super::STD;
use crate::formatter::{FormatResult, format};

/// People read the stdlib to learn how Scarlet is written, so it stays
/// exactly as `scarlet fmt` writes it.
#[test]
fn the_stdlib_is_formatted() {
    let unformatted: Vec<String> = STD
        .find("**/*.sca")
        .into_iter()
        .flatten()
        .filter_map(|entry| entry.as_file())
        .filter(|file| {
            let src = file.contents_utf8().unwrap_or_default();
            !matches!(format(src), FormatResult::Formatted { output } if output == src)
        })
        .map(|file| file.path().display().to_string())
        .collect();
    assert!(
        unformatted.is_empty(),
        "not formatted; run `scarlet fmt crates/scarlet_core/src/std`: {unformatted:?}"
    );
}

fn unique_cache(tag: &str) -> std::path::PathBuf {
    use std::sync::atomic::{AtomicU64, Ordering};
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let d = std::env::temp_dir().join(format!(
        "al_stdcache_{tag}_{}_{}",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = std::fs::remove_dir_all(&d);
    d
}

/// The tree written out is the embedded one, file for file, and a file in it
/// is found as the stdlib module it holds.
#[test]
fn write_out_writes_the_embedded_tree() {
    let cache = unique_cache("tree");
    let std_dir = super::write_out(&cache).expect("write the stdlib out");
    assert!(std_dir.ends_with("src/std"), "{}", std_dir.display());

    for file in super::embedded_files() {
        let on_disk = std::fs::read(std_dir.join(file.path())).expect("each file is written");
        assert_eq!(on_disk, file.contents(), "{}", file.path().display());
    }

    let array = std_dir.join("scarlet/array.sca");
    assert!(std::fs::metadata(&array).unwrap().permissions().readonly());
    assert_eq!(
        crate::module::detect_stdlib_module(&array),
        Some(vec!["scarlet".to_string(), "array".to_string()])
    );
}

/// A second write finds the first in place, and nothing is left staged.
#[test]
fn write_out_reuses_a_tree_already_there() {
    let cache = unique_cache("reuse");
    let first = super::write_out(&cache).unwrap();
    let second = super::write_out(&cache).unwrap();
    assert_eq!(first, second);
    let entries: Vec<_> = std::fs::read_dir(&cache)
        .unwrap()
        .map(|e| e.unwrap().file_name())
        .collect();
    assert_eq!(entries.len(), 1, "only the tree itself: {entries:?}");
}

/// A tree that lost its marker is written again.
#[test]
fn write_out_replaces_a_damaged_tree() {
    let cache = unique_cache("damaged");
    let std_dir = super::write_out(&cache).unwrap();
    let marker = std_dir.join(super::STDLIB_MARKER_FILE);
    std::fs::remove_file(&marker).unwrap();
    assert_eq!(super::write_out(&cache).unwrap(), std_dir);
    assert!(marker.is_file());
}
