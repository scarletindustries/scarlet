//! The programs in the repository.

use std::path::PathBuf;

use scarlet_core::build::Analysis;
use scarlet_types::def::TypeDef;
use scarlet_types::name::TypeName;

use crate::program::TypeDefs;

/// The types of an analysed program.
pub(crate) struct Defs<'a>(pub(crate) &'a Analysis);

impl TypeDefs for Defs<'_> {
    fn type_def(&self, name: &TypeName) -> Option<&TypeDef> {
        let module = self.0.module(name.module())?;
        module.checked.interface.types.get(name.name())
    }
}

/// The programs that are one file.
pub(crate) fn files() -> Vec<PathBuf> {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut files = Vec::new();
    for dir in ["examples", "crates/scarlet/tests/programs"] {
        let all = std::fs::read_dir(root.join(dir)).expect("a directory");
        files.extend(all.map(|f| f.expect("a file").path()));
    }
    let benches = std::fs::read_dir(root.join("benches")).expect("a directory");
    for dir in benches.map(|f| f.expect("a file").path()) {
        if let Some(name) = dir.file_name() {
            files.push(dir.join(name).with_extension("sca"));
        }
    }
    files.retain(|f| f.extension().is_some_and(|e| e == "sca") && f.exists());
    files.sort();
    files
}
