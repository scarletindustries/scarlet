---
default: minor
---

Go to definition in the language server now opens stdlib source in any project, not only inside a clone of the Scarlet repo. The first jump writes the stdlib the compiler was built with to `~/.cache/scarlet/stdlib` (or `$XDG_CACHE_HOME/scarlet/stdlib`), once per compiler version, as read-only files.
