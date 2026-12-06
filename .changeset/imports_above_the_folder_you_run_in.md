---
default: patch
---

An import that goes up with `../` works when the program is named by a short path, like `scarlet run main.sca`. The `../` that went above the folder the command was run in was left out, so the file was not found.
