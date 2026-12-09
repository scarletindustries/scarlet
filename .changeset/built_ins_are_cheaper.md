---
default: patch
---

`string::split`, `string::contains` and `string::replace` search short strings a word at a time, and they and about twenty other built-in functions run fewer machine instructions. Nothing a program prints changes. The strings benchmark runs 10% fewer and parsing JSON 4.5%.
