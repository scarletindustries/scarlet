---
default: patch
---

Reading a `const` costs less, and nothing a program prints changes. One that is a number, a string or a constructor with no fields costs the same as writing it out, and any other is read without being counted where it is only looked at: a loop that reads a letter out of a const array runs about 5% fewer machine instructions.
