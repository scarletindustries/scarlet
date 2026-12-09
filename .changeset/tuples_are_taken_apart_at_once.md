---
default: patch
---

Taking a tuple apart, as in `(value, rest) = parse(text)`, is one instruction where it was one for each part. Nothing a program prints changes. Parsing the JSON benchmark runs 6.5% fewer machine instructions. A loop over an array of triples that reads two of the three and leaves the array whole takes up to 3% more.
