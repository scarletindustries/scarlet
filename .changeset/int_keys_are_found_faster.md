---
default: patch
---

Looking up an Int in a map, and setting one, runs fewer machine instructions, and nothing a program prints changes: a loop that looks one up runs 10% to 20% fewer, and one that sets a key that is already there 20% to 30%. Looking up an Int past 2^50 can cost up to 5% more, and building a map of thousands of Ints up to 2%.
