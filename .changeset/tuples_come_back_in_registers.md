---
default: patch
---

A function that builds a tuple at each of its ends now gives its parts back in registers to a call that takes the tuple apart, so no tuple is made for it. Every other call of it runs as before. nbody, whose `pull` calls itself and gives back a body and an array, makes 1.5 million fewer cells a run, and runs 3.6% fewer machine instructions.
