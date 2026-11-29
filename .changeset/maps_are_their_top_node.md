---
default: patch
---

A map takes one cell fewer, and its operations are a little cheaper. In machine instructions and with Int keys, a lookup is 3% to 4% cheaper, a set of a key that a map has 2% to 4%, a new key and its delete 2% to 4%, a set of a map that something else holds 1% to 9% and a delete from one 1% to 13%. A set of an empty map that something else holds is 22% cheaper. With String keys they save about as many instructions, which is a smaller share. `map::from_list` is 1% to 3% cheaper, `==` of two maps that are equal 1% to 75% and mostly more the smaller they are, and `map::size` 1%. An empty map that nothing is put in takes two words more and is 3% to 5% dearer to make and give up, and a delete from an empty map is 1% to 7% dearer. `scarlet run --counters` counts fewer cells. What a program prints and the order of a map's entries do not change.
