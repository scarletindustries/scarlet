---
default: patch
---

`map::set` and `map::delete` are cheaper. In machine instructions and with Int keys, a set of a key that a map has is 3% to 20% cheaper, a new key and its delete 17% to 28%, a delete of a key that is not there 11% to 27%, most in large maps, and an edit of a map that something else holds 3% to 33%. With String keys and keys that are constructors an edit saves about as many instructions, which is a smaller share of what it costs: from nothing or 2% for a constructor in a small map to 23% for a String in a large one. `map::from_list` is 11% to 20% cheaper, `map::merge` 1% to 16% and `map::filter` 2% to 14%, but for one that keeps nothing. Setting a key of a map that something else holds and deleting it from the result again, over and over, no longer makes the map take more room each time. An edit of a map takes the same little stack however deep the map is. What a program prints and the order of a map's entries do not change.
