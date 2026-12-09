---
default: patch
---

A record that is read several times and then updated, as in `Body(..b, x: b.x + b.vx, y: b.y + b.vy)`, is taken apart once and made again, where each read and the update were an instruction. Nothing a program prints changes. nbody runs 11% fewer machine instructions and towers 7%. `scarlet run --counters` counts a cell that is made where the record was written in place.
