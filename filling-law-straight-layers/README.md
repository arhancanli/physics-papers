# No inner shape fills a battery electrode or a heat store by conduction much faster than plain straight layers

A short paper with proofs, five programs and their output.

- `filling-law-straight-layers.pdf`, `.tex`: the paper.
- `programs/bound.py`, `.log`: the ceiling for several driving forces, designs with many tubes that approach it, the exact half-space solution as a test, and a control that must fail.
- `programs/tubes.py`, `.log`: best designs with 1 to 8 separate tubes.
- `programs/fd2d.py`, `.log`: two-dimensional finite differences for a cell with one thin wall of store, with and without the wall, and a control that must exceed the ceiling.
- `programs/cellnumbers.py`, `.log`: graphite and heat-store numbers, and a porous-electrode run with graded electronic conductivity.
- `programs/salttime.py`, `.log`: straight layers with the salt profile building up in time, against the settled profile; pulses; a graded electrode with an instant reaction.
- `verify.sh`: checks `SHA256SUMS`, runs the programs and compares their output with the logs (Python 3 with numpy and scipy, about one minute; `PYTHON=/path/to/python bash verify.sh` chooses the interpreter).

In one sentence: whatever the inner shape, a battery electrode or heat store filled through one face takes up at most 11 per cent more charge in a given time than plain straight layers of half conductor and half store (constant driving force), and about 4 to 5 per cent more with a graphite voltage curve.

Not covered: flowing electrolyte or stirred melt, electrodes with an electronic voltage drop, cells that run below the lithium potential, the first minutes before the salt profile has settled (they add some tenths of a mAh/cm2). The proofs in this paper were made by AI systems; no human specialist has checked them.
