# The ceiling for laminar cooling by straight channels is plug flow, and sparse thin tubes along the stream come close to it

A short paper with proofs, five programs and their output.

- `cooling-ceiling-straight-channels.pdf`, `.tex`: the paper.
- `programs/shapes.py`, `.log`: the constant, slots, pipes, thin wires in round cells, random networks, a plane lattice, and a control that must exceed the ceiling.
- `programs/cells.py`, `.log`: plane cells with round wires, best sizes, wall area, Reynolds numbers, equal pumping power, fins and water solved together, low fins, one published cooler, a control.
- `programs/developing.py`, `.log`: entrance region and a viscosity that depends on temperature, a control.
- `programs/convex.py`, `.log`: the lower ceiling for convex passages, a control.
- `programs/nusselt.py`, `.log`: Nusselt number against friction for a constant heat rate, a control.
- `verify.sh`: checks `SHA256SUMS`, runs the programs and compares their output with the logs (Python 3 with numpy and scipy; `PYTHON=/path/to/python bash verify.sh` chooses the interpreter). It takes about two minutes on a laptop and less than 300 MB of memory.

In one sentence: developed laminar flow through straight passages of any cross-sections with walls at one temperature carries away at most 0.6382 times DT A sqrt(k rho c dp/mu); flat slots reach 0.527, sparse thin tubes along the stream 0.57 to 0.61 and 0.638 in the limit; for tall fins on a heated base plain slots already reach 86 per cent of the ceiling; for a constant heat rate Nu is at most f Re/2 for every cross-section (this remark may be known).

Not covered: pins or fins across the stream, wavy or interrupted channels, jets, turbulence. The entrance region and a viscosity that changes along the path are computed, not proved. The proofs in this paper were made by AI systems; no human specialist has checked them.
