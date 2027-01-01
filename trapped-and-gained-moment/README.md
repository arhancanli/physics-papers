# Trapped and gained magnetic moment in magnets and superconductors

A short paper with complete proofs, two programs, their output and the readings from published figures.

- `trapped-and-gained-moment.pdf`, `.tex`: the paper.
- `programs/check_theorems.py`, `.log`: tests of all theorems on random examples, with controls that must fail.
- `programs/data_numbers.py`, `.log`: all numbers of the data section, from `readings/h3s_readings.json`.
- `readings/h3s_readings.json`: values read from Figures 1a, 1d and 2a of arXiv 2206.14108, by program, a second time by eye, and a third time by an independent program.
- `verify.sh`: checks `SHA256SUMS` and runs both programs (Python 3 with numpy).

In one sentence: a magnet whose units only help each other cannot keep more moment after the field is removed than the same sample shows with the field left on; the two usual curves of trapped moment cannot decide between a magnet and a superconductor, whatever the sample, if ZFC(H) <= FC(H/2).

Published data on H3S at 172.5 K and 4 mT: undecided (trapped over the ceiling of the gained moment: 1.4, and 1.1 at the worst corner). The background of the cell is not known well enough, and moments that exist above the transition and only freeze there fit the curves as well. The paper says what a measurement needs in order to decide. It does not prove superconductivity, or its absence.

Raw files not used: the raw loops of the same sample that its authors made public were not downloaded or evaluated; all numbers are readings from figures. The proofs in this paper were made by AI systems; no human specialist has checked them.
