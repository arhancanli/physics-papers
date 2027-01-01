# Two readings on a film cannot both be falsely zero

Paper: `two-readings-cannot-both-be-false.pdf` (source `two-readings-cannot-both-be-false.tex`), 1 January 2027.

Four contacts on the rim of a flat film give two resistance readings, one for each pairing of neighbours. One of them can be falsely zero in an ordinary inhomogeneous film. Both together cannot.

**Proved by hand**
1. For every flat film (patches, strain, holes) with smallest local sheet resistance r_min: exp(-pi R1/r_min) + exp(-pi R2/r_min) <= 1. If both readings are at most R, some place has a sheet resistance of at most 4.54 R (point contacts; real electrodes: item 4). Without holes the van der Pauw value is also at most the largest local sheet resistance.
2. Both readings are exactly zero if and only if one connected zero-resistance region touches the rim between every two neighbouring contacts (film without holes; networks with holes as well).
3. The exact effect of one zero-resistance island in a uniform film.
4. An error bound for electrodes at the ends of arms: at most 1.4e-7 of the sheet resistance of the arms if they are three times as long as wide. It has to be added to R.
5. The trap: a uniform square plate of a layered normal metal with contacts at its corners, alternately on top and bottom can show zero in both readings.
6. In a magnetic field in the plane: current jetting can lower one reading, not the van der Pauw value of a plate that is uniform without field. For a plate that is not uniform this fails.

**Not monotone.** The van der Pauw value can fall although no local value falls (computed, two meshes). Every temperature is a separate statement; slopes and ratios of the value prove nothing about the local values.

**Not proved.** Nothing about the Meissner effect, a critical current or the whole sample. Small readings that are not exactly zero do not prove a continuous path. Thick or layered samples outside the stated condition are excluded.

The proofs in this paper were made by AI systems; no human specialist has checked them.

**Programs.** `programs/verify.sh` runs eight checks in less than a minute (python3 with numpy and scipy; set PYTHON to choose the interpreter). Each prints PASSED or FAILED and contains controls that must fail. `programs/figure.py` draws the figure (needs matplotlib). The `.log` files are the output of the last run.

Licence: CC BY 4.0, see `LICENSE`.
