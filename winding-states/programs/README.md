# Programs

`sh verify_all.sh [python] [logs]` ends with `ALL VERIFIED` and status 0, or with `FAILED` and a non-zero status. It also fails if there is no
Python interpreter, if a package is missing, if a program crashes, if a control that must fail does not fail, or if a number in the paper is not
the number in the logs. Python 3.9 or later with the packages in `requirements.txt`; one thread; below 300 MB; about 5 minutes. Without `logs` the
new logs are written to `out/`. Everything is floating point.

| program | what it does |
|---|---|
| `table_one.py` | Table 2 (finite rings) with a search for good parameters; Table 1 (smallest N/L) by root finding |
| `table_two.py` | the same numbers again: I from Bessel functions, the cost of the twist from its analytic bound, a search on a grid |
| `table_parameters.txt` | the parameters of the rows of Table 2 |
| `partb_sizes_one.py`, `partb_sizes_two.py` | equal sides: the sizes n and L; vortices with wide cores | <!-- part B -->
| `check_paper.py` | reads the logs, checks tests and controls, compares the numbers with the paper; with `control` it must refuse a changed number |
| `partb_check.py` | the same for the section on equal sides | <!-- part B -->

`tests/`: two sets, `one_*` and `two_*`, written separately from the statements of the theorems. No set uses code of the other.

| test | content | control that must fail |
|---|---|---|
| `one_operators.py` | one slab, and the twist inequality, as operator inequalities on rings of 4 and 6 rotors | half of the cost |
| `one_labels.py` | all slabs at once, with the gradient term, on a ring of 4 rotors | no gradient term, 0.3 of the cost |
| `one_tail.py` | tail of all low states and the rate, a particle on a circle | 1.8 times the slope, higher energies |
| `two_winding.py` | what the winding number of the slab means measures, d = 2 | - |
| `two_rotors4.py` | tail and rate for a ring of 4 rotors, all angles | twice the slope |
| `two_torus44.py` | one slab on a torus of 4 x 4 rotors, charges -1, 0, 1 | half of the cost |
| `two_action.py` | paths in the space of angles that would refute the exponent | - |
| `two_grid.py` | the tail with a Fourier derivative, which is not local | the whole Fourier version |
| `partb_one_cube.py` | equal sides: measuring all block means, geometry of Y, twists, a vortex pair, six rotors | larger factor; 0.3 of the cost | <!-- part B -->
| `partb_two_operators.py` | equal sides: the same matrix with shuffled blocks, twists | - | <!-- part B -->
| `partb_two_saddle.py` | equal sides: the pass between the windings 0 and 1 for the classical functional | g = 0.1 and g = 0.001 at n = 16 | <!-- part B -->

`logs/` contains the reference logs; the programs were run one by one.
