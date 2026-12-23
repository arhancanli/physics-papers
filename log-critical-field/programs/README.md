# Programs

| program | what it does |
|---|---|
| `constants.py` | the constants I_2, I_3 in ball arithmetic, Table 1, the example in SI units, the size of the logarithm that the proof needs. `control`: larger ranges of U/J must be refused |
| `scales.py` | gain and cost per octave for one vortex (Figure 1) |
| `cells.py` | adapted cells, excluded and dense cells, cut-off functions, count of the flux (Sections 4 and 6). `control`: cut-offs that vary on the cores must fail |
| `figures.py` | writes the sources of the two figures |
| `tests/labels_one.py` | first set: inequality with one label, disordered block, Green function |
| `tests/labels_two.py`, `tests/averages.py` | second set, written separately: inequality with two labels, variational bound for c_1; block averages, adversary, growing discs |
| `check_paper.py` | compares the logs with the numbers in the paper |
| `verify_all.sh` | runs everything; fails without a working Python |

Only `constants.py` has rigorous error bounds. All other programs are floating-point tests of parts of the proof. They do not prove anything, and they do not
test Theorem 2.1 itself, whose parameters are out of reach. `logs/` holds the reference logs. Memory stays below 300 MB.
