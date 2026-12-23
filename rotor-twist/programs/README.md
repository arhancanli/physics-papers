# Programs

`sh verify_all.sh [python] [processes]` runs all pieces of `pieces.txt`, writes `out/`, and prints ALL VERIFIED only if every piece has
finished, every condition in `judge.py` or in the program itself holds, and every control is refused. Without a working Python with the
packages in `requirements.txt` it stops with FAILED and exit status 1. Running time: about 15 minutes with one process, below 500 MB each.
`logs/` contains the output of one complete run of these files on a Linux machine. Times, memory and last digits differ from machine to machine. Two lines with a message of the Python installation of that machine are left out, and the programs that print their memory in MB print 0 there, because the system call counts in another unit than on macOS.

Names used in comments and output: (M) is inequality (2.3) of the paper, (*) is (3.3), (**) is (5.1). r = U/2J, J = 1.

| program | what it does | used in a proof |
|---|---|---|
| `constants_ball.py` | encloses I_2, I_3, W_3 in ball arithmetic; `control`: wrong thresholds must be refused | yes, (2.2) |
| `constants_walk.py` | the same with integers only, from return probabilities of the simple random walk; `control` as above | yes, (2.2) |
| `table_bound.py` | Table 2, compared with the printed numbers | no |
| `tests/charge_basis.py` | (M), (*), (**), scaling, gaps, truncated correlations, gauge fields; small arrays, charge basis | no |
| `tests/angle_grid.py` | Gaussian domination with a control, scaling, truncated correlations; angles on a grid | no |
| `tests/check1_*.py` | first internal check: searches for violations of (M), (*), (**), Gaussian domination and the comparison theorem, with controls | no |
| `tests/check2_gaps.py` | second internal check: gaps on several graphs, winding probabilities, energies, truncated correlations, gauge fields | no |
| `tests/check2_loops.py` | second internal check: matching and removal of loops on all short sequences of hops; constants; conversions of Section 10.3 | no |
| `montecarlo/worm.c`, `run.py`, `fit.py`, `data/` | the Monte Carlo runs of Section 10.3 and their evaluation | no |
| `montecarlo/check.py` | compiles `worm.c` and compares it with an exact calculation for a ring of three sites | no |

The programs in `charge_basis.py`, `angle_grid.py`, `check1_*` and `check2_*` have separate origins and share no code (`check1_two_sites.py`
uses `check1_thermal.py`). Some of the tests also try offset charges; the paper makes no statement about them. Charges are cut at a finite
value; the effect of the cut was checked where small U makes it matter. `montecarlo/run.py` repeats the long runs:
`cc -O3 -o worm montecarlo/worm.c -lm; python3 montecarlo/run.py ./worm d3` (also `d3b`, `d2`, `d2b`); it reads the load and the free memory of
a macOS machine before each point.
