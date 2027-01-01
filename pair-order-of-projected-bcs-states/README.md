# Pair order survives the Gutzwiller projection, also for d-wave pairs with nodes

Paper: `pair-order-of-projected-bcs-states.pdf` (source `pair-order-of-projected-bcs-states.tex`), 1 January 2027.

Version 2: the nodal case, open in version 1, is settled for every mean doping (open number) and, at fixed even number, for all but a small share of the electron numbers. It replaces the theorem on very low density. The theorems on square-summable pair functions and the table are unchanged. New programs: `nodes.py`, `doubles.c`, `doubles.sh`. New as well: the machine-checked theorem for nearest-neighbour pairs in `lean/`.

**The question.** Take a paired (BCS) state and delete every configuration in which a lattice site holds two electrons. Anderson proposed this state for the copper oxides in 1987. Does the pair condensate survive the deletion in an infinitely large sample?

**The usual d-wave state of the copper oxides** has node lines and its chemical potential inside the band. Yes: it has long-range pair order at every mean doping strictly between 0 and 1 when the number of electrons is open. With a fixed even number order is proved for all numbers except a share that can be made as small as one likes.

**Pair functions g(r) with a finite sum of |g(r)|^2**, in every dimension and with any signs or phases. Yes at fixed number, always at dopings close enough to 1, and under a mild condition at every doping between 0 and 1. The order equals x^2 exp(s'(x)), with x the number of pairs per site and s the logarithm of the norm per site. At half filling there is none.

**Explicit.** For nearest-neighbour pairs on the square lattice the pair amplitude per bond lies between 0.122 and 0.224 at doping 0.8 (estimate 0.179) and between 0.0047 and 0.224 at doping 0.2 (estimate 0.085). The bounds are proved, the numbers are rounded floating-point values, the estimates are extrapolations.

**What is not shown.** Order means the mean of the pair correlation over all distances, not its value at one distance. For the nodal state the proved constants are tiny, and the lattice has boundary conditions (periodic in one direction, antiperiodic in the other) for which no momentum lies on a node line. No Hamiltonian and no material is named; nothing is said about superfluid stiffness or a critical temperature; the power with which the order vanishes at small doping is open.

**Check it.** `./verify.sh` (Python 3 with numpy and scipy, a few minutes, below 250 MB; `PYTHON=...` chooses the interpreter). `programs/check.py` tests the inequalities with an independent operator code, with false versions that have to fail; `programs/bounds.py` tests the transfer operator and recomputes the strip rates up to width 6 (`programs/rates.txt` holds widths 3 to 8); `programs/table.py` makes the table of bounds; `programs/nodal.py` the numbers for the capped d-wave states; `programs/nodes.py` tests the lemmas on the state with node lines; `programs/doubles.c` is a Monte Carlo illustration (`sh doubles.sh full` in `programs/` makes its table, two to three minutes, needs a C compiler).

**Machine-checked part.** The folder `lean/` (Lean 4 with Mathlib, 13 files, no open step) proves long-range pair order at every doping 0 < delta < 1 for nearest-neighbour pairs with any phase in each direction, the d-wave state included, in every dimension, on tori with sides 2^m, with an explicit (tiny) constant; and no order at delta = 0. See `lean/README.md`. Pair functions of longer range and the state with node lines are not machine-checked.

The proofs in this paper were made by AI systems; no human specialist has checked them.
