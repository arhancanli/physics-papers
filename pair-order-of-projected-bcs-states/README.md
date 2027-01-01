# Pair order survives the Gutzwiller projection for square-summable pair functions

Paper: `pair-order-of-projected-bcs-states.pdf` (source `pair-order-of-projected-bcs-states.tex`), 1 January 2027.

**The question.** Take a paired (BCS) state and delete every configuration in which a lattice site holds two electrons. Anderson proposed this state for the copper oxides in 1987. With a fixed number of electrons, does the pair condensate survive the deletion in an infinitely large sample?

**The answer.** Yes, in every dimension, for every singlet pair function g(r) with a finite sum of |g(r)|^2, whatever its signs or phases. The order equals x^2 exp(s'(x)), with x the number of pairs per site and s the logarithm of the norm per site. There is always order at dopings close enough to 1. Under a mild condition (met by pairs of finite range and by every pair function in the class with the signs of cos p1 - cos p2) it is present at every doping between 0 and 1; at half filling it is absent.

**Explicit.** For nearest-neighbour pairs on the square lattice the pair amplitude per bond lies between 0.122 and 0.224 at doping 0.8 (estimate 0.179) and between 0.0047 and 0.224 at doping 0.2 (estimate 0.085). The bounds are proved, the numbers are rounded floating-point values, the estimates are extrapolations.

**The usual d-wave state of the copper oxides** has its chemical potential inside the band and is fully occupied on part of the zone diagonals. It is covered as soon as the occupation there is kept below 1 - eta, for any eta > 0. Without this cap order is proved only at very low electron density, with an open number of electrons. The exact state at the dopings of the copper oxides is open.

**What is not shown.** Which Hamiltonian or material has this state; superfluid stiffness; critical temperature; the power with which the order vanishes at small doping.

**Check it.** `./verify.sh` (Python 3 with numpy and scipy, one to two minutes, below 200 MB; `PYTHON=...` chooses the interpreter). `programs/check.py` tests every inequality with an independent operator code, with false versions that have to fail; `programs/bounds.py` tests the transfer operator and recomputes the strip rates up to width 6 (`programs/rates.txt` holds widths 3 to 8); `programs/table.py` makes the table; `programs/nodal.py` the numbers for the d-wave states.

**Machine-checked part.** `lean/Core.lean` (Lean 4 with Mathlib) proves three inequalities for abstract bounded operators that the proof uses. The electron part, the limits and the theorems of the paper are not machine-checked.

The proofs in this paper were made by AI systems; no human specialist has checked them.
