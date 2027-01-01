# A lattice Bose gas in its ground state condenses exactly when one site cannot be known from all the others

A short paper with proofs, four programs and their output.

- `one-covered-site.pdf`, `.tex`: the paper.
- `programs/one_site.py`, `.log`: the infinite free chain from exact determinants, a soluble model of coupled pairs, small square lattices, random mixed states with a control that must fail (Python 3 with numpy).
- `programs/structure.cpp`, `.log`: Monte Carlo for hard-core bosons on the square and the cubic lattice, structure factor and condensate density from the same runs.
- `programs/structure2.cpp`, `.log`: a second Monte Carlo, written independently, for the same numbers; also the covered site seen with 4 to 20 others.
- `programs/window24.cpp`, `.log`: exact ground state of 12 particles on 4 x 6 sites, one covered site, without and with strong repulsion.
- `verify.sh`: checks `SHA256SUMS`, builds and runs all programs (Python 3 with numpy, a C++17 compiler, about ten minutes, below 300 MB).

In one sentence: cover one site in a picture of hard-core lattice bosons in their ground state; there is a condensate exactly when the rest of the picture does not fix what is under the cover, and for every state, also at positive temperature, the error of the best guess and the static structure factor give upper limits of the condensate density.

No new case of condensation is proved. All numbers are in floating point. The proofs in this paper were made by AI systems; no human specialist has checked them.
