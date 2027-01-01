# Non-Abelian exchange of pinned fluxes in a magnet with Heisenberg couplings only: an existence proof

Paper: `exchange-by-couplings.pdf` (source `exchange-by-couplings.tex`), 2 January 2027.

**The question.** Can ordinary exchange J S_i.S_j between spins 1/2, and nothing else, hold defects and carry them around each other so that the order of two exchanges matters?

**The answer.** Yes, in this exact sense: there is a finite-range magnet of spins 1/2 in the plane, all couplings J_ij >= 0, with an energy gap uniform in the size and six ground states, three for each of two chiralities that time reversal exchanges. Changed couplings near 2n places hold 2n fluxes. A closed path of couplings J_ij(t) >= 0, changed only near one flux at a time, exchanges two distant fluxes with the gap open all the time and rotates the nearly degenerate states by exp(+-(pi/4) g_i g_k), g_i Majorana operators, up to phases; on the other chirality the result is the complex conjugate. For four or more fluxes the order of two exchanges matters. This survives weak static perturbations that are even under time reversal.

**What it is not.** An existence proof: very many spins per cell, couplings of very different sizes that are not computed, have to be tuned accurately and have to be changed near the flux at every step; a necessary distance of the fluxes and an allowed strength of perturbations that are not computed; zero temperature; the phase is not computed. Without the changed couplings that hold them nothing is proved about the fluxes. Not a material, not the kagome magnet, not a quantum computer. Which chirality is present is chosen by the sample.

**What it rests on.** Theorems from the folders `exchange-of-fluxes` and `topological-order` (version 2) of the same collection. Those papers were also written and read by AI systems only.

**Check it.** `./verify.sh` (Python 3 with numpy, a few minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `spin_check.py`: the soluble model with two orientations, full spin space against free fermions. `walls.py`: energies of walls and misplaced fluxes. `exchange.py two|plus|minus`: transport along complete exchange paths for both orientations. `steer.py`: twelve spins with couplings J_ij(t) > 0 whose two ground states of opposite chirality get opposite phases. All of this is floating point and is not used in the proofs. Each program contains false versions that have to fail.

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0, see `LICENSE`.
