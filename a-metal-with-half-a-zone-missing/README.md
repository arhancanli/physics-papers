# A model metal with half a zone missing: one moment per cell plus links equals two moments per cell, four times

Paper: `a-metal-with-half-a-zone-missing.pdf` (source `a-metal-with-half-a-zone-missing.tex`), 1 January 2027.

**The question.** A Kondo lattice has n_c mobile electrons and one localised spin 1/2 per cell. In an ordinary Fermi liquid the localised spins count, and the Fermi surface encloses (n_c + 1)/2 of the Brillouin zone per spin direction, up to integers. A fractionalized Fermi liquid, proposed for the pseudogap state of the copper oxides among others, encloses only n_c/2 and pays with topological order. Is there a model in which this can be proved at zero temperature with a nonzero Kondo coupling?

**The answer.** Yes, a designed one. Theorem 1: every lattice Hamiltonian with two spins 1/2 per cell (electrons, hopping, Kondo coupling, exchange: arbitrary) has a partner with one spin 1/2 per cell and links that carry spins, whose low-energy spectrum is the same, four times on a torus, and the four copies cannot be told apart by anything local, nor split by a local term as long as defects are few. Theorem 2: for one family the whole low-energy spectrum is solved. For every strength of the Kondo coupling the ground state is a metal without broken symmetry, with the charge response of free electrons, a jump Z between 1/4 and 1 in the momentum distribution, and a Fermi surface that encloses n_c/2: half a zone is missing.

**Limits.** The model is designed. The links carry spins of their own. In Theorem 2 the hopping is changed by the spins, and an on-site unitary turns the metal into free electrons. With ordinary hopping Theorem 1 holds, but the metal is proved only on the line J = J' (where Z = 1); off this line it is open. Nothing is shown about a material, about the Heisenberg or Hubbard model, or about temperatures above zero.

**Check it.** `./verify.sh` (Python 3 with numpy and scipy, about two minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `programs/check.py` builds the model with all its links on the square torus with two sites and the two-moment model on rings of three and four sites, in floating point, with false versions that have to fail. `programs/check_torus.py` was written separately from the statements; it tests Theorem 1 (i), (iii), (iv) on the torus with 3 x 2 sites and repeats Theorem 2 on three sites. The logs of our runs are in `programs/logs`.

The proofs in this paper were made by AI systems; no human specialist has checked them.
