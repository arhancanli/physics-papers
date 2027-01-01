# Charge-4e order without pair order, and what flux rings can tell

Paper: `charge-4e-order-without-pair-order.pdf` (source `charge-4e-order-without-pair-order.tex`), 1 January 2027.

**What charge 4e means.** In a superconductor electrons form pairs (charge 2e) and all pairs share one phase. A further state is conceivable: single pairs have no common phase, but groups of two pairs (charge 4e) do. A ring then responds to magnetic flux with the period h/4e in place of h/2e.

**What is proved**, for a square or cubic lattice of islands that hold electron pairs, with charging energy U, a cost D for an odd number of pairs, hopping K of single pairs and J of two pairs at once:
- Ground state, arbitrary background charges: long-range 4e order if 4U/J < 2.41 (square) or 4.82 (cubic); pair correlations fall exponentially and single pairs have an energy gap if D > U + 4dK (d the dimension).
- The ground energy of a ring is periodic in the flux with period h/4e, up to terms that fall exponentially with the circumference.
- The state is reached at every density of pairs (uniform background charge).
- Cubic lattice without background charges and with D = 0: one sample has pair order at low temperature, 4e order without pair order at higher temperature and no order at still higher temperature, if J/K > 2.494/(1 - 0.911 sqrt(U/J)). Between the three ranges nothing is proved.

**What flux rings can tell.** If the energy is even in the flux and the h/4e amplitude exceeds the h/2e amplitude in a single narrow ring, its energy does not have one valley per h/2e. That alone does not exclude pair order: a short pair-ordered ring whose links have a strong second harmonic shows it too (links with E2 = 5 E1: up to 7 links). Only the exponential fall of the ratio (h/2e)/(h/4e) over several circumferences speaks against pair coherence along the rings. Even this fall occurs for a rim one or two islands wide of a pair-ordered material (links with E1 = T, E2 = 4T), so a test also needs more than one width. Table 1 of the paper (page two) lists the cases.

**What is not shown.** The islands hold pairs from the start; the hopping of two pairs at once and the cost D of an odd number of pairs are put in by hand. None of this is derived from electrons. It is a model and makes no statement about any material or published measurement. For electrons that hop one by one only the absence of pair order and the period h/4e are proved; 4e order is open there. Order of charge 4e without pair order was proved before in an exactly solvable electron model (Jin, Li, Zhou, arXiv 2609.24445). Phase models with cos(theta) and cos(2 theta), pairs of pairs in Josephson arrays and the classical case of the comparison with an Ising magnet are earlier work of others, credited on the first pages.

**Check it.** `./verify.sh` (Python 3 with numpy and scipy; some minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `programs/rings.py`: exact diagonalisation of rings of 3 to 6 islands against the theorems, with controls that must fail. `programs/lemmas.py`: the lemmas, also with electrons. `programs/ring_rule.py`: the rules for flux rings and the numbers of the paper. `programs/charge.py`, `programs/phases.py`: two programs written separately.

The proofs in this paper were made by AI systems; no human specialist has checked them.
