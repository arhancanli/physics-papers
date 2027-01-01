# A gapped magnet with Heisenberg exchange only whose ground states choose a chirality: an existence proof

Paper: `chiral-magnet-from-exchange.pdf` (source `chiral-magnet-from-exchange.tex`).

**The question.** Exchange J S_i.S_j looks the same when all spins are reversed. Can a magnet with this interaction only, without spin-orbit coupling and without a term on three spins, have a gapped ground state without magnetic order that nevertheless turns in one sense, left or right?

**What is proved.** There is a translation-invariant magnet of spins 1/2 in the plane, finite range, all J_ij >= 0, with exactly six ground states on all large tori of bounded aspect ratio (up to a splitting smaller than every power of the size) and an energy gap that does not depend on the size. All six are singlets; three have one sign of the scalar chirality S_1.(S_2 x S_3), three the other, and time reversal exchanges them. This is stable under all weak finite-range perturbations that are even under time reversal. An arbitrarily weak field on the chirality leaves three of the six, with a gap that does not become small with the field. The image of a state with one vortex of the underlying soluble model carries half-odd spin.

**What is not proved.** An existence proof: 422 spins per cell, couplings of very different and not computed sizes that have to be tuned accurately, no number for the gap. Exchange statistics of the vortices, Chern number, thermal Hall effect and central charge of the magnet are not proved; three ground states for each sense do not decide whether the phase is non-Abelian. Nothing at positive temperature. Not the kagome magnet, not a material.

**What it rests on.** Three papers of the same collection: `topological-order` (version 2), `su2-spin-liquid`, `spinons-from-heisenberg-exchange`; the second of them rests on a fourth, `yao-kivelson`. All were also written and checked by AI systems only. Numerical work has found spontaneous chirality in kagome magnets with two-spin exchange since 2013; the paper names it.

**Check it.** `./verify.sh` (Python 3 with numpy, about a minute, below 280 MB; `PYTHON=...` chooses the interpreter). `programs/star_torus.py` tests the soluble model: all 4096 levels of one cell, three vortex-free ground states for each chirality on ten tori, zero modes at vortices. `programs/rounds.py` tests the three perturbation rounds on a few sites by exact diagonalisation. `programs/couplings.py` writes down the whole cell and checks 422 spins and J_ij >= 0. Each contains false versions that have to fail. All floating point; no proof uses them.

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0, see `LICENSE`.
