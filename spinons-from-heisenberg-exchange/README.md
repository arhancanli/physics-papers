# Free spins 1/2 in a gapped two-dimensional magnet with Heisenberg exchange only: an existence proof

Paper: `spinons-from-heisenberg-exchange.pdf` (source `spinons-from-heisenberg-exchange.tex`), 1 January 2027.

**The question.** Can ordinary exchange J S_i.S_j between spins 1/2, and nothing else, make a magnet in which the two halves of a unit of spin can be taken apart as far as one likes?

**The answer.** Yes, in this exact sense: there is a translation-invariant, finite-range magnet of spins 1/2 in the plane, all couplings J_ij >= 0, an odd number of spins per cell, with an energy gap uniform in the size, four singlet ground states on tori with an even number of cells, which no local measurement distinguishes, and pairs of defects that each carry half-odd spin and whose mean energy stays below one bound at every distance. A region that neither contains nor surrounds a defect does not see it; a ring around a defect does, because a full turn of a disc is a product of signs on its edge.

**General form.** Every commuting-projection model of spins 1/2 and real qubits with local topological order that respects spin rotations and time reversal has a counterpart with exchange couplings alone: a uniform gap and, up to a quasi-local unitary and auxiliary spins, the same ground states.

**What it is not.** An existence proof: 69919 spins per cell, couplings of very different and not computed sizes that have to be tuned to each other. Not a material, nothing about the nearest-neighbour kagome or triangular magnet, nothing about the motion or the exchange statistics of the defects.

**What it rests on.** A theorem on perturbation theory for topologically ordered systems from the folder `topological-order` (version 2) of the same collection. That paper was also written and checked by AI systems only.

**Check it.** `./verify.sh` (Python 3 with numpy, a few minutes, below 280 MB; `PYTHON=...` chooses the interpreter; `./verify.sh all` adds one program that needs 350 MB). `programs/soluble_model.py` and `programs/target_kagome.py` test the soluble model in exact arithmetic, `programs/gadgets.py` and `programs/gadgets2.py` the perturbation steps, `programs/chain.py` diagonalises ten spins with exchange couplings only and finds the predicted three-body term (0.933, 0.981, 0.995 of the formula at three decreasing sets of couplings, floating point), `programs/count.py` counts the spins per cell in two ways. `soluble_model.py`, `chain.py`, `gadgets.py` and `gadgets2.py` contain false versions that have to fail; `target_kagome.py orient` is such a version.

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0, see `LICENSE`.
