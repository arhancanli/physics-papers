# Two independent temperatures in one designed electron model: binding of spins, and order of pairs in finite periodic cubes

Paper: `two-temperatures-spins-and-pairs.pdf` (source `two-temperatures-spins-and-pairs.tex`).

**The question.** In some superconductors signs of binding appear far above the transition. An old picture, due to others, says: the spins bind first, and the missing electrons, which then move as charges without spin, order later. Is there one electron Hamiltonian in which two such temperatures can be proved?

**The answer, for a designed model on the cubic lattice at positive temperature T.** J binds spins, t moves single holes, K is the cost of a Z2 flux.

- The density of unbound spins is at most 16 (1+X)^15 exp(-J/T), at every t, K and every doping up to one half. X is small for T well below J. This is a gradual binding, not a phase transition.
- Pairs are not ordered above T = 8.66 t, for every J, K and doping up to one half.
- At half filling of the holes and T up to 0.6 t the averaged pair correlation is larger than a positive number that does not depend on the volume, in all periodic cubes with an even side of at least 6 and fewer than about exp(4K/T)/9 cells, if J and U are large enough.
- Example t = 1, J = 100, K = 10, U = 60: at most one cell in a hundred has an unbound spin up to T = 13, no pair order above 8.66, order in cubes up to 10^23 cells for T up to 0.6.

**This is not a cuprate.** The gap for spins is put in by hand and is the same everywhere; cuprates have nodes and arcs. The pseudogap of real materials is not explained. Neighbouring cells exchange no electron or two in a move, never one: in this form pairs are built into the model. For electrons that hop as whole pairs, order at T > 0 in infinite volume is proved by others (Section 11 of the paper); here the mobile holes are single. J must be more than about 40 t for a window at half filling.

**What stays open.** Order for infinite volume at fixed K and T > 0. A stiffness below the ordering temperature. A Meissner effect. Samples with a surface. What happens between T = 0.6 t and 8.66 t.

**Check it.** `./verify.sh` (Python 3 with numpy and scipy, a few minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `programs/order_half_filling.py` is part of a proof: it bounds the order of the holes for every even side L >= 6; `programs/order_enclosed.py` repeats it with outward rounding. All other programs are floating-point tests of finite statements; they contain controls that must fail, for example a model with an additional hop of single electrons. A run writes `programs/logs` again, so compare `SHA256SUMS` before it.

One input for dopings below one half is proved in an earlier paper with the help of computer programs. Nothing was checked by a proof assistant.

The proofs in this paper were made by AI systems; no human specialist has checked them.
