# The one-body density matrix g of hard-core bosons in the ground state satisfies g^2 >= g entry by entry

Preprint, 1 January 2027. Hard-core bosons that hop on any finite connected graph, with any site energies and no other
interaction (the spin-1/2 quantum XY model), in the ground state with any fixed number N of particles.

**What is proved.** With g_xy = <b*_x b_y>: g_xy <= (g^2)_xy for all sites x, y. So the sum of the squared natural occupations
(on a periodic lattice: sum_k n_k^2) is at least N. For fermions it is at most N in every state. The same inequality holds in
imaginary time; the quotient of its two sides is exactly the mean number of crossings of a random strand with one time slice.
Consequences: sum_x <N+1|b*_x|N>^2 >= 1, and bounds on the charge gap from both sides from the Green function at one
imaginary time, without a fit. On rings also for an attraction -2t <= V <= 0 between neighbours.
On chains the inequality for the sum of squares alone has a short proof by free fermions (Section 1); we know no such proof on other graphs.

**Credit.** The mechanism is that of L. Heeney, M. Lis, K. Ryan, D. Ueltschi, arXiv:2612.37706 (22 December 2026); in substance the
inequality at V = 0 is a case of their dimer theorem which they do not state. Added here: the crossing formula, the ground state
at fixed N, the consequences, the rings.

**What is not proved.** Nothing for V != 0 on other graphs, nor for V > 0 on rings (no violation was seen at |V| = t; at V = 6t
it is false). For cold, large, clean systems the rule is weak: the sum is far above N. In a trap the momentum distribution
is not enough; the matrix g is needed.

The proofs in this paper were made by AI systems; no human specialist has checked them.

## Files
- `hard-core-bosons-g-squared.pdf`, `.tex`: the paper
- `programs/check_slice.py`: the inequality, the sum rule and the gap bounds on random graphs; the crossing formula by sampling; controls
- `programs/check_crossings.py`: the crossing formula in exact integers, by complete enumeration
- `programs/check_rings.py`: the row matrix of the ring, and the exact count with pairing weights
- `programs/gap_example.py`: Table 1
- `programs/momentum_rule.py`: sums of squared occupations for chains, disorder, temperature (Section 5)
- `logs/`: outputs behind the numbers (`mr_A.log` to `mr_E.log`: sections of `momentum_rule.py`)
- `verify.sh`: checksums and all programs (a few minutes; Python 3 with numpy; PYTHON=... selects the interpreter)
- `SHA256SUMS`, `LICENSE`
