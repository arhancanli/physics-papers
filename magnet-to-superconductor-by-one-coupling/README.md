# From antiferromagnet to pair order by one ratio of couplings: order, exclusion and a jump in an electron model in three dimensions

Paper: `magnet-to-superconductor-by-one-coupling.pdf` (source `magnet-to-superconductor-by-one-coupling.tex`).

**The question.** In the copper oxides and in other materials superconductivity sits next to antiferromagnetism. Zhang proposed in 1997 that the two are directions of one vector with five components: three for the staggered magnetization, two for the amplitude of d-wave pairs. In that theory doping turns the vector. How much of this picture can be proved?

**What is proved** for an electron model on units of two sites in the cubic lattice, with an exchange coupling V_s and a pair hopping V_c, both put in by hand, r being the smaller one divided by the larger one, V:
- the order that belongs to the stronger coupling has long range at zero temperature for every ratio: the square of the order parameter is at least 0.0365 (antiferromagnet) or 0.0238 (pairs), and it stays positive up to T = 0.136 V or 0.087 V;
- the correlation of the weaker kind at distance n (lattice steps) is at most r^n times the correlation of the stronger kind, at every temperature, on every finite lattice with two sublattices, with no free constant;
- so the order jumps at V_s = V_c, and only there both kinds have long range;
- for V_c < V_s each added pair costs at least V_s min(ln(V_s/V_c), 2), for every size.

**How to test it.** For V_c = V_s/2 the pair correlation at distance 4 must be below 1/16 of the spin correlation. One point above the bound in a simulation, outside its statistical error, would refute the theorem. This is for the version in which units with an odd number of electrons take no part; in its loop form it has only positive weights, so there is no sign problem.

**What is put in by hand.** Exchange and pair hopping are direct couplings; no single electron hops. The pairs sit across the two sites of a unit and are not d-wave. The switch is the ratio of two couplings, not the number of electrons. The inequality at T > 0 and the cost of a pair are proved for the version in which units with an odd number of electrons take no part. At T = 0 the inequality holds for the full model too; at T > 0 it is open there, and false if the on-site constant W is negative enough.

**What is not shown.** Pair order away from one electron per site, a stiffness or a Meissner effect, and any statement about copper oxides.

**Check it.** `./verify.sh` (Python 3 with numpy, scipy and mpmath; a few minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `programs/electrons.py`, `inequality.py`, `structure.py`, `cube.py`: floating-point tests with cases that must fail. `programs/order_interval.py` (interval arithmetic) and `order_second.py` (another method): the numbers 0.0365, 0.0238, 0.136, 0.087.

The proofs in this paper were made by AI systems; no human specialist has checked them.
