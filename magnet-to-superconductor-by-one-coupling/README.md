# From antiferromagnet to pair order by one ratio of couplings: order, exclusion and a jump in an electron model in three dimensions

Paper: `magnet-to-superconductor-by-one-coupling.pdf` (source `magnet-to-superconductor-by-one-coupling.tex`). Version 2, 2 January 2027.

**The question.** In the copper oxides and in other materials superconductivity sits next to antiferromagnetism. Zhang proposed in 1997 that the two are directions of one vector with five components: three for the staggered magnetization, two for the amplitude of d-wave pairs. In that theory doping turns the vector. How much of this picture can be proved?

**The model** has units with two orbitals c and d at the points of a cubic lattice, an exchange coupling V_s and a pair hopping V_c, both put in by hand. Two exact readings:
- A: c and d are two sites. The pairs are singlets across them and are not d-wave.
- B: c = (s0 - s2)/sqrt 2 and d = (s1 - s3)/sqrt 2 are the two middle orbitals of a square plaquette with sites 0, 1, 2, 3 and hopping along its four sides. Then the magnet is the usual antiferromagnet of the square lattice with one electron per site, and the pairs are d_{x^2-y^2} pairs: for two different plaquettes the correlation of two bond pairs is exactly +1/4 of the pair correlation for parallel bonds and -1/4 for perpendicular bonds.

**What is proved**, with r the smaller coupling divided by the larger one, V:
- the order that belongs to the stronger coupling has long range at zero temperature for every ratio: the square of the order parameter is at least 0.042, for the antiferromagnet and for the pairs, and it stays positive up to T = 0.19 V;
- the correlation of the weaker kind at distance n (lattice steps) is at most r^n times the correlation of the stronger kind, at every temperature, on every finite lattice with two sublattices, with no free constant;
- so the order jumps at V_s = V_c, and only there both kinds have long range;
- for V_c < V_s any number Q of added pairs together costs at least |Q| V_s min(ln(V_s/V_c), 2), for every size.

**How to test it.** For V_c = V_s/2 the pair correlation at distance 4 must be below 1/16 of the spin correlation. One point above the bound in a simulation, outside its statistical error, would refute the theorem. This is for the version in which units with an odd number of electrons take no part; in its loop form it has only positive weights, so there is no sign problem.

**What is put in by hand.** Exchange and pair hopping are direct couplings. In reading B the plaquettes are fixed, no electron hops between them, there is no Coulomb repulsion, the exchange couples all 16 pairs of sites of neighbouring plaquettes and contains hops along their diagonals that act on the spin, and the density is one electron per site. The switch is the ratio of two couplings, not the number of electrons. The inequality at T > 0 and the cost of added pairs are proved for the version in which units with an odd number of electrons take no part. At T = 0 the inequality holds for the full model too; at T > 0 it is open there, and false if the on-site constant W is negative enough.

**What is not shown.** Pair order away from one electron per site, a stiffness or a Meissner effect, and any statement about copper oxides.

**Changes in version 2.** Two corrections. Version 1 said without condition that the pairs are not d-wave; this is true for units of two sites only, not for plaquettes (reading B, new). Version 1 said that each added pair costs at least V_s min(ln(V_s/V_c), 2); the theorem bounds only the cost of Q pairs together, and the last pair that fills the lattice costs 6 V_c. Better numbers by a shorter step in the proof: 0.042 for both kinds (before: 0.0365 and 0.0238), T = 0.19 V (before: 0.136 and 0.087). New program `programs/plaquette.py`.

**Check it.** `./verify.sh` (Python 3 with numpy, scipy and mpmath; a few minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `programs/electrons.py`, `inequality.py`, `structure.py`, `cube.py`, `plaquette.py`: floating-point tests with cases that must fail. `programs/order_interval.py` (interval arithmetic) and `order_second.py` (another method): the numbers 0.042 and 0.19.

The proofs in this paper were made by AI systems; no human specialist has checked them.
