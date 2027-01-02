# Doping this magnet does not make it a superconductor: two phases side by side in an electron model with weak pair hopping

Paper: `doping-a-magnet-two-phases-no-pairs.pdf` (source `doping-a-magnet-two-phases-no-pairs.tex`). It continues the folder `magnet-to-superconductor-by-one-coupling`.

**The question.** Many superconductors are made by doping an antiferromagnet. Does doping a magnet make it a superconductor? Zhang proposed in 1997 that magnet and superconductor are two directions of one vector, and that doping makes this vector flop from one to the other, in a jump or, for other parameters, through a phase with both orders.

**What is proved** for an electron model on units of two sites in the cubic lattice, with an exchange coupling V_s and a pair hopping V_c, both put in by hand, at zero temperature and for V_c at most V_s/15:
- to add Q pairs of electrons to the undoped magnet costs at least Q times g, where g is the energy that one unit gains in this magnet (3.07 V_s to 3.47 V_s); this holds for the sum, the last pair alone costs only 6 V_c;
- as the chemical potential mu grows, the density jumps at 2 mu = g from one electron per site to a completely filled lattice (at 2 mu = -g to an empty one); no density in between occurs;
- at a fixed doping the energy is that of the undoped magnet beside a completely filled region, up to a term of the order of a surface (bounded from both sides), and almost all added electrons are in completely filled regions;
- no state near the lowest energy has long-range order of the singlet pairs that hop, at any doping.

So this is a negative result for superconductivity: with weak pair hopping doping does **not** give it in this model. The same model orders its pairs without doping if V_c is larger than V_s.

**What is open.** V_c between 0.0667 V_s and 0.6031 V_s. For V_c of 0.6031 V_s and more the statements on the energy are false. Conjecture, not proved: the limit is where 6 V_c equals g, near 0.53 V_s. Test: a simulation (no sign problem) should show the jump from 2 to 4 electrons per unit at V_c = 0.45 V_s near 2 mu = 3.18 V_s, and densities between 2 and 4 at V_c = 0.60 V_s.

**What is put in by hand.** Exchange and pair hopping are direct couplings; no single electron hops; no Coulomb repulsion (a long-range one, as in real materials, would forbid large filled regions); units with one or three electrons take no part. No material is described.

**Closest earlier work.** D. Goel (24 December 2026, doi:10.5281/zenodo.25589225) proved the same kind of separation, magnet beside an empty lattice at every density, for the t-J model with strong exchange, where single electrons hop, before this paper; that the holes lie in few large clusters is shown there too, which says more about the second phase than is shown here. New here: pairs that hop, charge that fluctuates in the magnet, and the absence of pair order.

**Check it.** `./verify.sh` (Python 3 with numpy and scipy; some minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `programs/constants.py`: the two computed numbers of the proof and its condition, in exact integers and fractions. `programs/constants_second.py`: the same numbers in another way, floating point. `programs/small.py`: exact energies of rings and of a cube of 8 units against the theorems, with cases that must fail.

The proofs in this paper were made by AI systems; no human specialist has checked them.
