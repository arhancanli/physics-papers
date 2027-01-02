# One coupling turns a magnet into a superconductor: stiffness and field expulsion in an electron model in three dimensions

Paper: `magnet-to-superconductor-stiffness-and-field-expulsion.pdf` (source `magnet-to-superconductor-stiffness-and-field-expulsion.tex`). It continues the folder `magnet-to-superconductor-by-one-coupling`.

**The question.** In the earlier paper the ratio of two couplings, an exchange V_s and a pair hopping V_c, decides whether an electron model orders as an antiferromagnet or as a state of electron pairs. Order of pairs is not yet superconductivity. Does the paired side also resist a twist of its phase, with the flux period h/2e, and does it keep weak magnetic fields out? Does the magnet do none of this?

**What is proved** (cubic lattice of side L, equilibrium only):
- V_c > V_s: a twist theta of the phase of the pairs costs a free energy between about V_c m |theta|^2 L and 0.5401 V_c |theta|^2 L for large L, for all angles up to pi. At zero temperature m is at least 0.0238 for every ratio, and m is positive up to T = 0.087 V_c. The period in the flux is h/2e.
- V_c > V_s: a static magnetic field, uniform or not, with k flux quanta through the torus costs at least a positive constant times |k| L, less a constant times the sum of the squares of the fluxes through the plaquettes. So in the model with a classical field and its usual energy no field enters below some H_0 > 0, for large L. There is no number for H_0.
- V_s > V_c: a twist costs at most 18 V_s L^2 (V_c/V_s)^L, and every weak field enters (version E of the model, in which units with one or three electrons take no part in the couplings, at every temperature; the full model at zero temperature).
- So at zero temperature the stiffness is zero for every V_c < V_s and at least 0.0238 V_c for every V_c > V_s: it jumps.

**How to test it.** In the version of the model in which units with an odd number of electrons take no part, the bound 18 V_s L^2 (V_c/V_s)^L holds for V_c < V_s at every temperature and every even L >= 4. One value above it in a simulation, outside its statistical error, would refute the theorem.

**What is put in by hand.** Exchange and pair hopping are direct couplings; no single electron hops; there is no Coulomb repulsion between pairs; the pairs are singlets across a unit of two sites, with one sign everywhere (the same algebra also describes the two middle orbitals of a square plaquette, and there they are d_{x^2-y^2} pairs); the field is classical and static; the switch is a ratio of two couplings, not the number of electrons. This is no model of a material.

**What is open.** The size of the stiffness exactly at V_c = V_s; a number for H_0; any doping; the second derivative at zero twist; resistance and every motion in time; the full model above zero temperature on the magnet side.

**What was known.** A jump of the stiffness at a first-order change was proved in December 2026 by K. Misaki for another model, where the neighbour of the pairs is a charge order (doi:10.5281/zenodo.25768973). Section 12 of the paper says what is different here and what is weaker.

**Check it.** `./verify.sh` (Python 3 with numpy, scipy and mpmath; a few minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `programs/table.py`: the numbers, in interval arithmetic. `unit.py`, `mirror.py`, `twist.py`, `measure.py`, `cube.py`: floating-point tests on small systems, with cases that must fail. The limits of large L are not tested by any program.

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0, see `LICENSE`.
