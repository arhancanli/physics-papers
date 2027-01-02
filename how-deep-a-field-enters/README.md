# How deep a weak magnetic field enters a slab of a designed electron model, at every doping

Paper: `how-deep-a-field-enters.pdf` (source `how-deep-a-field-enters.tex`), [DATE], Arhan Canli.

**The question.** A superconductor keeps a weak magnetic field out of its interior. In the theory of F. and H. London (1935) currents run in a thin layer at the surface, and the field enters only to a small depth. That theory assumes how the current answers to the field. Can one prove from a Hamiltonian of electrons that a weak field enters a sample with a surface only to a bounded depth, however thick the sample is?

**The answer, for one designed Hamiltonian** (that of the paper "No magnetic flux in the ground state of a designed electron model below a positive applied field, at every doping", same collection), at temperature zero, for a slab with two open surfaces that is at least as wide as thick, in a field H parallel to the surfaces:

- The depth is the flux inside the slab divided by H and by the area of both surfaces. Let g be the coupling of the currents to their own field. For each g and for the dopings in any closed interval inside (0,1) there are H_0 > 0 and C such that for all 0 < |H| < H_0 and every thickness each state of lowest total energy, of the electrons and the field together, has a depth of at most C lattice constants.
- If g is at most 1, one can take C = C'/g. There is a lower bound of the same order. So the depth lies between two constants times min(n, 1/g) for n layers; for thick slabs it depends on g as London's length does.

**What it is not.** C' and H_0 have no numbers (the proof uses compactness). The only numbers are for doping 1/2 and of the order 1/g^2: for a hopping of 0.1 eV and a lattice constant of 0.4 nm they are 3.2 mm (a mean over field strengths) and 6.5 mm (every state of lowest energy), where London's length is about a tenth of a micrometre. It is not proved where in the slab the flux sits, and no exponential decay; flux lines below H_0 are not excluded, only their total flux is bounded. Only fields parallel to the surfaces, only temperature zero. The field is classical and static. In the model an electron hops only together with a move of a bond electron, and neighbouring cells exchange N electrons or none; the number of electrons is assumed to be a multiple of N. The model describes no material.

**What was known.** J.-B. Bru and W. de Siqueira Pedra (2013) proved, for a pairing of infinite range at low positive temperature and for a sample with a surface, that in the superconducting states of lowest magnetic free energy surface currents cancel the induction in the bulk; the limit is taken on the scale of the sample and gives no depth in lattice constants. D. Goel (doi:10.5281/zenodo.25661112, December 26, 2026) bounds the static linear response to potentials along a lattice axis from below, at all wave vectors orthogonal to it, for electrons with a repulsion only, on a torus. The comparison of two copies, a main tool, goes back to K. Misaki (December 2026). For quantum rotors, which are not electrons, bounds of the order 1/g with numbers are in "Bounds for the depth to which a magnetic field enters a quantum rotor model with a surface" (same collection, December 2026). Sections 1 and 10 of the paper say what is different here and what is weaker.

**Check it.** `./verify.sh` (Python 3 with numpy and scipy, about one minute, below 280 MB; `PYTHON=...` chooses the interpreter). `multiples.py` (integer multiples of a field, the step from electrons to bosons, cut and reflection) and `layers.py` (two copies with weights, locked layers, the depth on small slabs, with an insulator and free fermions as controls) are floating point tests on small systems and are not used in the proofs. They contain false versions that have to fail.

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0, see `LICENSE`.
