# Electrons that only repel each other expel a weak magnetic field: a proof at temperature zero for a designed crystal, with the field on every face

Paper: `meissner-from-repulsion.pdf` (source `meissner-from-repulsion.tex`), [DATE], Arhan Canli.

**The question.** A superconductor expels a weak magnetic field. In the familiar theory the cause is an attraction between electrons. Is there a Hamiltonian of electrons whose only interaction is a repulsion, and for which one can prove that in a weak applied field the state of lowest energy of electrons and field together contains no field at all, also not in the small rings of sites inside a unit cell?

**The answer, for one designed crystal**, at temperature zero, on a torus. The cells are pairs of weakly coupled square plaquettes with a repulsion U on each site; U = 2 in units of the hopping in a plaquette. The field is classical and static, has its own energy, and is a real number on every face of the crystal. Let g be the coupling of the currents to their own field.

- There is a threshold g_cell > 0, a number of one cell, such that for g < g_cell and a small enough hopping between cells every applied field below some H_0 > 0 is expelled: the field of lowest total energy is 0 on every face, for every size of the crystal above a fixed one.
- For g > g_cell this is false: ring currents flow in a positive fraction of the cells.
- For weakly coupled plaquettes g_cell^2 tends to 0.1716. For a lattice constant of 0.4 nm and a hopping of 0.4 eV one has g^2 of about 0.00007 (an estimate). This compares one number only; it does not say that a real crystal satisfies the other conditions.
- Under the symmetries of a plaquette the pairs behave like a d wave.

**What is put in by hand.** Site energies that alternate from cell to cell, are exact mirror images of each other, and are tuned within a window of a width proportional to the square of the hopping between cells (outside it we expect an insulator); real signs of the hops with the product -1 around every square that contains a hop between cells; hops between cells only between equivalent sites; one electron per site on average.

**What it is not.** There are no numbers for the largest hopping between cells and for H_0; the proof would give only extremely small ones. Nothing is proved above temperature zero, for a body with a surface, or for the Hubbard model with equal hopping everywhere. The crystal describes no material.

**What was known.** S. Cao (doi:10.5281/zenodo.25488484) and D. Goel (hexagon:2612.08798; doi:10.5281/zenodo.25747378), both December 2026, treat crystals of the same kind and prove order, stiffness, a lower bound for the static linear response to potentials along a lattice axis, and flux quantization; the flux through single cells is neglected there, and the field has no energy of its own; the coupling to a field with its own energy, also inside the cells, in order to prove a decay of the field in a slab, is named there as an open question. Here this coupling is treated for weak fields on a torus at temperature zero; the decay, the depth and strong fields stay open. K. Misaki (hexagon:2612.11615, December 2026) proves order and stiffness of d-wave pairs in other crystals of plaquettes. Our earlier paper `no-flux-electrons` (same collection), of which Sections 4 to 13 are used in the proof, treats other designed blocks, some with a repulsion only, without a field inside a block. Section 12 of the paper says what is new here.

**Check it.** `./verify.sh` (Python 3 with numpy, scipy and python-flint, about six minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `cert_cell.py`, `cert_ring.py` and, written separately, `cell2.py`, `ring2.py` compute the numbers of the cell with proved error bounds. `price2.py`, `mirror2.py`, `tests.py`, `lemmaU.py`, `uniform_flux.py` and `spins_price.py` are floating point tests on small systems that are not used in the proofs; they contain false versions that have to fail.

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0, see `LICENSE`.
