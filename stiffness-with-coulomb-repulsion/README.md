# Stiffness, and absence of a weak magnetic field, in a designed electron model with the static Coulomb repulsion between all electrons

Paper: `stiffness-with-coulomb-repulsion.pdf` (source `stiffness-with-coulomb-repulsion.tex`), [DATE].

**The question.** A superconductor resists a turn of its phase (F. and H. London, 1935) and keeps a weak magnetic field out (Meissner and Ochsenfeld, 1933). Electrons repel each other by the long-range Coulomb force. Can these two statements be proved for electrons on a lattice with the static 1/r repulsion between all of them?

**The answer, for one designed model.** The electrons of the papers `pair-order-and-stiffness-from-single-holes` and `pairs-with-coulomb-repulsion` of the same collection, hole density 1/2, temperature zero, torus of even side L. With r = e^2/(4 pi eps_0 eps a t):

* (a) r <= 2.07, Ewald's sum, lowest energy over all states: a flux phi through the torus costs between (2 m(r) - o(1)) t d^2 L and 0.289 t d^2 L, where d is the distance of phi from the multiples of h/2e (as a phase) and m(r) > 0 a certified function; the period is h/2e. The pairs have long-range order for Ewald's sum without a source. The other classes of Z2 flux through the torus cost an energy of order L.
* (b) 0 < r <= 1/2: if the magnetic field has its own classical, static energy, there is an outer field H_0 > 0, independent of L, below which every state of lowest total energy has no field on any face.

**How large is this?** At t = 0.1 eV and a = 0.4 nm, r <= 2.07 needs a background dielectric constant of at least 17.4 and r <= 1/2 of at least 72. No material is claimed to satisfy this. H_0 contains a constant that is finite and was not computed: there is no number for H_0, and none for the size from which the theorems hold.

**What is put in by hand.** The Hamiltonian without the repulsion, with pairs built in; density exactly 1/2; two couplings J and U that are large compared with t and r t (formula (2.2) of the paper); both orbitals of a bond at one place; a fixed uniform background; a static force; a classical static field; a torus without a surface.

**What it is not.** A twist energy is a statement on energies and no proof of a current without resistance. No gap of the spectrum, no positive temperature, no other density, no penetration depth or critical field, not the Hubbard or t-J model, not a material.

**Check it.** `./verify.sh` (Python 3 with numpy and scipy, about three minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `constants.py` computes the numbers of the paper in double precision. `channel.py` tests the measurement and the rotation by exact matrices, `domination.py` the main inequality with fluxes, shifts and static charges on a torus with 16 sites, `balance.py` the whole energy balance on 8 sites with nothing neglected, `stiffness.py` the energy of a twist on 16 sites by exact diagonalisation, `blocks.py` the constants that must not grow with L, and the logarithm that appears without the rotation. All contain false versions that must be refused. Not run by `verify.sh`: `stiffness_mc.c`, a Monte Carlo projection for the twist energy on larger cubes (floating point with statistical errors, a comparison and no proof; the line to compile and run it is at its top). No program can test the limits of large blocks and large L: they rest on the written proof.

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0, see `LICENSE`.
