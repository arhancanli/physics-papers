# Weak magnetic fields stay out above zero temperature: a proof for a designed model of electron pairs in a classical static field

Paper: `field-expulsion-above-zero-temperature.pdf` (source `field-expulsion-above-zero-temperature.tex`), [DATE], Arhan Canli.

**The question.** A superconductor keeps a weak magnetic field out of its interior (Meissner and Ochsenfeld 1933; F. and H. London 1935), above zero temperature and in equilibrium. Can this be proved from a Hamiltonian of electrons, for all fields that the sample could choose?

**What field expulsion means here.** The field is classical and static: one real number on each face of the lattice. For each field the electrons are in exact equilibrium at temperature T. We add the energy of the field and the work of an applied field H, and look for the field of lowest total free energy. The sample is a torus without a surface.

**The answer, for one designed Hamiltonian on the cubic lattice** (that of the paper "Long-range order of electron pairs above zero temperature", same collection, here with six site orbitals in each of two groups and a pairing energy J >= 60 t), at every temperature 0 < T <= 2.5 t (t is the hopping amplitude; with eight orbitals and J >= 100 t up to 5 t):

- There is a threshold H_0(T) > 0, independent of the size L, such that for |H| < H_0 and all large L every field of lowest total free energy is zero on every face. Flux lines of every shape are included in the comparison.
- The reason: a net flux of k quanta h/e raises the free energy of the electrons by at least 2 pi a |k| L - C sum b^2 - o(L), for every field, with an explicit a(T) > 0 and with C independent of L and of the field.

**What it is not.** C was not computed, so there is no number for H_0 and none for the size from which the theorem holds. The model is designed: a pairing energy, a hop that acts only on chosen singlets, twelve site orbitals per vertex, charge that moves only in units of two electrons, density 1/2; by an exact map it is two copies of a quantum XY model with common static numbers on the edges. Nothing is proved about a current without resistance, photons or any fluctuation of the field, a surface, a penetration depth, or a material. With five orbitals in a group the method does not work (this is a limit of the method). A strong field does enter: above half a flux quantum h/e per face for certain.

**What was known.** For a pairing of infinite range J.-B. Bru and W. de Siqueira Pedra (2013) proved, at low positive temperature and with a surface, that the magnetic induction of lowest free energy vanishes in the bulk. Here hops and interactions have a finite range. Stiffness, linear static response and flux barriers of electron pairs above zero temperature, with less put in by hand: S. Cao (doi:10.5281/zenodo.25488484, December 21, 2026), D. Goel (doi:10.5281/zenodo.25661112, 25747378 and 25659028, December 26 and 29, 2026), K. Misaki (doi:10.5281/zenodo.25771067, 25771615, 25768950, 25768973, December 29, 2026), X. Sun (doi:10.5281/zenodo.25740789, December 29, 2026). G. L. Sewell (1990) derived the Meissner effect from off-diagonal long-range order without a special model. Sections 1 and 11 of the paper say what is different here and what is weaker.

**Check it.** `./verify.sh` (Python 3 with numpy and mpmath, about five minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `criterion.py` and `bound.py` certify the numbers of Table 1 with two interval arithmetics. `walls.py` (planes and their reflection), `letters.py` (operators on the words of a bond, the inequality along the flux), `columns.py` (domination with random sources on a torus 2 x 2 x infinity) and `bond.py` (norm of the bond operator, two vertices) are floating point checks on small systems and are not used in the proofs. All programs contain false versions that have to fail.

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0, see `LICENSE`.
