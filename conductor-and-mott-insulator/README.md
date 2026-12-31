# The slave-rotor limit of the SU(N) Hubbard model: ideal conductor and Mott insulator at positive temperature

Paper: `conductor-and-mott-insulator.pdf` (source `conductor-and-mott-insulator.tex`), 31 December 2026.

**The question.** Electrons that hop on a lattice should conduct if they repel each other weakly, and form an insulator if they repel each other strongly (Mott 1949, Hubbard 1963). Can both be proved in one model in which nothing but the repulsion is changed?

**The result**, for a Hubbard model on the square or cubic lattice in which the electrons have N colours, with repulsion U = uN and hopping t, in the limit N -> infinity at a fixed temperature T > 0. Nothing is random.
- *Limit of many colours.* The free energy per colour is given by an explicit minimum over the density matrix of one electron: free electrons coupled to quantum rotors in their ground state.
- *Insulator for large u*, at every T > 0 and every density: the charge gap is at least U/2 if u > 33.94 t (three axis orbitals, cubic lattice), 22.63 t (two axis orbitals, square lattice), 19.60 t (usual cubic band), 16 t (usual square band); at high temperature already if u > 2dt^2/T. For a field pulse of any strength the time average of the current per colour is exponentially small in the size.
- *Conductor for most small u*: after a weak field pulse the current does not decay (positive Drude weight), a static twist costs an exponentially small energy (no superfluid), and the charge gap in units of U is at most of the order of 1/volume.

**What it does not say.**
- The number of colours goes to infinity first, at fixed size and temperature; then the size grows. Nothing is proved for two spin states.
- In this limit electrons do not scatter off each other. The conductor is an ideal one, without resistance at any temperature.
- The conductor is proved for d = 2 or 3 orbitals per site that hop along one axis each (every density, every T > 0), and for the usual cubic band only at low density and high temperature.
- It is proved for most small u: for each size L a set of values of u remains open, whose measure in (0,e) is at most C e^(3/2). It depends on L, so for most fixed small u the conductor is proved along a sequence of sizes that depends on u, not for all large sizes. We did not succeed in removing this set.
- The allowed strength of the pulse depends on L.
- Nothing is proved about the transition between the two phases, or about metals at T = 0.

**What is new and what is not.** The picture of electrons coupled to rotors ("slave rotors") is due to Florens and Georges (2004), who use it as an approximation; large numbers of colours in such models go back to Affleck and Marston (1988). Here the picture is proved in the limit N -> infinity with U = uN, and the limit problem is analysed. For random infinite-range hopping, a model without space, Bo Chen announced a metal and an insulator on 28 December 2026. A bound for the gap at large U for two spin states is due to Grover (arXiv 2612.19847). The places where we searched are in Section 1.6. HAL was not searched.

**What the proof rests on.** The theorem of de Finetti for quantum states (Stoermer), reflection positivity (Froehlich, Israel, Lieb, Simon), Ginibre's inequality, the expansion of Kirkwood and Thomas, and two theorems on rotors from the folders `rotor-twist` and `josephson-arrays` of this repository.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. Nothing is verified in a proof assistant.

## How to run the programs (this does not verify the proofs, which are in the paper)

    bash programs/verify.sh python3 OUTFOLDER

A few minutes, one thread, below 280 MB; numpy and scipy are needed. The last line must be `RESULT ALL PASSED`. All numbers are floating point.

| file in `programs` | content |
|---|---|
| `limit.py` | exact free energies, charge gaps and the current after a pulse for two and three sites and up to 180 and 24 colours, against the limit formulas (Table 2, Figure 2); three controls that must fail |
| `inequalities.py` | single steps of the proofs on small lattices; ten controls that must fail |
| `constants.py` | the numbers I_d, the thresholds, condition (Z) and the constants of Lemma 4.2, each by two methods; three controls that must fail |
| `verify.sh` | runs everything and counts the controls |
| `logs` | outputs of a complete run (31 December 2026), the source of the numbers in the paper |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
