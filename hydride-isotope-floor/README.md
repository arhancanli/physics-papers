# How far can deuterium lower the transition temperature of a hydride superconductor?

Paper: `hydride-isotope-floor.pdf` (source `hydride-isotope-floor.tex`), 1 January 2027.

**The question.** Hydrogen is replaced by deuterium. How small can the ratio r = Tc(D)/Tc(H) be if harmonic phonons pair the electrons?

**The answer in the linearized Eliashberg theory** (constant densities of states, couplings that do not depend on the masses, constant repulsion with a sharp edge, self-energy over all frequencies):
- *All masses doubled.* Tc falls at most by the factor 1/sqrt 2 = 0.707, for any number of bands and any repulsion.
- *Only hydrogen replaced, one band, weak repulsion.* The same floor, also if the lattice of the deuteride is softer.
- *Only hydrogen replaced, several bands.* No such floor. But if hydride and deuteride have the same force constants, a pair below 0.707 forces a second effect: a heavier isotope of the other element must raise Tc, on average over hydrogen masses between H and D.

**Eleven published pairs.** YH9 and CeH9 lie at the floor. Three values lie below it, from samples whose structures were not compared or whose pressures differ. Differences between samples are larger than most distances from the floor.

**The second measurement.** It can be looked for with isotopes of sulfur or calcium. Yttrium and lanthanum offer no pair of isotopes. For cerium the effect is a few tenths of a per cent.

**What it does not say.** A value below the floor does not show unconventional pairing, and a value above it does not show pairing by phonons. If the self-energy is cut a few phonon energies from the Fermi level, roughly as in a narrow band and as several programs do, the floor is lower: 0.63 for a cut at three and 0.695 at ten phonon energies in our examples. Nothing is said about whether a given material is a phonon superconductor.

**Whose work this rests on.** Partial isotope exponents go back to Rainer and Culetto (1979); that they sum to 1/2 without repulsion stands in the review of Marsiglio and Carbotte. The comparison of kernels without repulsion is due to Rens and to Kondratev (2026).

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs, the search of the literature and the text were made by AI systems too. Nothing is verified in a proof assistant. HAL and the search page of Zenodo were not searched.

## How to run the programs (this does not verify the proofs, which are in the paper)

    bash programs/verify.sh python3 OUTFOLDER

About five minutes, one thread, below 280 MB; numpy is needed. The last line must be `RESULT ALL PASSED`. Everything is floating point.

| file in `programs` | content |
|---|---|
| `matrix.py` | program 1: symmetric matrix on positive frequencies; 300 random crystals against each inequality; tables of examples and of other edges; 4 controls that must fail |
| `fullline.py` | program 2: all frequencies, not symmetrized, other formula for the phonons, self-energy summed directly; tests 36 temperatures of program 1 |
| `pairs.py` | arithmetic of the tables of published pairs and of heavy isotopes |
| `figure.py` | the figure (needs matplotlib; not run by `verify.sh`) |
| `logs` | printed output of the programs |

Licence: CC BY 4.0, see `LICENSE`.
