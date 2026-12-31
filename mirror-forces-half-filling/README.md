# Reflection positivity and doping exclude each other when charge crosses the mirror

Paper: `mirror-forces-half-filling.pdf` (source `mirror-forces-half-filling.tex`), 1 January 2027.

**The question.** The classical proofs that lattice bosons, a simple model of electron pairs, condense in three dimensions compare the system with its image in a mirror in space (reflection positivity). They work at half filling. High-temperature superconductors are doped. Is the restriction a weakness of the known proofs, or of the mirror?

**The answer: of the mirror.** Let a state be invariant under the phase rotations that charge generates, and reflection positive for some antilinear, multiplicative mirror. The mirror may mix orbitals and spins in any way.
- *Reversal.* If no operator of a site is uncorrelated with the other side, the mirror must exchange particles and holes at that site.
- *Density.* If this is so at every site, a finite system is exactly half filled. On the infinite lattice almost every ergodic component of a translation-invariant state has mean density exactly one half of the maximum. This holds at every temperature, for every interaction, for mirrors through bonds and through sites.
- *Mirrors that keep the charge* see no off-diagonal correlation at all.
- *Bosons without a bound on the number per site* have no state with this property (every operator of a site correlated with the other side) at any density.
- *Hamiltonians.* For the usual reflection-positive form, hopping across the mirror is enough.

**What it does not say.**
- Nothing about whether doped systems order. It is a statement about a method.
- A charge-density wave is allowed: only the average over sites is fixed.
- Positivity for a smaller set of operators, in imaginary time, or between spin up and spin down is not excluded, nor for a state that singles out the phase of a condensate.

**Whose work this rests on.** That the known mirror needs half filling is well known to those who use it. The method is due to Dyson, Lieb and Simon; Jaffe and Janssens found the necessary and sufficient form of the couplings. Closest is work of Zhang and Paul (arXiv 2612.29534): in a conformal field theory the density of a conserved current must be odd under the mirror.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. Nothing is verified in a proof assistant. The places where we searched for earlier work are in Section 1.4; HAL and the textbooks were not searched.

## How to run the programs (this does not verify the proofs, which are in the paper)

    bash programs/verify.sh python3 OUTFOLDER

About two minutes, one thread, below 280 MB; numpy and scipy are needed. The last line must be `RESULT ALL PASSED`. All numbers are floating point.

| file in `programs` | content |
|---|---|
| `mirrors.py` | small clusters of electrons and bosons, search over all mirrors; 17 tests, 8 of them controls that must fail |
| `verify.sh` | runs everything and counts the tests and the controls |
| `logs` | output of a complete run (1 January 2027), the source of the numbers in the paper |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
