# Many-body localisation in strongly disordered spin chains with random interactions of all ranges, without an assumption on level statistics: a conditional theorem

Paper: `localisation-without-level-statistics.pdf` (source `localisation-without-level-statistics.tex`), 31 December 2026.

**The result is conditional.** It rests on the whole of the preprint "A proof of many-body localization from the limited level attraction assumption" by W. De Roeck, A. Hannani and F. Huveneers (arXiv:2612.37679, version 1, 22 December 2026), which has not been peer reviewed and which is changed here at two places. The reader needs that preprint beside this paper.

**The question.** A large system normally reaches thermal equilibrium: after a long time nothing local remembers how it started. A many-body localised system never does. For chains of spins in random fields with weak interactions, the known proofs that cover all energies and disorder with bounded densities assume that two energy levels are rarely extremely close ("limited level attraction"). This is not proved for the usual models, and M. Rosenzweig (29 December 2026) shows that it can fail for special interactions (we read the description of the result, not the proof).

**The result.** Take a chain in random fields with an arbitrary fixed weak interaction, and add to it independent random matrices on all intervals of the chain, as small as one likes if the coupling is small enough. For this larger random ensemble, at sufficiently small coupling, there are local integrals of motion, and outside a rare random set every eigenstate is almost fully polarised, uniformly in the length of the chain. So the chain does not reach thermal equilibrium. No assumption on level statistics is made.

**What is new.** If a resonant region is treated only long after it was found, and if the diagonal terms that touch it are left alone until then, the random matrix that lives exactly on it has not been used by any earlier step. Its level repulsion then gives the energy gap that the assumption was needed for.

**What it does not say.**
- Chains without the random matrices, random terms of finite range, translation-invariant random terms, Ising chains with bonds of order one, and a single fixed realisation of the matrices are not covered. The famous question, a chain with a few random numbers for each site, is as open as before.
- The coupling gamma has to be astronomically small: ln(1/gamma) of the order 10^26 at least (an estimate).
- Before this work: D. S. Borgnia et al. (arXiv:2612.43760, 24 December 2026) have a proof without the assumption for Ising chains with extremely singular weak bonds. The gap bound for a fixed matrix plus a Gaussian one follows from O. Mangoubi and N. K. Vishnoi (arXiv:2502.07657, Lemma 4.2).

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. Nothing is verified in a proof assistant.

## How to run the programs (this does not verify the proofs)

    bash programs/verify.sh python3 OUTFOLDER

A few minutes at most, one thread, below 280 MB; numpy is needed. The last line must be `RESULT ALL PASSED`.

| file in `programs` | content |
|---|---|
| `gap.py` | smallest gap of a fixed matrix plus a Gaussian one, the comparison of Mangoubi and Vishnoi, Lemma 4.2; three controls that must fail |
| `decouple.py` | the rotation lemma with its constants, and the decoupling of a resonant core on chains of 8 and 9 spins; three controls that must fail |
| `spots.py` | random histories of resonant spots that wait: Lemmas 3.1 and 5.1 and the inequalities of Section 7.1; three controls that must fail |
| `scales.py` | the constants of Section 6 in exact rational arithmetic and the size of the coupling; three controls that must fail |
| `verify.sh` | runs everything and checks the controls |
| `logs` | outputs of a complete run (31 December 2026), the source of the numbers in Section 8 |

No size that a computer can treat tests the induction over scales.

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
