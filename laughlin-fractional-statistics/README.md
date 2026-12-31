# Fractional charge and averaged fractional statistics of quasi-holes in the Laughlin wave function

Paper: `laughlin-fractional-statistics.pdf` (source `laughlin-fractional-statistics.tex`), 31 December 2026.

**The question.** In the fractional quantum Hall effect a small hole in the electron liquid should behave like a particle with a fraction 1/m of the charge of an electron, and two such holes should have fractional statistics. Arovas, Schrieffer and Wilczek derived both in 1984 as Berry phases of the wave function that Laughlin proposed at filling 1/m. Their derivation assumes screening: far from a hole the liquid does not feel it. For general m this is not proved. What can be proved for the wave function without it?

**The result**, for every integer m >= 1, without assuming screening and without a spectral gap:
- *Charge.* As the number N of particles tends to infinity, the Berry phase of one quasi-hole on any fixed closed loop tends to -2 pi/m times the number of enclosed flux quanta.
- *Norm.* The squared norm of the state with quasi-holes at a and b, divided by its value for a = b = 0, converges along subsequences N -> infinity to exp((|a|^2+|b|^2)/m) g(|a-b|), and g(r) r^(2/m) has a limit kappa as r -> infinity, 0 < kappa < infinity. For every large N the same law holds up to a bounded factor.
- *Statistics.* A second quasi-hole inside the loop changes the Berry phase by 2 pi/m, and an exchange gives pi/m, on average over the size of the loop, for instance over radii in [r, 2r].

**What it does not say.**
- It is a theorem on a wave function. "Charge" and "statistics" are defined as Berry phases. There is no Hamiltonian, no adiabatic theorem, no Coulomb interaction and no disorder.
- For a single large loop nothing is proved about the statistics: only the average over its size is controlled.
- The number kappa, and the size of the loop from which the averaged phase is close to 2 pi/m, may depend on the subsequence. For the full sequence only the charge, the bounded factor in the norm, and the averaged statistics with an error C/log(D2/D1) for sizes between D1 and D2 are proved.
- There is no rate, and the constants are not computed.

**What is new and what is not.** For m = 3 D. Goel (Zenodo 25554460, 23 December 2026) has, on closed surfaces and from a Hamiltonian with a gap, the exchange phase for single paths with errors smaller than every power of the size: stronger wherever both results apply. A second paper of Goel (Zenodo 25581557, 24 December 2026) treats m = 3 in the plane with a gap, decay of correlations and the charge -1/3. Both are earlier than this paper. For m = 1 everything is explicit. New here are all m, the droplet in the plane, no gap, and no assumption on the decay of correlations. The tools are those of Armstrong and Serfaty, Serfaty, and Leble. The detailed comparison and the places where we searched are in Section 1.4. HAL was not searched.

**What the proof rests on.** Theorems of Armstrong and Serfaty (Ann. Probab. 2021) and of Serfaty (AIHP 2023), and, for all limits N -> infinity, that of the charge included, of Leble (arXiv 2410.04958, a preprint; one step was corrected by Boursier and Leble, arXiv 2611.17174, and for another step a complementary argument is given in Section 5.2).

**How it is proved.** The two quasi-holes are charges in a plasma. Each is written as a smeared charge on a ring times a local factor. The smeared charges are absorbed into the background, which gives the law explicitly, and the rings are then moved outwards, doubling their radius again and again; the free energy of the plasma hardly notices this. The remaining local factors have a correlation that converges at large distance, because every limit state is invariant under translations, also when it is conditioned on an event at infinity (Section 5.2).

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. Nothing is verified in a proof assistant.

## How to run the programs (this does not verify the proofs, which are done by hand)

    bash programs/verify.sh python3 OUTFOLDER

About five minutes, one thread, below 280 MB; numpy is needed. The last line must be `RESULT ALL PASSED`. The sampling programs run for a fixed time, so their numbers change within the errors from run to run.

| file in `programs` | content |
|---|---|
| `exact.py` | exact rational coefficients of the norm for 3 to 5 particles, in two ways for m = 1; damaged expansions must be refused |
| `steps.py` | single steps of the proof at m = 1, where they are exactly solvable, and Berry phases from products of overlaps; four controls that must fail |
| `sample.py` | sampling with 400 independent chains, errors from the spread between chains: tests against `exact.py`, then N = 60, m = 2 and 3 for Figure 2 and Table 1; four controls that must fail |
| `mobile.py` | a second estimator, a quasi-hole that moves; compared with `sample.py`; two controls that must fail |
| `verify.sh` | runs everything and checks the controls |
| `logs` | outputs of a complete run (31 December 2026), the source of all numbers in the paper; `sample-seed7.log` is a further run `sample.py exact.log 100 7` with other seeds |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
