# How precisely can any pulse sequence measure T2? A sharp limit from the Bloch equations, and a common budget with T1

Paper: `t2-precision-limit.pdf` (source `t2-precision-limit.tex`), 1 January 2027.

**The question.** New magnetic resonance sequences for measuring the relaxation time T2 are often found by numerical search. How much is left to gain?

**The answer, for a sample that obeys the Bloch equations.**
- *Limit.* Let rho be the signal-to-noise ratio of one fully relaxed free decay, and let the signal scale be unknown. For every pulse sequence of length L that starts in equilibrium, the relative standard deviation of T2 is at least (1/rho) sqrt(8 T1/(L + 2 T1)). The constant is sharp for long and for short scans.
- *What is left.* In long scans a repeated spin-echo train (ideal refocusing, no diffusion) has 64.5 per cent of the largest possible information at T1 = 781 ms, T2 = 65 ms. In this model no sequence can gain more than a factor 1.55 in time against that train, or 20 per cent in standard deviation.
- *How to reach the limit.* Two weak constant drives with offsets +1/T2 and -1/T2. Constant drives beat the spin-echo train only if the field spread inside the sample is below about 1.5 Hz (same T1, T2).
- *Common budget.* In long scans the informations on T1 and T2 add up to at most the limit for T2 alone.

**What it does not say.** One pool of spins, known model, white receiver noise, reception all the time. Exchange, magnetization transfer and flow are not covered. Nothing is claimed about tissue, and nothing here is medical advice.

**Whose work this rests on.** The ceiling on the signal for every sequence, the energy method and one-parameter ceilings for T2 and T1 are in issues 911 and 912 of the repository NetRxn/SK_EFT_Hawking (30 December 2026). Measuring T2 from two steady states with opposite RF phase increments is due to Wang, Hernando and Reeder (2020).

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. Nothing is verified in a proof assistant. HAL and the textbooks were not searched.

## How to run the programs (this does not verify the proofs, which are in the paper)

    bash programs/verify.sh python3 OUTFOLDER

About 3 minutes, one thread, below 280 MB; one process at a time; numpy and scipy are needed. The last line must be `RESULT ALL PASSED`. Everything is floating point, except the five-parameter Fisher matrix in rational numbers.

| file in `programs` | content |
|---|---|
| `t2limit.py` | the identities, the sharp pair, spin-echo train, field spread, common steady states; 20 tests, 5 of them controls that must fail |
| `budget.py` | numerical search for pulse trains close to the common budget |
| `crosscheck.py` | the numbers of both logs again by other routes; 7 tests |
| `figure.py` | draws `limit.pdf` from the logs (matplotlib) |
| `verify.sh` | runs the three programs, counts the tests and the controls, and checks that a damaged log is refused |
| `logs` | output of a complete run (1 January 2027), the source of the numbers in the paper |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
