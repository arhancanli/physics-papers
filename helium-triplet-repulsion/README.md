# The triplet of helium repels itself more: a proof against the usual reason for Hund's first rule in the pair 1s2s

Paper: `helium-triplet-repulsion.pdf` (source `helium-triplet-repulsion.tex`), 31 December 2026.

**The question.** In helium the triplet state of the pair 1s2s lies below the singlet. The usual reason: electrons with parallel spins keep apart, so they repel each other less. Is that so?

**What was known.** No, and quantum chemists have known it from calculations since the 1960s (Davidson 1965, Messmer and Birss 1969 and others). That the order of the two repulsions turns round along the series of helium-like ions is also known from calculations. The effect is not new. New here are a proof with error bounds and a certified change of sign.

**The result**, for two electrons, a fixed nucleus of charge Z and no relativity, for the states 2 3S (triplet) and 2 1S (singlet):
- *Helium, Z = 2.* The mean repulsion <1/r12> is larger in the triplet, by at least 0.0179 hartree. The triplet has the lower energy all the same. What wins is its stronger attraction to the nucleus: the mean of 1/r1 + 1/r2 is larger by at least 0.0381.
- *Li+, Z = 3.* The triplet repels less, by at least 0.0138 hartree.
- *Every real Z.* The triplet repels more for 2 <= Z <= 2.5 and less for all Z >= 2.7. For all Z >= 2 it is lower and has the stronger attraction to the nucleus. So among the ions Z = 2, 3, 4, ... helium is the only one whose triplet repels itself more.

**What it does not say.**
- Nothing about other pairs, other atoms or Hund's rule in general.
- Nothing about relativity or the motion of the nucleus.
- It is open whether the sign changes only once between Z = 2.5 and 2.7.
- "Stronger attraction" is a statement about the mean inverse distance to the nucleus, not about the mean distance.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. Nothing is verified in a proof assistant. The places where we searched for earlier work are in Section 1.6; HAL was not searched.

## How to run the programs

    bash programs/verify.sh python3 OUTFOLDER

About 3 minutes, one thread, below 280 MB. Program A needs python-flint; program B needs only the standard library. The last line must be `RESULT ALL PASSED`.

| file in `programs` | content |
|---|---|
| `vectors.json` | the trial functions of all 193 states and the bounds rho: certificates, checked by both programs |
| `balls.py` | program A: ball arithmetic in the variables r1, r2, r12 |
| `enclosures.py` | program B: integers with outward rounding in the variables r1+r2, r2-r1, r12; integrals, operator and arithmetic written separately from program A |
| `compare.py` | takes the weaker bound of the two programs, checks the numbers of the three theorems, prints those of Table 1 and Figure 1 |
| `verify.sh` | runs everything; five controls for each program must be refused |
| `logs` | outputs of a complete run (31 December 2026), the source of the numbers in the paper |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
