# Hund's rules at large nuclear charge: true for up to 28 electrons, false for infinitely many ions

Paper: `hund-rules-large-charge.pdf` (source `hund-rules-large-charge.tex`), 31 December 2026.

**The question.** Hund's rules say which state of an open electron shell has the lowest energy: the one with the largest total spin and, among these, the one with the largest orbital angular momentum L. They date from 1925 and are taught in chemistry courses. Do they follow from the Schrödinger equation?

**The result**, for ions with N electrons and a very large nuclear charge Z, without relativity:
- *True for N = 1 to 28.* For every Z >= 5*10^7 the ground states form exactly one multiplet, the one that Hund's rules predict.
- *False for infinitely many electron numbers.* Let the shells 1 to n be full except for two electrons and n >= 6 (N = 180, 278, 406, ...). In the usual filling order (s, p, d, ...) the two are missing in the subshell with the largest l. Already inside this configuration a smaller L lies lower than the largest one, against the second rule, and for all large Z the predicted multiplet is not the ground state. For N = 180 the ground state has L = 7, not 9. N = 179 is an exception too.
- *A near tie.* For N = 108 the second rule survives by only 2.7*10^-6 Z.
- *The first rule* (largest spin) holds in every ion whose ground state is determined here.

**What it does not say.**
- The nuclear charges lie far above those of all nuclei, and relativity decides in real superheavy ions. No real ion is covered.
- At large charge the 3d shell fills before 4s, so the neutral atoms from potassium to nickel are not covered.
- The middle of the large shells is open. N = 179 and N = 180 are exceptions; whether there is a smaller one is not known.
- For n >= 12 we do not say which state is the ground state, only that it is not the one predicted for the usual filling order. That order is checked exactly for n = 4 to 11 and in floating point up to n = 14; beyond that it is an assumption.

**Whose work this rests on.** The method, and N up to 10 at sufficiently large Z, are due to Friesecke and Goddard (arXiv 0807.0628). The term energies for 11 to 28 electrons were treated by Godfredsen in 1966 (not read by us). That the second rule has exceptions for pairs of electrons, already at moderately large orbital momenta, was described by Kutzelnigg and Morgan in the 1990s (known to us from summaries of the abstracts).

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. Nothing is verified in a proof assistant. The places where we searched for earlier work are in Section 1.4; HAL was not searched.

## How to run the programs (this does not verify the text of the proofs, Sections 2 to 4)

    bash programs/verify.sh python3 OUTFOLDER

Minutes, one thread, below 280 MB; numpy and scipy are needed. The last line must be `RESULT ALL PASSED`. With `full` as a third argument the run also covers n = 9, 10, 11 and the longer floating-point checks.

| file in `programs` | content |
|---|---|
| `integrals.py` | exact hydrogenic integrals |
| `theorem_a.py` | N = 3 to 28, exact certificate; three controls for every N |
| `two_holes.py`, `two_holes.jsonl` | two missing electrons, n = 4 to 11, exact rational arithmetic |
| `three_holes.py` | N = 107 and N = 179, exact certificate |
| `lemma_1.py`, `lemma_2.py` | the lemma and the list l = 5 to 19, two exact programs |
| `theorem_a_float.py`, `holes_float.py` | independent programs, floating point |
| `compare.py` | compares the exact and the floating-point results |
| `verify.sh` | runs everything and counts the controls |
| `logs` | outputs of a complete run (31 December 2026), the source of the numbers in the paper |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
