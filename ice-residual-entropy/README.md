# Two-sided bounds for the residual entropy of hexagonal and cubic ice: a computer-assisted proof

| file | content |
|---|---|
| `ice-residual-entropy.pdf`, `ice-residual-entropy.tex` | the paper (version 5) and its source |
| `programs/` | all programs, reference logs, controls and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

In the ice model every oxygen has two arrows in and two arrows out. The number of configurations of a crystal with n molecules grows like W^n.

| network | proved |
|---|---|
| ice Ih (hexagonal) | 1.5070250 <= W <= 1.5109874 |
| ice Ic (cubic, diamond lattice) | 1.5069533 <= W <= 1.5107897 |

- For Ic, and through W(Ih) >= W(Ic) for the lower bound of Ih, better bounds were public before version 1 of this paper, which missed them: W(Ic) >= 1.5070449 (20 December 2026,
  https://github.com/lefttosolve2/open-math-agents/pull/329546) and W(Ic) <= 1.5102130 (22 December 2026, https://github.com/lefttosolve2/open-math-agents/pull/335260); not refereed, not checked by us.
- Weaker bounds, also public before version 1 and also missed: L. Eriksson, 1.506756 < W(Ic) < 1.513 (21 December 2026,
  https://airr.science/papers/ARR-2026-4BM61PNSXZ84PAZT/) and 1.50557 < W < 1.5144 for Ih, Ic and all periodic stackings (22 December 2026,
  https://airr.science/papers/ARR-2026-4PG9HHYRPK9Q49P5/); not refereed, not checked by us.
- Each of these four bounds is proved by two separate programs, at least one of them in exact integers.
- A larger computation gives W <= 1.5106977 (Ih) and W <= 1.5104573 (Ic). These two bounds are proved by one exact program and confirmed by a
  second program in single precision, which is not a proof. They are stated apart, as Proposition 1.2.
- The lower bounds use that the ice model is a ferromagnetic spin system (Griffiths' inequalities).
- The upper bounds use infinite cylinders and the inequality of Csikvari and Imolay for two-fold covers. This method was used for Ic before
  in an unreviewed web post, which is cited in the paper, and in a preprint of J. Hernandez for the ice-type models on Z^3 and Z^4. New here are the lattice Ih and larger cylinders.
- A stronger inequality for four-fold covers is shown to be false.

## Limits

- The exact value of W is not found. The two intervals overlap, so this paper does not show that W(Ih) > W(Ic). A proof of this strict inequality
  by another author was public before version 1: Hanshen Chen, https://github.com/SUPERkelesss/ice-residual-entropy, proposed proof of
  14 December 2026, proof in Lean 4 of 15 December 2026. It gives no number for the difference. We have not checked it.
- The theorem is about the ideal model: perfect lattice, equal weights. Real ice has defects, small energy differences and, at low
  temperature, an ordered phase. Nothing is shown about these or about the measured entropy.
- W is defined with periodic or free boundaries, not with arbitrary fixed boundary arrows.
- The proof is computer-assisted. The mathematics that connects the runs with the theorem is proved in the text and has to be read.
- The two runs behind Proposition 1.2 (N = 31 cut bonds) were made once and have not been repeated by anybody.
- Version 3 (17 December 2026) of the preprint of Matsumoto was not read; its numbers are taken from the manuscript in its public repository.
- Nothing is formally verified. No human specialist has reviewed the paper or the programs.

## Changes

Version 5, 25 December 2026: references added; no change of results. Two manuscripts of L. Eriksson (21 and 22 December 2026) are named and compared, and
the abstract now says which other bounds for cubic ice were public before version 1. Version 1: 23 December 2026.

Version 4, 25 December 2026: references added and corrected; no change of results. Versions 1 to 3 said that it is open whether W differs between
the two lattices, and that no proof in either direction was known to us. This was wrong: the work of Hanshen Chen named above was public before
version 1. The table of earlier bounds has a new row with the bounds of the same repository of 29 November 2026 (Ih: 1.5064555 to 1.5134461,
Ic: 1.5064555 to 1.5129971). Theorems, proofs, constants and programs are those of version 1.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 1 small     # about five minutes, less than 1 GB of memory; last line: SMALL PARTS VERIFIED
    sh verify_all.sh python3 1           # also the runs with N = 29, less than an hour, 1 GB of memory; last line: ALL VERIFIED
    sh verify_all.sh python3 1 rerun31   # repeats the two runs with N = 31, 3.7 GB of memory

A C++17 compiler (`c++`, or set `CXX`) is needed. The run can be stopped and started again; finished parts are kept.

ALL VERIFIED includes the decimals of the N = 31 bounds from the recorded fractions and the proof that these runs did not overflow, but not the
two runs themselves. They were made with a version of the program without the overflow test; the mode `rerun31` with the test has not been
carried out by us.
