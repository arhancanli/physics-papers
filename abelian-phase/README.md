# A uniform gap for the Abelian phase of Kitaev's honeycomb model

| file | content |
|---|---|
| `abelian-phase.pdf`, `abelian-phase.tex` | the paper and its source |
| `programs/check_a.py`, `programs/check_b.py` | two check programs that share no code |
| `programs/check_a.log`, `programs/check_b.log` | their output on our machine, all parts (see below) |
| `programs/requirements.txt` | the versions of numpy and scipy that we used |
| `lean/` | Lean 4 files for two elementary steps of the proof, with their own README |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

Kitaev's honeycomb model without additional terms, on any torus whose shortest loop has at least three steps, with |Jz| > |Jx| + |Jy| and Jx, Jy not zero (the strong bond may also be x or y):

1. Every state with n vortices has at least the energy N e0 + c n - delta. Here N is the number of cells, e0 is the vortex-free energy per cell in infinite volume, and delta = 5 |Jz| N rho^l is a finite-size error, with rho = (|Jx|+|Jy|)/|Jz| and l the length of the shortest loop. The constant c > 0 is explicit and does not depend on the torus.
2. Let gamma be the smaller of 2c and 2(|Jz|-|Jx|-|Jy|). If 2 delta < gamma, the model has exactly four or two ground states up to a splitting of at most 2 delta, depending on the torus and on the strong bond, and above them a gap of at least gamma - 2 delta. For fixed couplings this gap is uniform in the size, for example at least gamma/2 on all tori with 4 delta <= gamma.

The proof is complete in the paper. It uses no computer calculation. Two elementary steps, the inequality Tr|R^2| <= Tr R*R with equality for normal R and the count of signed paths around a vortex, have in addition been checked in Lean 4 with Mathlib; the rest of the proof has not. See `lean/README.md`.

## Limits

- The constant is not sharp. In Table 2 the bound on the gap is between 43% and 95% of the energy of the cheapest pair of vortices.
- Nothing is proved in the gapless phase, for random couplings, or for models with additional terms.
- The paper treats the spectrum only. Local indistinguishability of the ground states is not shown.
- For arbitrary couplings, that the vortex-free sector is lowest is also the statement of Theorem 5 in the dissertation of S.-X. Wang (2026). Section 1.5 of the paper says what was known before.
- The proof has not been reviewed by a human specialist. The programs test the statements on small tori only; the proof itself is in the text and has to be read.

## How to verify

Python 3.12 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS            # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    python3 -I programs/check_a.py         # about 2 minutes; last line: RESULT A OK
    python3 -I programs/check_b.py         # about 2 minutes; last line: RESULT B OK
    python3 -I programs/check_b.py --large # adds 14, 16 and 18 spins; about 3 minutes in total

Each program uses less than 300 MB of memory. A program that finds a violation prints it, ends with FAILED and returns a non-zero exit code.

A single part can be run by its number, for example `check_b.py 3`, or `check_b.py 6.2` for the second torus of part 6. It gives the same output as in a full run. The two logs were made in this way, with one process for each part; the outputs are joined in order, and the last line was added when every part had ended with OK.

| part | what is tested |
|---|---|
| A1 | Lemmas 3.1, 4.1, 5.1, the bound (2.5), the error bounds of Section 6 and Proposition 1.2 on small tori |
| A2 | Theorem 1.1(a) with the actual boundary conditions on tori where the theorem is not empty |
| A3, B3 | Table 2: singular values in A; eigenvalues of M M* in a random gauge and exact fractions in B |
| A4 | three wrong statements, which must fail |
| B1 | Lemma 4.1 with exact fractions |
| B2 | Proposition 1.2 with random signs on all bonds, against the infinite-volume energy |
| B4 | the complete spectrum of the spin Hamiltonian (8 to 12 spins) against the fermion levels with the parity rule, and the count of Table 1, for each strong bond; the opposite parity must fail |
| B5 | the dimensions of Lemma 7.1 |
| B6 | 14 to 18 spins, only with `--large` |

## Author, licence, use of AI

Arhan Canli, 22 December 2026. Paper, programs and Lean files: CC BY 4.0, see `LICENSE`.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. No human specialist has reviewed the proof yet. Corrections are welcome: please open an issue.
