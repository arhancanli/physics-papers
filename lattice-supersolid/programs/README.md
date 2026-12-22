# Programs for "Coexistence of crystalline and off-diagonal long-range order in a quantum lattice model"

The proof is on paper except for finitely many inequalities. This folder contains the programs that check them, and numerical tests of
formulas in the paper.

## Part of the proof

| file | what it checks | method | time |
|---|---|---|---|
| `criterion_exact.py` | Theorem 1.1: the bounds of Table 2, the numbers of Table 3 and r < 1 | stars: positive vectors checked in exact integers, in the space of occupation numbers. Integrals: upper Riemann sums in momentum space | 1 min |
| `criterion_full.py` | the same | stars: full tensor product without symmetry, double precision with a proved bound for the rounding error. Integrals: distribution of the sum of cosines by convolution | 3 min |
| `constants.py` | the numbers in Section 8 (S = 11) and Section 9 (d = 3000) | ball arithmetic | 1 s |

The two criterion programs share no code. Cosines, arc cosines and all final numbers are computed in ball arithmetic (python-flint) and rounded
outwards; the long sums have only nonnegative terms, are done in IEEE double precision, and a factor larger than 1 covers their rounding errors.

## Controls

Every program also runs cases that it must refuse: models without both orders (no anisotropy, easy axis, easy plane, a cone too close to
the plane), a positive vector with one wrong entry or a negative entry, a bound that is too good, a vector that has not converged,
S = 10 and d = 2000. If one of them is accepted, the program reports FAILED.

## Not part of the proof

`tests/identities.py` (half a minute) compares the infrared bound, the commutator formulas, formula (8.2) and the bound (9.2) with complete
diagonalisation of small systems. With the argument `large` it also treats a ring of four sites with S = 5/2.

## How to run

Python 3.12 or newer.

    python3 -m pip install -r requirements.txt
    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    sh verify_all.sh python3             # about five minutes; last line: ALL VERIFIED

One processor core and less than 1 GB of memory are enough. `verify_all.sh` writes the output to `out/` and compares it with the
reference output in `logs/`, which was made with Python 3.12.13, python-flint 0.9.0 and numpy 2.5.4 on macOS (arm64). On another machine the
last printed digits may differ, because the positive vectors are found in floating point; every inequality is checked anew in each run.

## What the programs do not check

They check finite inequalities. That these imply the theorems is proved in the paper, and this part has to be read.
