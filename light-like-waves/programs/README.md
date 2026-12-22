# Programs for "Gapless transverse excitations in a three-dimensional quantum rotor model with dynamical charges"

The proof is on paper except for one certified computation (Lemma 4.1) and the evaluation of one rapidly convergent double sum and
of some elementary functions at fixed points. This folder contains the programs for these steps and for the tests of Appendix A.3.

## Part of the proof

| file | what it checks | method | time |
|---|---|---|---|
| `certificate_integer.py` | Lemma 4.1 | integers and fractions only; Bernstein coefficients | 5 s |
| `certificate_ball.py` | Lemma 4.1 | ball arithmetic, 60000 points with a Taylor bound | 5 s |
| `certificate_adaptive.py` | Lemma 4.1 | ball arithmetic, adaptive subdivision | 2 to 3 min |
| `constants_ball.py` | the loop sum (4.4) and the winding term in Lemma 4.5, S(1/16) in Lemma 5.1, the numbers in Sections 7, 8, 9, Table 1, and p_0 | ball arithmetic, bounds rounded outwards | 2 s |
| `constants_float.py` | the same numbers | double precision, other formulas for the walk numbers and the winding term | 5 s |

The three programs for Lemma 4.1 share no code, and neither do the last two. `constants_float.py` is a cross-check, not a proof.
Each of the first four also runs controls with wrong data, which it must refuse.

## Not part of the proof

`tests/inequalities.py` (one minute; needs `scipy`) and `tests/integer_model_mc.py` (five minutes) are the numerical tests (1), (2) and (4) of
Appendix A.3. The tests (3) and (5) are inside `constants_float.py`.

## How to run

Python 3.12 or newer.

    python3 -m pip install -r requirements.txt
    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    sh verify_all.sh python3             # about three minutes; last line: ALL VERIFIED

One processor core and less than 1 GB of memory are enough. `verify_all.sh` writes the output to `out/` and compares it with the
reference output in `logs/`, which was made with Python 3.12.13, python-flint 0.9.0, numpy 2.5.4 and scipy 1.18.1 on macOS (arm64).
On another machine the last digits of `constants_float.log` may differ; the program compares every number with the paper by itself.

## What the programs do not check

They check finite inequalities. That these imply the theorems is proved in the paper, and this part has to be read.
