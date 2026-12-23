# Programs

| file | purpose |
|---|---|
| `statements/*.jsonl` | the 206 statements to be proved (and two lines `mono` with the data of the crossing lemma), one JSON object per line |
| `p1_float.py`, `p1_kernels.c` | program 1: double precision with a-priori rounding bounds; matrix product and Cholesky factorisation are own C loops |
| `p2_interval.py` | program 2: exact integer basis, matrix products in Arb ball arithmetic; the mathematical parts share no code with program 1 (the function `main`, which reads the list and writes the log, is the same text) |
| `p1_assemble.py`, `p2_assemble.py` | put the accepted statements together in exact fractions (two different algorithms), compare with the numbers printed in Theorem 1.1 and print the theorem |
| `controls.py` | true statements that must be accepted and false statements that must be refused; the assembly with missing statements |
| `test_kernels.py` | test of the two C loops against Arb |
| `verify_all.sh` | runs everything in small independent parts, resumable |
| `reference_logs/` | the logs of the run described in the paper |

## Statements

- `cover`: for all Rm in [Ra, Rb], on the symmetry class `cls`, the operator has exactly `n` eigenvalues with real part > `g` and none with real part `g`.
- `rectc`: the same for all complex eta = 1/Rm in [e1, e2] x i[h1, h2].
- `nonreal`: for real eta in [e1, e2] there is no real eigenvalue in [g1, g2].
- `mono`: data of the crossing lemma (enclosures A, B at Ra, Rb, radius rho, lines g1, g2, interval [Ja, Jb]).

`Kp` is a hint for the size of the quadratic form. The classes are I (trivial), II (sign of the axis permutation), III (dimension 2), IV (rotations), V (II times IV).

## Running

    python3 -m pip install -r requirements.txt
    PYTHON=python3 THREADS=2 ./verify_all.sh          # or: ./verify_all.sh p1 | p2 | controls | assemble

A C compiler is needed (`cc`, or set `CC`). Do not add `-ffast-math`.
In the lists, `ends` belongs to the two ends of the window and `middle` shows that the growing pair is not real between them.
Each part writes one log to `logs/`. A part whose log is complete is not repeated, and a part that was killed from outside (status 137) is started again.
The last line must be `ALL PARTS OK`, and `logs/theorem_p1.log` and `logs/theorem_p2.log` must end with `THEOREM COMPLETE`.

The reference run took 11 minutes for program 1 (one thread) and 46 minutes for program 2 (two threads) on a laptop under other load; no part used more than 473 MB.

## What each program trusts

Both use BLAS and LAPACK (through numpy and scipy) only for guesses: the quadratic form, approximate eigenvectors, an approximate Cholesky factor, a quick
test before the real one. Every guess is then checked by operations that do not come from these libraries. The comments at the top of the two programs
list the trusted operations and, for program 1, derive the error constants. Fused multiply-add instructions in the installed numpy and scipy are covered by
the same bounds. Both programs guess the quadratic form by the same recipe (Section 7 of the paper); a guess is never trusted.
