# Two steady three-dimensional flows between moving walls merge in a quadratic fold near Reynolds number 218.03: a computer-assisted proof for plane Couette flow in one periodic box and one symmetry class

Arhan Canli. Version 1, December 2026.

| file | content |
|---|---|
| `couette-fold.pdf`, `couette-fold.tex` | the paper and its source |
| `figures/` | the two figures of the paper |
| `data/` | the exact input, 3 MB (see below) |
| `programs/` | program 1 (`one/`), program 2 (`two/`), a further check program (`check/`), `verify.sh`, `requirements.txt` |
| `logs/` | reference outputs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers

## What the paper proves

Plane Couette flow, walls at y = -1 and y = 1 moving with velocity -1 and 1, periods 2 pi/1.14 in x and 2 pi/2.5 in z, no mean pressure gradient; Reynolds number formed with half the
distance and half the velocity difference of the walls; fields with the two symmetries of the paper. With computer assistance:

- There is a Reynolds number Re* with |Re* - 218.029747492807| <= 1.71e-7 and a steady flow at Re* that depends on all three coordinates, within 7.4e-7 (norm of the velocity gradient)
  of the field stored in `data/fold.npz`.
- This is a quadratic fold (saddle-node of steady solutions): in the symmetry class the linearised equations have a one-dimensional kernel, the derivative in the Reynolds number is not
  in the range, and the second-order coefficient is not zero.
- In an explicit neighbourhood, a thin tube of length 4.5e-5, there is no steady flow below Re*, exactly one at Re*, and exactly two for Re* < Re <= Re* + 3.7e-8.

## Limits

- Nothing outside this neighbourhood. Re* is not shown to be the smallest Reynolds number with a flow other than the linear one, not even in this box.
- Nothing about stability, turbulence, solutions that depend on time, or disturbances without the symmetries.
- The continuation of the two flows to larger Reynolds numbers, and that the lower one is at 250 the flow of the companion paper, is computed in floating point, not proved.
- Published computations gave 218.5 and 218.1 for the same box. The difference to 218.5 is not explained.
- The existence of a steady three-dimensional flow of plane Couette flow was proved before, at Reynolds number 140 in another box, by K. Selberg
  (https://github.com/krisselberg/nagata-3d-cap-cert, 9 December 2026). Computer-assisted proofs of bifurcations for planar Navier-Stokes flows with slip at the walls exist (Arioli, Gazzola, Koch).
- Programs 1 and 2 share no code, but they have the same author and use the same formulas. The further check program was written from the text; it shares the formulas and the stored numbers.
- Matrix checks use double precision with a priori bounds for the rounding errors, not interval arithmetic. Only the last step uses interval arithmetic.
- No specialist from outside has reviewed the proof or the programs.

## Data

All numbers are double precision and are taken as exact.

| file | content |
|---|---|
| `fold.npz` | `x`, `q`, `psi`: 110,983 coefficients each of the flow at the fold, the null direction and the left null direction (order: l, n, poloidal/toroidal, j); `p`: periods, Reynolds number, cut |
| `fold.json` | the constants of the proof |
| `solution_re250.npz` | the flow of the companion paper at Reynolds number 250, used only for a comparison |

## How to verify

Python 3.9 or newer. In this folder:

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 quick out     # about 20 minutes, 0.6 GB; last line: ALL VERIFIED (quick)
    sh programs/verify.sh python3 full out      # two to four hours, 0.8 GB; last line: ALL VERIFIED (full)

| stage | what is computed |
|---|---|
| `quick` | checksums; for both programs: strain bound, residuals, sizes, the fold; two small tests. The inequality for all fields (large matrix) is NOT computed, its verdict is read from `logs/` |
| `one` | `quick`, and the large matrix of program 1: the complete proof by program 1 |
| `two` | `quick`, and the large matrix of program 2: the complete proof by program 2 |
| `full` | `one`, `two`, all controls, all tests, the further check program, the two branches |

Any problem ends with a line `FAILED: ...` and exit code 1. Every new log is compared with the stored one by `programs/compare.py`: counts exactly, other numbers to half a per cent;
times and memory are ignored. Each run proves its own bounds; the comparison is only a test. Single parts: `sh programs/verify.sh python3 op1 out` and so on:

| part | meaning |
|---|---|
| `op1`, `op2` | the inequality for all fields, program 1, program 2 |
| `rest1`, `rest2` | strain bound, residuals and sizes, the fold |
| `noborder1`, `noborder2`, `wrongq2`, `shift1`, `rough2`, `check_noborder`, `check_wrongq` | controls: wrong on purpose, must be refused (the expected verdict is FAIL) |
| `cross` | the matrices of programs 1 and 2 compared |
| `check_op`, `check_op420` | the inequality again, further check program, two sizes |
| `check_strain`, `check_final`, `check_data`, `check_tests` | strain bound; last step; all residuals and sizes in floating point; tests of the matrix elements and of the rounding lemma |
| `check_fold` | the fold found by another Newton method, 58,265 unknowns, floating point |
| `branches` | the two solutions followed to Reynolds number 250, floating point, not proved |

| program | role |
|---|---|
| `one/prog1.py`, `one/prog1b.py` | program 1: matrix elements, inequality; strain, residuals, fold |
| `two/prog2.py`, `two/prog2b.py` | program 2: the same |
| `check/core.py`, `check/op.py`, `check/strain.py`, `check/final.py`, `check/fields.py`, `check/small.py`, `check/rounding.py` | the further check program |
| `run.py`, `compare.py`, `verify.sh` | one part; comparison of logs; stages |
| `figure.py` | the figures (needs matplotlib) |

`logs/*.log` come from runs of exactly these programs, as far as these were finished when this version was made: `branches`, `check_data`, `check_final`, `check_strain`, `check_tests`, `op1`, `op2`, `rest1`, `rest2`, `rough2`, `shift1`. For the other parts there is no log of the released files yet, and `verify.sh` prints the verdict without a comparison.
`logs/earlier/` contains complete runs of all parts of the proof and of the controls with the programs before the last small changes: names of files, one more printed line, and the prescribed radius 8.4e-8 in place of a radius
chosen by each program (8.27e-8 and 7.84e-8). The stage `quick` reads the verdicts of the large matrices from there, if `logs/op1.log` or `logs/op2.log` is missing.

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
