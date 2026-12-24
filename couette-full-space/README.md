# A steady three-dimensional flow between moving walls with exactly one growing linear mode in one full periodic box: a computer-assisted proof for plane Couette flow at Reynolds number 170

Arhan Canli. Version 1, December 2026.

| file | content |
|---|---|
| `couette-full-space.pdf`, `couette-full-space.tex` | the paper and its source |
| `figures/` | the figures of the paper |
| `data/` | the exact input, 1.3 MB (see below) |
| `programs/` | program 1 (`p1a.py`, `p1.py`, `p1b.py`), program 2 (`p2a.py`, `p2.py`, `p2b.py`), a further check program (`check/`), `verify.sh`, `requirements.txt` |
| `logs/` | reference outputs of every part |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers

## What the paper proves

Plane Couette flow, walls at y = -1 and y = 1 moving with velocity -1 and 1, Reynolds number 170 (half distance, wall speed), periods 2 pi in x and 2 pi/1.75 in z, no mean pressure gradient.
With computer assistance:

- There is a steady solution that depends on all three coordinates, within 5.31e-6 (norm of the velocity gradient) of the field stored in `data/sol.npz`.
- Among all infinitesimal disturbances with these periods, with no symmetry assumed, exactly one grows: the linearised equations have exactly one eigenvalue with positive real part.
  It is real and simple and equals 0.045832 with an error of at most 0.000062. The eigenvalue 0 has multiplicity two (the shifts of the flow in x and z). All other eigenvalues have real part below -1/170.
- Local consequence for the nonlinear equations near the family of shifted flows: modulo shifts, the local stable set has codimension one and the local unstable set is a curve.

## Limits

- One Reynolds number, one box. Disturbances with longer periods are not covered; some of them may grow.
- The nonlinear statement is local. Not proved: that the flow is an edge state, or anything about turbulence or the boundary between laminar and turbulent motion.
- The decisive inequality (C1), (C2) is checked by programs 1 and 2 in all four symmetry classes of disturbances. The further check program repeats it in the classes AAS and ASA only; in SSS and SAA it rests on programs 1 and 2.
- The smallest eigenvalues printed for (C1) (0.0038 to 0.0040) come from the way the witness S is made. They are no margin of the physical problem.
- Programs 1 and 2 share no code, but they have the same author and use the same formulas, the same stored numbers and the same witness S. The further check program was written from the text; it shares the formulas, the stored numbers and S.
- Matrix checks use double precision with a priori bounds for the rounding errors, not interval arithmetic.
- The existence of a steady three-dimensional solution of plane Couette flow was proved before, at Reynolds number 140 in another box, by K. Selberg
  (https://github.com/krisselberg/nagata-3d-cap-cert, 9 December 2026). The number of growing modes had been computed by several authors, not proved.
- No specialist from outside has reviewed the proof or the programs.

Companion papers: https://github.com/arhancanli/physics-papers/tree/main/couette-one-growing-mode (Reynolds number 250, only disturbances with the symmetries of the flow) and
https://github.com/arhancanli/physics-papers/tree/main/couette-fold (the fold in which two such flows are born).

## Data

All numbers are double precision and are taken as exact. Every file: `p` = alpha, gamma, Reynolds number; `idx` = type (0 poloidal, 1 toroidal), l, n, j of every coefficient; `x` = coefficients.

| file | content |
|---|---|
| `sol.npz` | 30,476 coefficients of the stored flow |
| `eig_SSS.npz` | the growing mode phi and the adjoint mode psi, class SSS (12,055 coefficients each) |
| `eig_ASA.npz`, `eig_SAA.npz` | phi_1, psi_1, phi_2, psi_2 in the classes ASA and SAA |

The class names give the behaviour (S even, A odd) under s1 (reflection in z combined with a shift by half a period), s1 s3, and s3 (inversion).

## How to verify

Python 3.9 or newer. In this folder:

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 quick out     # about 3 minutes, 0.3 GB; last line: ALL VERIFIED (quick)
    sh programs/verify.sh python3 full out      # three to five hours, 0.8 GB; last line: ALL VERIFIED (full)

| stage | what is computed |
|---|---|
| `quick` | checksums; tests of the algebra; strain bound, residuals, existence and counts by program 2 in all classes; residuals, existence and the counts in SSS and AAS by program 1. The inequality for all fields (large matrices) is NOT computed, its verdicts are read from `logs/` |
| `one` | the complete proof by program 1 (about an hour) |
| `two` | the complete proof by program 2 (about an hour; the witness S is made by program 1 before that if it is not there) |
| `full` | `quick`, `one`, `two`, all controls, the further check program, the floating-point spectra |

Any problem ends with a line `FAILED: ...` and exit code 1. Every new log is compared with the stored one by `programs/compare.py`: counts exactly, other numbers to half a per cent; times, memory and sizes of rounding errors are ignored.
Each run proves its own bounds; the comparison is only a test. Single parts: `sh programs/verify.sh python3 MAKE_AAS out` and so on, C = SSS, AAS, ASA, SAA:

| part | meaning |
|---|---|
| `MAKE_C` | the witness S for the class C is computed (not trusted), then (C1) and (C2) are checked by program 1 with all rounding bounds |
| `OP2_C` | the same check by program 2, with the S that `MAKE_C` has left in the output folder |
| `DATA1`, `DATA2` | strain bound, residuals of the flow and of the modes, existence, count in the four classes; program 1, program 2 |
| `Q1` | the part of `DATA1` for the existence and the counts in SSS and AAS, without the strain bound |
| `T0_SSS`, `T0_ASA`, `T0_SAA`, `SGN_AAS`, `KAP_AAS` | controls: wrong on purpose, must be refused (the expected verdict is C1 FAIL); need `MAKE_C` before |
| `ALGEBRA`, `CHECKRES` | the further check program: determinant identity on random matrices, the four classes, constants; strain and residuals |
| `CHECK_AAS`, `CHECK_ASA`, `CHECKT0_ASA` | the further check program: (C1) and (C2), and its control; need `MAKE_C` before |
| `SPEC_C` | growth rates in the class C, floating point, not proved |

| program | role |
|---|---|
| `p1a.py`, `p1.py`, `p1b.py` | program 1: matrix elements; inequality; strain, residuals, existence, count |
| `p2a.py`, `p2.py`, `p2b.py` | program 2: the same |
| `ric.py` | how S is found (Riccati equation; not part of the proof) |
| `run_part.py` | parameters of the proof and the parts of programs 1 and 2 |
| `check/` | the further check program |
| `run.py`, `compare.py`, `verify.sh` | one part; comparison of logs; stages |
| `figure.py` | the figures (needs matplotlib) |

`logs/MAKE_*`, `logs/OP2_*`, `logs/T0_*`, `logs/KAP_AAS` come from one run under Linux on an Intel processor, the other logs from runs under macOS on an Apple processor.
The logs `CHECK_ASA`, `SPEC_SSS`, `SPEC_AAS` and `SPEC_ASA` of the further check program come from runs before small changes that do not touch the formulas (names of files and folders, words in the output, the number of steps);
its other logs (`ALGEBRA`, `CHECKRES`, `CHECK_AAS`, `CHECKT0_ASA`, `SPEC_SAA`) were made with the files in this folder. Every part has been run; the stage `full` has not been run in one piece.
`logs/changed_flow.log`: the part `Q1` with one coefficient of the stored flow multiplied by 1.0001; the existence is refused, as it must be.
`logs/first_run/` contains three parts of the Linux run that did not pass: `DATA1` and `DATA2` stopped at their own assertions (accuracy of a table entry, a too coarse bound of a supremum) and were repaired and repeated;
in `SGN_AAS` the control was refused by (C1), but the script expected (C2) to refuse it as well. Its output is there; the script now expects what happened. The programs of the matrix parts were not changed.

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
