# A steady three-dimensional flow between moving walls with exactly one growing disturbance in its symmetry class: a computer-assisted proof for plane Couette flow at Reynolds number 250

Arhan Canli. Version 1, December 2026.

| file | content |
|---|---|
| `couette-one-growing-mode.pdf`, `couette-one-growing-mode.tex` | the paper and its source |
| `figures/` | the figure of the paper |
| `data/` | the exact input, 17 MB (see below) |
| `programs/` | program 1 (`one/`), program 2 (`two/`), a further check program (`check/`), `verify.sh`, `requirements.txt` |
| `logs/` | reference outputs of every part |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers

## What the paper proves

Plane Couette flow, walls at y = -1 and y = 1 moving with velocity -1 and 1, Reynolds number 250 (half distance, wall speed), periods 2 pi/1.14 in x and 2 pi/2.5 in z,
no mean pressure gradient. With computer assistance:

- There is a steady solution that depends on all three coordinates, within 5.05e-6 (norm of the velocity gradient) of the field stored in `data/solution.npz`.
- Among the disturbances with the two symmetries of this flow exactly one grows: the linearised equations have exactly one eigenvalue whose growth rate has real part
  at least -0.004. It is real and simple and equals 0.04258 with an error of at most 0.00017.
- Within this symmetry class the flow is hyperbolic, with a one-dimensional local unstable manifold and a local stable manifold of codimension one.

## Limits

- Only disturbances with the symmetries of the flow. Outside this class nothing is proved. Floating-point computation shows there a second growing mode (rate 0.0036)
  and a third eigenvalue so close to zero that its sign is not settled. So the flow is, numerically, not a state with one unstable direction of the full periodic box.
- One Reynolds number, one box. No statement about the Reynolds number at which the branch begins, about turbulence, or about the boundary between laminar and turbulent motion.
  Not proved: that the flow is an edge state. The manifolds are local; nothing is said about solutions that have left a neighbourhood of the flow.
- The existence of a steady three-dimensional solution of plane Couette flow was proved before, at Reynolds number 140 in another box, by K. Selberg
  (https://github.com/krisselberg/nagata-3d-cap-cert, 9 December 2026). The number of growing modes had been computed by several authors, not proved.
- Programs 1 and 2 share no code, but they have the same author and use the same formulas. The further check program was written from the text; it shares the formulas and the stored numbers.
- Matrix checks use double precision with a priori bounds for the rounding errors, not interval arithmetic.
- No specialist from outside has reviewed the proof or the programs.

## Data

All numbers are double precision and are taken as exact.

| file | content |
|---|---|
| `solution.npz` | `x`: 25,627 coefficients of the stored flow (order: l, n, poloidal/toroidal, j); `p`: periods, Reynolds number, cut |
| `near_kernel.npz` | the vectors q, p of the existence proof and the functionals a^, b^; array `t_l_n` (t = 0 poloidal, 1 toroidal): row 0 index m (j = m + 2 - t), rows 1 to 4 q, p, a^, b^ |
| `modes.npz` | the growing mode phi (row 1) and the adjoint mode psi (row 2), same format |
| `multiplier.npz` | the symmetric matrix S (size 1936), upper triangle row by row. A witness: nothing is assumed about it |
| `state_re400.npz` | a state at Reynolds number 400, used only for the comparison with published growth rates |
| `existence.json`, `spectrum.json` | the constants of the two proofs |

## How to verify

Python 3.9 or newer. In this folder:

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 quick out     # about 3 minutes, 0.4 GB; last line: ALL VERIFIED (quick)
    sh programs/verify.sh python3 full out      # one to three hours, 0.8 GB; last line: ALL VERIFIED (full)

| stage | what is computed |
|---|---|
| `quick` | checksums; for both proofs and both programs: strain bound, residuals, sizes, final inequality. The two inequalities for all fields (large matrices) are NOT computed, their verdicts are read from `logs/` |
| `one` | `quick`, and the large matrices of program 1: the complete proof by program 1 (about 8 minutes) |
| `two` | `quick`, and the large matrices of program 2: the complete proof by program 2 (about 15 to 30 minutes) |
| `full` | `one`, `two`, all controls, all tests, the further check program |

Any problem ends with a line `FAILED: ...` and exit code 1. Every new log is compared with the stored one by `programs/compare.py`: counts exactly, other numbers to half a per cent;
times and memory are ignored. Each run proves its own bounds; the comparison is only a test. Single parts: `sh programs/verify.sh python3 S1op out` and so on:

| part | meaning |
|---|---|
| `E1op`, `E2op` | existence, the inequality for all fields, program 1, program 2 |
| `E1rest`, `E2rest` | existence, strain bound, residuals, final inequality |
| `S1op`, `S2op` | spectrum, inequalities (C1) and (C2) |
| `S1rest`, `S2rest` | spectrum, strain bound, residuals of the modes, final statement |
| `E1theta0`, `E2theta0`, `E1weak`, `S1theta0`, `S2theta0`, `S1kappa`, `S2kappa`, `S1sign`, `checkStheta0` | controls: wrong on purpose, must be refused (the expected verdict is FAIL) |
| `E1wide` | existence with a larger block and a better constant |
| `cross` | the matrices of programs 1 and 2 compared |
| `direct` | inequality (C1) evaluated without splitting the space |
| `make` | a new matrix S is computed and checked by program 1 |
| `algebra`, `checkE`, `checkS` | the further check program |
| `classes` | growth rates in all four symmetry classes, floating point, not proved |

| program | role |
|---|---|
| `one/prog1.py`, `one/prog1b.py` | program 1, existence: matrix elements, inequality; strain, residuals, final inequality |
| `one/cone1.py`, `one/cone1b.py` | program 1, spectrum |
| `one/make_multiplier.py`, `one/direct.py` | how S was found (not part of the proof); test |
| `two/prog2.py`, `two/prog2b.py`, `two/edge2.py`, `two/edge2b.py` | program 2, existence and spectrum |
| `check/` | the further check program |
| `run.py`, `compare.py`, `verify.sh` | one part; comparison of logs; stages |
| `figure.py` | the figure (needs matplotlib) |

`logs/*.log` come from a run of exactly these programs (macOS, Apple processor). `logs/second_machine/` contains the output of complete runs under Linux on an Intel processor, for the spectrum with a
newly computed S, before small changes that do not touch the formulas (file names, comments, one rounding term of `two/prog2.py`, an additional printed line).

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
