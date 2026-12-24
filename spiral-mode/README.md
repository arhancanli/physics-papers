# A growing, trailing two-armed spiral mode of Zang's cut-out Mestel disc

Arhan Canli. Version 1, December 2026.

| file | content |
|---|---|
| `spiral-mode.pdf`, `spiral-mode.tex` | the paper and its source |
| `figures/` | the two figures |
| `programs/` | the programs and `verify.sh`, `requirements.txt` |
| `logs/` | output of every stage of the complete run |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers

## What the paper shows

Zang's model (1976): an infinitely thin, infinite disc of stars with a flat rotation curve, exact Newtonian gravity, Toomre number 1.000, inner cut-out of index 4, velocity parameter 6.
Proved with computer assistance:

- In the disc |omega - (0.878886 + 0.127205 i)| <= 3e-6 (unit v0/R0) there is exactly one frequency for which the linearised equations have a two-armed mode. It turns with the angular speed 0.43944 and grows with the rate 0.12720, by a factor 6.2 in one turn.
- The mode is a trailing spiral: leading waves carry at most 0.99 per cent of its gravitational self-energy (a straight bar: 50 per cent).

## Limits

- One linear equation in one idealised model. At the radius of the cut-out 55 per cent of the mass is held fixed; the halo does not respond; no gas, no thickness; nothing about strong, nonlinear patterns.
- Other growing modes are not excluded. Numerically the same disc has one-armed modes; the fastest has the growth rate 0.1190 (Evans and Read 1998: 0.119035).
- The mode has been known numerically since 1976. New are the error bounds.
- This is not an explanation of the spiral arms of observed galaxies.
- Program 1 and program 2 are written separately, but they use the same formulas, have the same origin and both take the suprema, constants and the covering of the orbits from `bounds.py`, which was computed only once in ball arithmetic. Program 2 relies on error bounds of the numerical library for sine, cosine and the fast Fourier transform. Program 3 (velocities at fixed radius) is floating point without error bounds.
- The proofs and the checks were made by AI systems. No human specialist has checked them.

## How to run the programs (this does not verify the proofs)

Python 3.11 or newer and a C compiler. In this folder:

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 all out

The last line should be `RESULT all stages OK`. The complete run took 6.6 processor hours and up to 2.4 GB of memory. `THREADS=4` in the environment uses four threads.
Single stages: `sh programs/verify.sh python3 STAGE out`, in this order:

| stage | what is computed |
|---|---|
| `S`, `C` | suprema of the response factor (Lemma 4), constants of the trapezoidal rule (Lemma 5) |
| `E1` to `E4` | covering of the ellipse in the orbit amplitude (Lemma 7) |
| `A8`, `A12` | program 1: matrices for h = 1/8 and h = 1/12 with error bounds (Lemma 8) |
| `B11` | program 2: matrix for h = 1/11 and another rotation |
| `FA8`, `FA12`, `FB11` | the final inequality; `FA8` and `FA12` also the share of the leading waves |
| `K1` to `K5` | controls: each of these runs must fail, and the stage reports OK when it does |
| `V1` to `V3` | program 3, floating point; `V3` is the disc with cut-out index 6 |
| `M0` to `M4`, `M1r` to `M3r`, `Mshape` | floating point: modes with m = 0 to 4 arms, data for the figure |

The programs compute numbers that the proofs in the paper use. That the inequalities checked by the programs imply the results is shown in the paper, not by the programs.
Three more controls in floating point, not part of `verify.sh` (`LOGS` stands for `out/E1.log out/E2.log out/E3.log out/E4.log`):

    python3 programs/check_samples.py out
    python3 programs/matrix_ball.py out/small1 12 8 40 0.32 2 LOGS
    python3 programs/second.py out/small2 12 8 40 0.32 2 LOGS
    python3 programs/check_matrix.py out/small1.npz out/small2.npz 320
    python3 programs/check_mode.py out/a12_vector.npz 24 0.32 48 1200 90

In the logs of the complete run, `M0` to `M4` and `M3r` come from the present `modes.py`; in the version used for the other stages the contour of `modes.py` had too few points. The counts are not a part of the proofs.

Figures: `python3 programs/figure.py out/shape.npz figures/mode.pdf`, `python3 programs/figure2.py out/a8.npz 8 64 figures/kernel.pdf`.

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
