# Linear stability of a rotating spiral wave of the Barkley model in the whole plane: a computer-assisted proof in a weighted space

Arhan Canli

| file | content |
|---|---|
| `spiral-wave-linear-stability.pdf`, `spiral-wave-linear-stability.tex` | the paper and its source; `numbers.tex` holds the last numbers and the switch between "implication" and "theorem"; `figure1.pdf` belongs to it |
| `programs/program1/`, `programs/program2/` | the two programs; Table 3 of the paper says which file belongs to which certificate |
| `programs/as_run/` | the earlier versions of `box.py` and `coverS.py` that produced the stored logs of the core of program 1, and the version of `wt2.py` with a limit of 1500 s, whose run was cut off (`logs/program2/wave_train_stopped.log`; it does not count) (file name = first six digits of the SHA-256) |
| `programs/checks/` | `covercheck.py` (coverings, from the logs), `discs.py` (a few discs again), `versions.py` (the versions of `box.py` that ran against the present one, log in `logs/controls/versions.log`), `run_jobs.py` (runner of the full mode) |
| `programs/verify.sh`, `programs/jobs.txt` | short and full repetition; the list of all jobs |
| `programs/figure.py` | draws Figure 1 (floating point) |
| `logs/program1/`, `logs/program2/`, `logs/controls/` | raw logs; `logs/INPUTS_OF_THE_RUNS.txt`: checksums of the programs and inputs of every run (without files that were packed with a run but made no log in this folder); `logs/short_run/`: a complete run of the short mode with the files of this folder |
| `data/` | the stored spiral `sol.npz`, its potentials `pots44.npz` (both compressed with xz), the series of the far field `ser.npz`, `ser_full.npz`, the wave train `train3e10.npz`, the border functions, and stored solutions for the counting |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Home of this folder: https://github.com/arhancanli/physics-papers/tree/main/spiral-wave-linear-stability

The proofs and the programs of this paper were made by AI systems; no human specialist has checked them.

## What the paper is about

The Barkley model u_t = Laplace u + u(1-u)(u-(v+b)/a)/eps, v_t = u - v is a standard caricature of an excitable medium. For a = 0.8, b = 0.05, eps = 0.03 it has a
one-armed spiral wave in the whole plane that turns like a wheel (https://github.com/arhancanli/physics-papers/tree/main/spiral-wave-whole-plane).
The present paper treats the equation linearized at this spiral, in the space L2 with the weight exp(-1.6 r). Statement: in the half plane Re(lambda) >= -1/10 the only spectrum
consists of the three simple eigenvalues 0 and +-i omega, which come from turning and shifting the spiral. So a small disturbance, in the linearized equation, dies out in every
bounded region like exp(-t/10), up to a small rotation and a small shift.

## State of the computations

Complete: every certificate of Table 3 has passed in both programs. The core certificates of program 1 ran with earlier versions of `box.py` and `coverS.py` (`programs/as_run/`, Section 11.1 of the paper);
every other result that counts was obtained with the files of this folder. `numbers.tex` holds the last numbers and a switch: if one of them were missing or not below .950, the paper would state an implication only.

## What is not shown

- Nothing about the nonlinear equation: not that the spiral attracts nearby solutions.
- The second variable of the model does not diffuse. The known nonlinear theorems need diffusion in every component.
- No uniform decay in the plane: the weight lets a disturbance run outwards along the arm without becoming smaller. Without weight there is no gap.
- One set of parameters only; nothing about meandering spirals, scroll waves, heart tissue or a real chemical reaction. The constant in front of exp(-t/10) is not computed.
- Not ours: that such spirals are linearly stable is known from computations since Barkley (1992). Nonlinear stability theorems for spirals in the plane, with diffusion in every
  component, are due to Song (doi:10.5281/zenodo.24376628) and van Winden (https://github.com/jvanwinden/SpiralWaveStability).

## How to run the programs

    shasum -a 256 -c SHA256SUMS                                    # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 /tmp/spiral-check SHORT          # five to ten minutes on one thread, up to 0.6 GB
    sh programs/verify.sh python3 /tmp/spiral-check-full FULL 4    # everything, four jobs at a time; may be stopped and started again

SHORT recomputes all constants, the energy estimate, the wave train in program 1, both evaluations of all stored solutions for the counting, the coverings of the core and of the tail from the
stored logs, and six discs of the core; and it runs eleven controls that must be refused. Expected last line: `SHORT PART PASSED (...)`. It does not repeat the core, the tail, the solutions for the counting and the
wave train in program 2.

FULL repeats everything. Measured on one thread each (Linux and, for part of the tail and the wave train of program 2, a laptop; 25 to 31 December 2026):

| part | program 1 | program 2 |
|---|---|---|
| core, n = 2 to 95 | 36 h | 53 h |
| core, n = 0, 1 outside the boxes | 11 h | 22 h |
| core, n = 96 to 139 | 6 h (this run went up to n = 240) | 6 h |
| core, boxes with borders | 6 h | 5 h |
| tail | 4 h | 37 h |
| solutions for the counting | 4.3 h | 2.4 h |
| wave train | 2 min | 12 min on a laptop; the run on a slower machine was stopped after 25 min |

Together about 190 hours on one thread; no job needs more than 0.7 GB. In the output of the full mode the folder `logs/program*/counting` contains the eight values of Table 1.
The comments in the programs quote section numbers of an earlier text ("claim 5.5" is Section 5.4 of the paper, "8.3" is Lemma 8.1, "6.4" is Section 6.5, "(F2)" is certificate (F)).

The paper compiles with `tectonic spiral-wave-linear-stability.tex` or any recent LaTeX.
