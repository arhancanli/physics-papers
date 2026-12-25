# A rotating spiral wave of an excitable reaction-diffusion model in the whole plane: a computer-assisted proof

Arhan Canli

| file | content |
|---|---|
| `spiral-wave-whole-plane.pdf`, `spiral-wave-whole-plane.tex` | the paper (version 1, 25 December 2026) and its source; `figure1.pdf` belongs to it |
| `programs/program1/`, `programs/program2/` | the two programs; the proof in the text follows program 2 (Table 3 of the paper says which file belongs to which statement) |
| `programs/checks/` | six small floating-point programs for the comparisons in Sections 9.1 and 9.5, for the choice of control (4) in Section 9.4 and for quoted numbers; no part of the proof |
| `programs/figure.py` | draws Figure 1 from the output of program 2 |
| `logs/program1/`, `logs/program2/` | logs of the complete runs quoted in the paper, with the tests that must fail |
| `logs/checks/`, `logs/RUNS.txt` | logs of the small checks; running times and a list which log belongs to which statement |
| `data/` | starting data of Newton's method (`start.npz`, no part of the proof) and the small results that `verify.sh` needs |
| `verify.sh` | repeats a small part of the numerical proof on a laptop |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Home of this folder: https://github.com/arhancanli/physics-papers/tree/main/spiral-wave-whole-plane

The proofs and the programs were made by AI systems; no human specialist has checked them.

## What the paper proves

The Barkley model u_t = Laplace u + u(1-u)(u-(v+b)/a)/eps, v_t = u - v is a standard model of an excitable medium. For a = 0.8, b = 0.05,
eps = 0.03 it has in the WHOLE plane a smooth one-armed spiral wave that rotates rigidly, with angular frequency 1.3660379085573 +- 3e-10. Far from its
centre the spiral turns into a periodic wave train of wave length 13.53442.

## What is not shown

- Not whether the spiral is stable, and not whether it is the only one.
- Nothing about other parameters, about spirals whose centre moves (meandering), or about a second variable that diffuses.
- Nothing about heart tissue and nothing about the Belousov-Zhabotinsky reaction itself: the model is a caricature.
- Not ours: rotating waves of the same model on disks of radius 5 and 8 were proved to exist before this paper by another author (Neko2333OWO, Zenodo,
  12 December 2026, doi:10.5281/zenodo.24902227).

## Which part is proved by the text and which by the programs

The lemmas, the fixed point argument, the inverse of the linearized operator and the end of the proof are in the text, with complete proofs. The programs prove
five statements about numbers, called Certificates in the paper: the enclosure of the wave train and of the far field, the size of the residual of the approximate
spiral, a list of matrix inequalities for the central part, bounds for matrix functions in the outer region, and the final list of constants.
That the programs do what the paper says has to be checked by reading them. The two programs share the operator, the main lemmas, some parameters, the
starting data and the libraries, so they do not test the lemmas; this, and what is assumed about computer arithmetic, is said in Section 9 of the paper. The tail and the assembly of program 1 have no bounds for rounding errors; program 2 has them.

## How to run the programs

    shasum -a 256 -c SHA256SUMS                   # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    PY=python3 sh verify.sh                       # about five minutes, 0.1 GB

`verify.sh` repeats the enclosure of the wave train, the complete certificate of the outer region, the self-tests, the assembly and two controls with falsified
data that must fail. It does NOT repeat the two large parts (residual and core); their results are read from `data/`. Expected last line:
`SMALL PART PASSED (core and residual were not repeated)`.

The complete proof, new logs in new folders:

    sh programs/program2/run_all2.sh python3 data/start.npz OUT2     # about 40 minutes with four cores, 0.6 GB; last line: RESULT assembly2 PASS ...
    sh programs/program1/run_all.sh python3 data/start.npz OUT1      # about 10 minutes, 0.5 GB; last line: RESULT assembly PASS

In OUT2 the files `control_eps_assembly.log`, `control_smallq.log`, `control_noe.log`, `control_dir.log` and `control_tail.log` must say FAIL
(`control_eps.log` is the falsified residual that `control_eps_assembly.log` refuses). The figure: `python3 programs/figure.py OUT2/ser.npz OUT2/sol.npz figure1.pdf`. The paper compiles with
`tectonic spiral-wave-whole-plane.tex` or any recent LaTeX. The approximate solution is computed in floating-point arithmetic and may differ in the last
digits from machine to machine; the certificates are then proved for the solution found.
