# Existence of the self-similar core collapse in the conducting-gas model of a star cluster

| file | content |
|---|---|
| `collapse.pdf`, `collapse.tex`, `profile.pdf` | the paper, its source and its figure |
| `program1/` | first proof, C++, interval arithmetic in double precision, with starting values |
| `program2/` | second proof, Python with ball arithmetic (Arb through python-flint), with starting values |
| `checks/uniqueness_check.py` | exact check that the two runs of program 1 behind Theorem 3.3 fit together |
| `checks/controls_check.py` | test that a control counts as refused only for the reason that it aims at |
| `checks/model_check.py`, `checks/make_figure.py` | a numerical check of the reduction and the script that draws the figure (no proof depends on them) |
| `logs/*.log` | reference logs of all parts |
| `logs/box_*.txt` | boxes of the uniqueness statements; Theorem 3.3 uses `box_n0_wide.txt` and `box_n4_wide.txt` |
| `logs/block_*.txt` | the end block of program 1: alpha-hat, mu_+, mu_-, all coefficients of Y and F, sizes; Theorem 3.3 uses `block_n0_wide.txt` and `block_n4_wide.txt` |
| `logs/solution_*.txt` | enclosures of the solution at all nodes (in the files `_wide`: of all orbits that the wide run follows) |
| `verify_all.sh` | repeats every run in small independent parts |
| `LICENSE`, `SHA256SUMS` | licence and checksums of all other files |

## What is proved

The conducting-gas model of a star cluster has an exact self-similar solution whose central density becomes infinite in finite time and which
leaves a halo with density proportional to r^(-alpha). The core mass tends to zero while this happens.

| | alpha, program 1 | alpha, program 2 |
|---|---|---|
| star cluster (n = 0) | [2.206376490593460, 2.206376490593893] | [2.20637649038, 2.20637649081] |
| self-interacting dark matter, long mean free path (n = 4) | [2.188926423077885, 2.188926423078863] | [2.18892641668, 2.18892642947] |

It is the only such solution in an explicit small box around this profile. The exact meaning of this sentence is Theorem 3.3 of the paper; it is
a statement about the neighbourhood of one profile and not about an interval of exponents.

For dark matter the heat law assumes a long mean free path. In the solution this fails in the core before the density becomes infinite, so there
the result is about the equations and not about the last phase of a real collapse.

## Credit

The existence question for the star cluster was posted publicly by Yue Ma on 20 December 2026: Physics Commons, problem PC-90589,
https://github.com/OpenRSI-Foundation/physics-commons/issues/4163. The posting contains the boundary value problem, the values
alpha = 2.20637649, 1/c1 = 428.87745, A = 2.95335 (not rigorous) and an outline of a proof. What is added here is the proof. The model is that of
D. Lynden-Bell and P. P. Eggleton (1980), in the dark matter case that of S. Balberg, S. L. Shapiro and S. Inagaki (2002).
We know of no earlier proof.

## Limits

- Not shown: that other initial states approach this solution, or that it is stable.
- Not shown: anything about clusters of finitely many stars, the Fokker-Planck equation, or black holes. The total mass of the solution is infinite.
- The dark matter model leaves its range of validity (long mean free path) in the core before the collapse is complete.
- Uniqueness holds near the profile and only among solutions that stay in an explicit block around the power-law halo for all large radii.
  In the wide boxes it rests on program 1 alone. The enclosure of the halo constant A rests on program 2 alone.
- Uniqueness for all alpha between 2 and 5/2 is open.
- No human specialist has reviewed the paper or the programs. The programs check finite lists of inequalities; that these imply the
  theorems is proved in the text, and this part has to be read.

## How to verify

Needed: a C++17 compiler; Python 3.10 or newer with `python-flint` (tested with 0.9.0), and `numpy` and `scipy` for the check of the reduction
(`matplotlib` only for `checks/make_figure.py`).

    shasum -a 256 -c SHA256SUMS             # or: sha256sum -c SHA256SUMS
    python3 -m pip install python-flint numpy scipy
    sh verify_all.sh python3                # about 20 to 30 minutes on one processor, last line: ALL VERIFIED
    sh verify_all.sh python3 p1_n0 p2_n0    # only these two parts

Each part needs less than 500 MB. Parts whose name contains `control` are deliberately wrong and must be refused. They count as passed only when the
program ran on its input, came to its RESULT line and failed at the test at which the control aims. A missing file or a crash is reported as ERROR
and never counts as a refusal; the part `selftest` tests this. A log can differ from the reference in the last digits with another
compiler or library version; the verdict does not depend on this. The paper compiles with `tectonic collapse.tex` or any recent LaTeX.

## Author, licence, use of AI

Arhan Canli, 23 December 2026. Paper, programs and data: CC BY 4.0, see `LICENSE`. Link: https://github.com/arhancanli/physics-papers

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
