# Programs

All programs use one thread and less than 500 MB.

| file | content |
|---|---|
| `certificates.json` | the 74 lower certificates: h, mean of lambda (`ell`), c in units of 1e-6, Chebyshev coefficients of b and lambda in units of 1e-9 (`zero`: b is divided by s) |
| `trials.json` | the 12 Fourier lattices (`c`, `d`, in units of 1e-7; `n_a`, `n_b`: grids of programs A and B) and the 2 disc profiles |
| `lower_a.py` | program A for the lower certificates: exact Taylor expansion with bisection |
| `lower_b.py` | program B: Bernstein coefficients, own integer arithmetic; test of the pointwise inequality from the raw definition |
| `lower_c.py` | program C: polynomials rebuilt in another variable, isolation of all complex roots |
| `trial_a.py`, `trial_b.py` | energies of the Fourier lattices: ball arithmetic (Arb), and own interval arithmetic with other formulas and grids |
| `disc_a.py`, `disc_b.py` | energies of the two disc lattices: rigorous integration (Arb), and outward-rounded sums over 2^19 cells |
| `interval.py` | interval arrays in double precision, every result widened by one unit in the last place; used by programs B |
| `tables.py` | puts the numbers together, in exact rational arithmetic with directed rounding; energy of the spiral |
| `controls.py` | false statements that must be refused |
| `check_theorem_a.py` | the pointwise inequality behind Theorem A at random points, in floating point; illustration only |
| `check_paper.py` | compares the tables and quoted numbers of the paper with the logs |
| `figure_data.py` | the two figures (matplotlib) |
| `search_certificates.py`, `search_trials.py` | how certificates (cvxpy) and lattices were found; no part of the proof |
| `verify_all.sh` | runs everything, or single parts |

## How to run

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 paper                  # reference logs in ../logs against the paper
    sh verify_all.sh python3 lower disc             # single parts, see the head of verify_all.sh
    sh verify_all.sh python3                        # everything, about ten minutes

The last line must be `RESULT verify_all PASS`. Set `OUT` to keep logs and results in a folder of your choice. The parts `tables` and `controls` need the results of the other parts; for those that `OUT` does not hold they take the reference results in `../logs/results` and say so.

## How the programs came about

Programs A and B were written by the AI system that found the proof. They share the reduction to polynomial inequalities and mean values, and the coefficients, but no code. Program C was written by an AI system that had been asked to check the proof and that had read programs A and B; its names and output were changed later. The grid for the lattice optimised at h = 0.7 was refined after that check, and the rounding of the tables is now directed. A second AI system that had been asked to check the text and the programs corrected the direction of rounding of some coefficients in `disc_b.py`, made the last addition in `trial_b.py` directed, let `tables.py` write the constants of the lattices with nine decimals, and let `check_paper.py` compare all of them.

## Controls that must be refused

- h = 0.1 and h = 0.81: no trial lattice lies below the spiral, respectively below the saturated state.
- The certificate for h = 0.802 used at h = 0.79, and a lower bound above the energy of a known lattice.
- A certificate with one altered coefficient.
- A lattice with the opposite sense of rotation; with N = 0 at one point; with charge 0 (its energy is above the spiral, as Theorem A demands).

## Assumptions

Programs B for the lattices rely on IEEE 754 double arithmetic with rounding to nearest in numpy; `disc_b.py` also on an error below 4e-15 of the library functions sine and cosine. The other programs rely on python-flint (FLINT/Arb) or on Python integers.
