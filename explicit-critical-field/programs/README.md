# Programs for "An explicit lower critical field for lattice bosons at densities between one quarter and three quarters"

## The certificate (part of the proof)

Three programs, written separately, check the domination (Proposition 10.3), the integrals and the margins at the corners of all rectangles (Section 11).

| program | arithmetic | what is separate |
|---|---|---|
| `cert_interval.c` | interval arithmetic with outward rounding for the domination; sums over a torus with 300 points in each direction with an a priori bound for the rounding | written from an own derivation of the error terms; adaptive cells |
| `cert_c.c` | double precision, every cell value lowered by 1e-8, torus with 320 points | adaptive cells, own integration |
| `cert_python.py` (with `cert1.py`, `budget.py`, `design.py`, `make_designs.py`) | double precision, torus with 260 points | fixed cells; also checks that the list of rectangles is complete |

`cert_interval.c` assumes that the exponential function and the logarithm of the C library are right up to four units in the last place.

Input: `designs_half`, `designs_quarter`, `designs_wide`, each as `.json` (Python) and as `.txt` (C). `to_text.py` checks that both contain the same numbers. A
file `.txt` contains: the parameters of the row; the trial states; the exponents of h_1 and of Psi; then for each design eta, Lambda, alpha_max, z_max, the number of
its rectangles, the coefficients of h_1 and of Psi, and the rectangles (mu_1, mu_2, rho_1, rho_2). The designs were found by a floating point search
(`make_designs.py`), which is no part of the proof.

`trial.py` computes the trial energies with exact fractions (`trial.json`); `murange.py` bounds the chemical potential at density 1/4 through a block of 2 x 3 x 3 sites.

## Tests (no part of the proof)

| program | what it tests | controls that must fail |
|---|---|---|
| `constants.py` | the constants that the certificate takes from the text: commutators (12, 624, 144, 9216), star of bonds, trial states in a window, window function, gap, the integral I, derivatives, moments, walk with phases | seven wrong constants |
| `formulas.py` | evaluates the formulas of Sections 10 to 12 exactly as they are printed: the domination (10.9) at sample momenta for all designs, and (11.2) for all rectangles of the row half and for six designs of each other row; it reproduces the least order .00520 and the surplus .00022 of the interval program | four |
| `tests_one.py` | on rings of four sites: Lemma 9.1, (9.5) for one region, Lemma 9.2; the window function; Lemma 6.2 | four |
| `tests_two.py` | Lemma 4.1 and the energy rate (5.9) on rings of five and six sites | two |
| `checks.py` | cover of the plane of (mu, rho) by the rectangles, trial energies and range of mu by other methods, Lemma 9.1 with an explicit translate of state and field, the constants of Section 12 | |

## How to run

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 logs     # compares the reference logs with the paper
    sh verify_all.sh python3 quick    # without the slow Python certificate
    sh verify_all.sh python3          # everything

The script builds the two C programs in a temporary folder (`CC` chooses the compiler), runs all programs with one thread, and calls `check_paper.py`, which compares
the results with the numbers in the paper. It ends with FAILED and a non-zero status if anything is missing, crashes or differs, or if one of these controls is accepted:

| control | refused by |
|---|---|
| ten times the field (100 times lambda sigma_m) | interval and C program, all rows; Python program, row half |
| 1.6 times lambda sigma_m, row half | interval program |
| eta larger by 0.006 (Python program: by 4 per cent, row half) | interval and C program, all rows; Python program |
| trial energies of single sites | Python program, row half |

The largest and slowest part is `cert_python.py` (about 25 minutes for all rows). The numbers in the logs may differ in the last digit on other machines; the comparison allows
2e-5 in the least order and in the surplus. The reference logs are from macOS on an Apple processor, Python 3.12, numpy 2, clang.
