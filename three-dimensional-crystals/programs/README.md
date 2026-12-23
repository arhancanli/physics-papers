# Programs

All programs use one thread and less than 600 MB.

| file | content |
|---|---|
| `certificates.json` | certificates of the first kind: 19 planar ones (Theorem A) and 12 layered ones (Theorem C). `kappa`, `t`: the corner; `c`: the constant; `mu`, `s0`, `eps`, `s`, and the coefficients `a` (phi) and `b` (psi) of U^i Q^j / W^3 for the pairs [i, j] in `basis` |
| `certificates-2.json` | the 25 certificates of the second kind (Theorem B). `variables`: the 14 variables of Section 3.3 (a trailing `c` means complex conjugate); `field_monomials`: exponents of the terms of G; `blocks`: the vectors m_b of monomials; for each corner `kappa`, `t`, `mu`, `c`, `field` (coefficients of G) and `gram` (lower triangles of the matrices Q_b), all rational |
| `crystals.json`, `gyroids.json` | the 20 crystals of Theorems A and C and the 16 double gyroids of Theorem B: space group, `g` (squared length of the reciprocal unit), and `coef`, a list of [h, n]; the crystal is the sum of n/den times exp(i sqrt(g) h.x) |
| `cells.json`, `cells-2.json` | for each cell of the windows the crystal and the corners |
| `region.json` | the windows of Theorems A, B and C |
| `program_a.py` | first kind: interval arithmetic with outward rounding, mean value form, adaptive boxes; exact convolution |
| `program_b.py` | first kind: exact rational arithmetic, Bernstein coefficients with downward rounding; grids modulo primes; space groups |
| `program_c.py` | first kind: exact integers, Bernstein coefficients in one chart; integer polynomials |
| `program_d.py` | second kind: exact polynomial identity in the 14 variables; Cholesky factorisation in ball arithmetic; convolution |
| `program_e.py` | second kind: Cartesian derivatives, identity at random points modulo primes; exact congruence and diagonal dominance; grids modulo primes; space group |
| `program_f.py` | second kind: exact polynomial identity in other variables; principal minors in integers; dense convolution; space group |
| `controls.py`, `controls_gyroid.py` | false claims that must be refused |
| `check_paper.py` | compares the tables, curves and numbers of the paper with the files and logs |
| `phases.py`, `states.py` | floating point: symmetric states; band-limited states in a free cell |
| `figure_data.py`, `figure_data_gyroid.py`, `figure_states.py` | floating point: data of the figures and of Table 4, Figure 1 |
| `mixtures.py`, `mixtures_gyroid.py` | floating point: mixtures of two planar patterns with different local mean values |
| `three_dimensional.py` | floating point: other three-dimensional states, and mixtures with the gyroid (Section 8.1) |
| `networks.py` | floating point: the gyroids consist of two networks |
| `search_planar.py`, `search_planar_gyroid.py` | floating point: try to find planar states below the bounds of Theorems A and B |
| `search_certificates.py` | floating point: how certificates of the first kind are found (needs cvxpy). The search program for the second kind is not included; it is not needed for the proof |
| `verify_all.sh` | runs everything, or single parts |

## How to run

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 paper          # reference logs in ../logs against the paper (two seconds)
    sh verify_all.sh python3 cells second   # single parts, see the head of verify_all.sh
    sh verify_all.sh python3                # everything

The last line must be `RESULT verify_all PASS`. Set `OUT` to keep the logs in a folder of your choice.

## How the programs came about

Programs A and B were written separately, with different methods, by an AI system that worked on the proof; programs D and E likewise. Program D uses the same rules of differentiation as the program that made the certificates. Programs C and F were written by two other AI systems, acting as reviewers, that had not taken part in the work, from the lemmas of the paper that state the inequalities; they are printed here in a slightly cleaned form, with the same arithmetic. The three programs of each kind share no code; only the JSON files are common input. The programs `states.py`, `mixtures_gyroid.py`, `three_dimensional.py`, `networks.py` and `search_planar_gyroid.py` also go back to the reviewer who wrote program F.

## Controls that must fail

First kind: the constants of three certificates raised by three per cent; all three programs refuse, and a rational point is shown at which the inequality fails. Second kind: the constants of five certificates raised by 1/50; all three programs refuse, and an explicit layered state is shown that violates the raised claim in exact arithmetic. Five small changes of one certificate are refused as well. No cubic term: the comparison fails at all 75 + 64 corners of the cells, because the crystals have positive energy (t > 0) or lie above a simple layered state (t < 0).

## Assumptions

Program A relies on IEEE double precision and `nextafter` of numpy for the outward rounding. Program B uses Python integers and fractions, and 64-bit integers of numpy for arithmetic modulo primes below 2^30. Programs C, D and F use the exact rational and integer polynomials or numbers of FLINT, program D also its ball arithmetic. Program E tests the identity modulo primes at random points; the identity itself is proved by programs D and F.
