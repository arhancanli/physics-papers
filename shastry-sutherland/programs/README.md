# Programs

A certificate is a JSON file with `patch` (list of sites), `ratio`, `den` (common denominator), `identity` (numerator of c_0) and `terms`
(list of [pairs, numerator], a pair being [x1, y1, x2, y2]). It stands for X = c_0 + sum c_M P_M, where P_M is the product of the
exchanges of the pairs in M. Each program checks the three conditions of Definition 3.2 of the paper:

- (a) the images of X under the symmetries of the lattice add up to 4 sum h_p;
- (b) X vanishes on the singlets of the inner dimers;
- (c) X + Pi is bounded below by a positive number.

| program | language | (a), (b) | (c) |
|---|---|---|---|
| `verify_c.py` | Python, NumPy | integers | integers; a rounded Cholesky factor serves as a guess that needs no trust. This proves Proposition 3.4 |
| `verify_a.py` | Python, NumPy | integers | floating point in 8 symmetry sectors; the residual of the factorisation is computed and bounded |
| `verify_b.cpp` | C++17, no libraries | integers | floating point in blocks of total spin; own Cholesky factorisation, standard backward-error bound |
| `torus.py` | Python, SciPy | | not part of the proof: exact diagonalisation on two small tori |

The three verifiers share no code. Single runs:

    python3 -I verify_c.py ../certificates/patch16.json 1/50000
    python3 -I verify_a.py ../certificates/patch16.json
    c++ -std=c++17 -O3 -ffp-contract=on -pthread -o verify_b verify_b.cpp && ./verify_b ../certificates/patch16.json 2

`sh verify_all.sh python3 2` runs everything and compares with `reference/`. The rounding-error estimates and the asymmetry printed by A and B
may differ from machine to machine and are left out of the comparison. Program B prints lower bounds rounded to four digits.

Controls (exit code 1 required, at the step named):

| file in `../controls` | change | refused at |
|---|---|---|
| `bad_coefficient.json` | one numerator changed by one unit | (a) |
| `bad_ratio.json` | ratio replaced by 0.64 | (a) |
| `bad_kernel.json` | a coefficient moved to a translated edge: (a) still holds | (b) |
| `patch16_at_0.65.json` | the same construction at the ratio 0.65; (a) and (b) hold | (c) |
| `patch12_at_0.609.json` | 12 sites at 0.609; (a) and (b) hold (programs A and B only) | (c) |
