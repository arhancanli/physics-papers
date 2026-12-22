# Programs for "Gapless light-like excitations in a three-dimensional quantum lattice model with finite local dimension"

The proof is on paper. A computer is used only to evaluate elementary functions, a Poisson weight and rapidly convergent series at given parameters.

## Part of the proof

| file | what it checks | method |
|---|---|---|
| `constants_ball.py` | conditions (C1) to (C4), the two inequalities for heavy cells (Section 7.3), the conditions of Lemma 8.1, b_L, b_T, the slope in (2.4), the four parts of Section 10, c, C, k_0, p_0 for the four rows of Table 1 | ball arithmetic (python-flint), series summed term by term with a tail bound |
| `constants_integer.py` | the same | integers and fractions only, directed rounding, series in closed form, Stirling's bound |

The two programs share no code. Each also runs six controls with wrong parameters, which it must refuse. In the output `wrap` is the activity zeta_L and `any` (`any element`) the activity zeta of (7.3). The checks use the unrounded bounds; the decimals that are printed are the nearest ones.

## Not part of the proof (Appendix A.2)

| file | test | time |
|---|---|---|
| `tests/inequalities.py` | (1) correlation inequalities, monotonicity in the points, intensity bounds, Lemma 4.2, one plaquette | minutes |
| `tests/spectrum_and_speed.py` | (2) Lemma 2.1 with an oscillating twist, formula (9.3), Lemma 8.1, the splitting F* = F1 + F2; needs `scipy` | minutes |
| `tests/points_and_forms.py` | (3) the decomposition F = R + Y, averages over random points, shifts of ring integers, Lemma 6.1, number of connected sets, the filter (9.1) | half a minute |
| `tests/phases_mc.cpp`, `tests/phases_mc.sh` | (4) Monte Carlo of the 4D Z_8 Villain theory in three phases: `clang++ -O3 -std=c++17 phases_mc.cpp -o mc && sh phases_mc.sh ./mc` | ten minutes |

Every test has a control that must fail. All systems are tiny and far from the parameters of the theorems.

## How to run

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3             # last line: ALL VERIFIED

`verify_all.sh` writes to `out/` and compares with the reference output in `logs/`, made with Python 3.12.13, python-flint 0.9.0 and numpy 2.5.4 on macOS (arm64).
