# Programs for the paper "Power-law correlations in a two-dimensional quantum XY model with large spin", version 2

The proof uses a computer for two finite checks: the ten trigonometric series of Lemma 7.7, and the coupling for blocks of 20 and of 4 sites in Lemma 7.8. The two programs do both checks with rigorous arithmetic. They also confirm the other numerical estimates: the weight with s = 0.9, gamma = 0.215 (Lemma 7.3), the numbers q_b (Lemma 7.6), the constants c' of Proposition 7.1, and the conditions for the four columns of Table 1 (Section 8).

| file | method | needs | time |
|---|---|---|---|
| `constants_ball.py` | ball arithmetic (256 bits); Jacobi products; second-order bound on a grid; enumeration of the path systems by recursion, families of ports as 64-bit masks; integer flow by breadth-first search | Python 3.9 or later, `python-flint`, `numpy` | a few seconds |
| `constants_rational.py` | integer intervals (240 bits) and fractions; Fourier series directly; bisection in t = cos x; path systems direction by direction, families of open sets as integers of 2^20 bits; integer transport plan by depth-first search, checked at the end | Python 3.10 or later, nothing else | less than a minute |

The programs share no code. Run

    python3 constants_ball.py
    python3 constants_rational.py

Each program prints statements that must all end in `CERTIFIED`, and then eight controls with a wrong input that must all end in `REFUSED`. The decimal numbers are for reading only; the comparisons use the bounds. For the series of Lemma 7.7 the first program prints a lower bound of the minimum, and the second one prints the smallest value that it met. The line `remark` belongs to Section 10.5 and is not used in a proof.

The expected output is in `output/`. Check the files with `shasum -a 256 -c SHA256SUMS`. Tested with Python 3.12.13, python-flint 0.9.0 and numpy 2.5.4.
