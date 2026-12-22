# Programs for the paper "Power-law correlations in a two-dimensional quantum XY model with large spin"

The proof in the paper does not use a computer. These two programs confirm, with rigorous error bounds, the two numerical estimates in the proof of Lemma 7.4 and the values of the constants q_0, M, p_*, delta and K_0 that are quoted in Sections 1, 7 and 8.

| file | method | needs |
|---|---|---|
| `constants_ball.py` | ball arithmetic at 200 bits | Python 3.9 or later, `python-flint` |
| `constants_rational.py` | rational lower and upper bounds, rounded outwards | Python 3.9 or later, nothing else |

Run

    python3 constants_ball.py
    python3 constants_rational.py

Each program prints ten statements, which must all end in `CERTIFIED`, and then two controls with a wrong input, which must both end in `REFUSED`. The decimal numbers in the output are midpoints, for reading only; the comparisons use the bounds.

The expected output is in `output/`. Check the files with `shasum -a 256 -c SHA256SUMS`. Tested with Python 3.12.13 and python-flint 0.9.0.
