# Programs for the paper "Quasi-long-range order in two-dimensional quantum rotors and oscillators at positive temperature and finite charge density"

The proof of the main theorem uses a computation in one place: the positivity of five phase densities (the computer-assisted proposition in Section 5). Two programs prove it separately.

| file | method | needs |
|---|---|---|
| `certificate_ball.py` | ball arithmetic at 200 bits, bisection in cos(chi) | Python 3.9 or later, `python-flint` |
| `certificate_rational.py` | integers and fractions only, Bernstein coefficients | Python 3.9 or later, nothing else |
| `hand_bound_ball.py`, `hand_bound_rational.py` | closed-form estimate for U <= J/5000 (Appendix B); not needed for the theorems | as above |

Run

    python3 certificate_ball.py
    python3 certificate_rational.py

Each program prints three theorem cases (s = 1.30, 1.35, 1.38 at U/J = 1/400, slot lengths 5/J and 7/J); the paper uses s = 1.30. All three must end in `CERTIFIED`.
Then it prints four controls with a wrong input (U/J = 1/150; direct slots of length 2/J; diagonal slots of length 4/J; s = 1.20). All four must end in `REFUSED`.
In the output, `q` is the density called varpi in the paper, and `q >=` is a proved lower bound for its minimum.
In the two `hand_bound` programs the case U/J = 1/5000 with slots 4/J and 8/J succeeds, and the other cases are refused.

The expected output is in `output/`. Check the files with `shasum -a 256 -c SHA256SUMS`. Tested with Python 3.12.13 and python-flint 0.9.0.
