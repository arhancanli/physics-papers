# Programs for "Quantum rotors coupled to a non-compact lattice electromagnetic field"

Python 3.12 or newer with the packages in `requirements.txt`. In this folder:

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3

`verify_all.sh` runs the 38 pieces of `pieces.txt` one after another (about 5 minutes, two threads, at most 300 MB), writes the output to
`out/` and compares it with the reference logs in `logs/`. Pieces are independent. A finished piece is not run again, so an interrupted run can be continued by the same call; delete `out/` to start from the beginning. The last
line is ALL VERIFIED, with exit status 0, only if every program succeeds and every control is refused. Without a working Python the script stops
with FAILED and exit status 1. The comparison (`compare_logs.py`) allows differences of 0.003 in decimal numbers, because the last digits of
floating-point results depend on the computer; what counts is the last line of each log, RESULT ... PASS or REFUSED.

## Programs that belong to the proof

They verify (5.8), (5.9), the values of C_1 in (5.10), (6.6), (6.10) and (6.11). They share no code.

| program | method |
|---|---|
| `constants_interval.py` | interval arithmetic (mpmath) |
| `constants_rational.py` | rational numbers with one-sided bounds for the exponential function, standard library only |
| `constants_ball.py` | ball arithmetic (Arb), written from the text of the paper; also more than 100 points inside the three ranges |

Called with the word `control` they evaluate the same conditions at couplings that are too weak. Then the output is REFUSED, exit status 1.

## Tests that are not part of the proof (floating point)

| program and part | what is tested | wrong variants |
|---|---|---|
| `tests/small_systems.py pendulum` | Lemma 6.1; Lemma 6.3 for one bond | sharper constants in Lemma 6.1 (word `control`) |
| `tests/small_systems.py item` | Lemma 6.2 for one plaquette in the harmonic approximation | |
| `tests/small_systems.py plaquette K`, `rotors` | (5.2), Lemma 5.2 and Proposition 1.4 for one plaquette, six couplings; the J^4 law of the response with the coefficient 5/16 of fourth order perturbation theory | |
| `tests/exact_small.py geometry` | (2.5), (1.1) and the numbers of items in boxes of side 2 to 4 | |
| `tests/exact_small.py drift` | the drift of the supermartingale of Lemma 6.3 for 100 000 random configurations | (6.6) without the term 24u |
| `tests/exact_small.py cells K` | (2.1), (2.2) against (2.3) for one plaquette | Coulomb energy left out |
| `tests/exact_small.py wells K` | Table 1 | a gap e sqrt(J)/4 without a condition on e^3 sqrt(J) |
| `tests/exact_small.py ring K`, `ladder K` | (5.1), (5.2), Lemma 5.2 for one and two plaquettes, four couplings | U' too large (for U = 0) |
| `tests/expansion_checks.py` | Lemma 4.2 on small rings of spins; the resummation (4.3) on three sites; the surface argument of Section 5.4; (3.1) on rings of rotors | perturbation 2000 times larger; polymers not linked in time; a constant below 1/16; the right side of (3.1) divided by 6 (word `control`) |

`small_systems.py` and `exact_small.py` were written separately and share no code. The wrong variants of `exact_small.py` are lines beginning with
"control" in its normal output; the other two programs test them when they are called with the word `control`. Theorem 1.3 cannot be tested at its own
couplings. The tests do not replace the proofs. In the logs `wells` M is e^2 J, m is the plasma frequency omega, lam is lambda, and "Theorem 1 ceiling" is
the bound of Proposition 1.4.
