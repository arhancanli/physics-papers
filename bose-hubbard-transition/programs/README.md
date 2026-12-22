# Programs for "Condensate and insulator in the Bose-Hubbard model at the same integer density"

Python 3.12 or newer with the packages in `requirements.txt`. In this folder:

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 4      # 4 = number of processes at a time; about one minute; last line: ALL VERIFIED

`verify_all.sh` runs everything below, several programs at a time, writes the output to `out/` and compares it with the
reference logs in `logs/`. It ends with ALL VERIFIED only if every program succeeds and every control is refused. On another
computer the last printed digits may differ from the logs; what counts is the line that begins with RESULT.

## Programs that belong to the proof

Each statement is checked by two programs. They share no code, only the table `cases.txt`.

| statement in the paper | program A | program B |
|---|---|---|
| condition (C) for 16 densities, its uniform form for densities at least 4 (Proposition 4.1) | `condensate_ball.py`: cells of the Brillouin zone, ball arithmetic (Arb) | `condensate_integer.py`: exact convolution of a rounded distribution function, integers only |
| c_* <= 1.1236 (equation (6.10)) and the system of inequalities for one particle per site (Proposition 7.1) | `insulator_ball.py`: ball arithmetic, system typed in | `insulator_decimal.py`: decimal and rational numbers, system generated from the list of one-site steps |

Condition (C) includes the hypothesis m(g0) >= 0. Without it the lower corner of a cell would not give an upper bound of the
integrand. Both programs check it and print m(g0).

The columns "least margin" and "margin/Theta" are lower bounds for the difference of the two sides of (C) and for this
difference divided by the free number Theta. The programs stop as soon as the sign is certain, so these are not the best values.

## Controls

Called with the word `control`, each program is given a wrong statement and must refuse it (output REFUSED, exit status 1):

- condition (C) at one particle per site with U0 = 9.6 (three dimensions) and U0 = 3.8 (two dimensions), and with m(g0) < 0;
- the system for one particle per site at U = 205 in three dimensions;
- in the tests: one spanning tree instead of two, and an attractive interaction.

## Tests that are not part of the proof

- `tests/random_paths.py`: random trajectories of the path expansion; checks every combinatorial statement of Section 6 on them.
- `tests/small_tori.py`: exact diagonalisation on small tori; checks the convexity in the particle number, the infrared bound and
  the bound on the chemical potential.

They exist in one version each and use floating-point numbers.
