# Programs

`sh verify_all.sh [python]` runs every program and its control one after the other and writes `out/`. The last line is ALL VERIFIED, with exit
status 0, only if every program ends with RESULT OK and every control is refused. Without a working Python with numpy, scipy and mpmath it
stops with FAILED and exit status 1. `logs/` contains the output of our run. In the logs of the controls RESULT FAIL is the expected result.

| program | what it does | used in a proof |
|---|---|---|
| `constants.py` | the numbers of Section 4 and the constant 403, interval arithmetic; control: slightly better numbers | yes |
| `torus_strips.py` | classical rotors, transfer matrices: Lemma 3.1, recursion (3.4), Lemmas 2.1(d) and 5.5; control: too small a cut-off of the charges | no |
| `rotors.py` | quantum rotors on few sites, exact diagonalisation: Lemmas 2.1(a), 3.1, inequality (2.8), Corollary 2.4; control: a frustrated coupling | no |
| `rivasseau.py` | Lemma 2.2 on random graphs; control: one boundary vertex left out | no |
| `rings_blocks.py` | classical rotors: blocks, strips and rings of Section 5; control: too coarse a grid of angles | no |

Notation in the output: K = J/T; P_L(odd) = probability of an odd winding number on the L x L torus; kappa_l, c(n) as in Section 5; Q = E[W^2] for a
ring; capacity = the smallest sum of squared differences. The Monte Carlo part of `rings_blocks.py` uses fixed seeds; the last digits may
differ between versions of numpy. The values "P_L(odd) < 1/7 for K < ..." are floating-point numbers and no theorem.
