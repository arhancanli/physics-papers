# Programs

`sh verify_all.sh [python] [logs]` ends with `ALL VERIFIED` and status 0, or with `FAILED` and a non-zero status. It also fails if there is no
Python interpreter, if a package is missing, if a program crashes, if a control that must fail does not fail, or if a number in the paper is not
the number in the logs. Python 3.9 or later with the packages in `requirements.txt`; two threads; below 600 MB; about 5 minutes.

| program | what it does | kind |
|---|---|---|
| `constants_ball.py`, `constants_walk.py` | bounds for I_2 and I_3, two methods; with `control`: refuse wrong thresholds (exit status 1) | rigorous |
| `table_ball.py` | Table 1; lower bounds cut, upper bounds raised after the last digit | rigorous (ball arithmetic) |
| `table_float.py` | Table 1 a second time: solves London's difference equation on 4000 layers, slopes by a search | floating point |
| `check_paper.py` | reads all logs, checks tests and controls, compares the numbers with the paper | - |

`tests/`: two sets, `one_*` and `two_*`, written separately from the statements of the theorems. No set uses code of the other
(`one_common.py` is shared by the programs `one_*` only). All are floating-point calculations on small systems.

| test | content | control that must fail |
|---|---|---|
| `one_flux.py` | Proposition 5.2, the flux inequality, by minimisation over the field and the unit vectors | constant kappa = 1 and no factor 1/(1-H/H_a) |
| `one_folding.py` | Proposition 4.1, torus 4x2 against slab 2x2 | J not halved on the torus, at U/J = 0.5 |
| `one_representation.py` | Theorem 2.6 (a) for rotors, with the charge cut-off raised as far as possible (at U/J = 0.5 not converged); the layer sum of Section 9 | rotors with charges -1, 0, 1 only; spins 1/2 |
| `two_classical.py` | U = 0: explicit vacuum layers; Theorem 2.1 by full minimisation; the example of Remark 2.4; the layer sum of Section 9 | - (the line for J = 0 is a value of the formula, not a test) |
| `two_quantum.py` | exact diagonalisation: depths of slabs with up to 12 rotors, folding, the true minimiser on 2x3 sites, Theorem 2.6 on a torus 4x3 | insulator U/J = 40: breaks the upper bound (depth 1.493 against 1.246) |

`logs/` contains the reference logs; the programs were run one by one. What the tests do not cover: the upper bounds in the quantum model for thick slabs.
