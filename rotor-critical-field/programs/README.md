# Programs

`sh verify_all.sh [python] [logs]` ends with `ALL VERIFIED` and status 0, or with `FAILED` and a non-zero status. It also fails if there is no
Python interpreter, if a package is missing, if a program crashes, if a control that must fail does not fail, or if a number in the paper is not
the number in the logs. Python 3.9 or later with the packages in `requirements.txt`; two threads; below 600 MB; 15 to 30 minutes.

| program | what it does | kind |
|---|---|---|
| `constants_ball.py`, `constants_walk.py` | bounds for I_2, I_3 and the mean of 1/eps, two methods; with `control`: refuse wrong thresholds (exit status 1) | rigorous |
| `table_ball.py` | Table 1, cut after the fifth digit | rigorous (ball arithmetic) |
| `table_float.py` | Table 1 a second time, separate program | floating point |
| `sizes.py` | Tables 2 and 3, constant of Theorem 2.5 | floating point |
| `check_paper.py` | reads all logs, checks tests and controls, compares the numbers with the paper | - |

`tests/`: three sets, `one_*`, `two_*`, `three_*`, written separately from the statements of the theorems. No set uses code of another set.
All are floating-point calculations on small systems.

| test | content |
|---|---|
| `one_diagonalisation.py` | Theorem 2.1 on a ring of 4, a 2x2 torus with double bonds and a 4x2 torus; T > 0 on the ring; a control with too few charge states |
| `one_flux.py` | holonomy inequality on random polygons; Theorem 2.2 by minimisation; duality |
| `two_diagonalisation.py`, `two_large.py`, `two_sectors.py` | Theorem 2.1 with optimised W; the operator inequality of Section 4 with random matrices; Gaussian domination with complex shifts; 4x2 torus with 398567 states; charge sectors; controls |
| `two_flux.py` | Theorem 2.2 by minimisation over fields and vectors together; holonomy inequality on every plaquette; a control with a wrong sign |
| `three_thermal.py`, `three_thermal_more.py`, `three_control.py` | Theorem 2.4: general matrices, the matrix equation, the two cost bounds; control without the entropy term |
| `three_information.py` | the bound on the mutual information, by sampling |
| `three_insulator.py` | the tree expansion of Section 8 against exact diagonalisation, and the bound (8.4) |
| `three_density.py` | the elementary step of Theorem 2.5 (ii); constants for T > 0 |

Controls that do not fail, although a log line says that they should: in `two_diagonalisation` the gain raised to 1.15 J/2 at one field on the ring (margin
+0.020; the gain is controlled in `two_large`), and in `three_thermal` and `three_thermal_more` the ratio without the entropy term (0.90 and 0.996; it exceeds 1
in one of the four cases of `three_control`). The checker does not count them as controls.
In the test programs the matrix K of the paper is called T or TT.

`logs/` contains the reference logs of a complete run; the two logs `three_insulator_*` were made again after the bound in the program was sharpened to U/8, as in Section 8.
