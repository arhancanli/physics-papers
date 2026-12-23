# Programs

`sh verify_all.sh [python] [logs]` ends with `ALL VERIFIED` and status 0, or with `FAILED` and a non-zero status. It also fails if there is no
Python interpreter, if a package is missing, if a program crashes, if a control that must fail does not fail, or if a number in the paper is not
the number in the logs. Python 3.9 or later with the packages in `requirements.txt`; two threads; below 600 MB; 15 to 30 minutes.

Second word: `logs` compares the reference logs with the paper; `new` runs only the programs that are new in version 2 (one to three minutes, below
200 MB) and takes the reference logs for the others.

| program | what it does | kind |
|---|---|---|
| `bounds_ball.py`, `bounds_int.py` | new in version 2: the bounds c_*, c_J, C, c_u of Theorems 2.1 to 2.3, Tables 1, 2, 5 and Figure 2; two programs without common code; with `control`: refuse slightly better numbers (exit status 1) | rigorous (balls; intervals of rational numbers) |
| `new_rows.py` | turns the logs of the new programs into the rows and sentences of the paper; used by `check_paper.py` | - |
| `constants_ball.py`, `constants_walk.py` | bounds for I_2, I_3 and the mean of 1/eps, two methods; with `control`: refuse wrong thresholds (exit status 1) | rigorous |
| `table_ball.py` | Table 3, cut after the fifth digit | rigorous (ball arithmetic) |
| `table_float.py` | Table 3 a second time, separate program | floating point |
| `sizes.py` | Table 4, H_0 of version 1 for two arrays, constant of Theorem 2.9 | floating point |
| `check_paper.py` | reads all logs, checks tests and controls, compares the numbers with the paper | - |

In `bounds_ball.py` the point s of the supremum is found in floating point and the bound at that point is evaluated with balls. The final conversion of
a ball to a printed decimal goes through a double, with a margin of 1e-9 in the last printed digit.

`tests/`: four sets, `one_*`, `two_*`, `three_*` for the theorems of version 1 and `four_*` for the new results, written separately. No set uses code of another set.
All are floating-point calculations on small systems.

| test | content |
|---|---|
| `one_diagonalisation.py` | Theorem 2.5 on a ring of 4, a 2x2 torus with double bonds and a 4x2 torus; T > 0 on the ring; a control with too few charge states |
| `one_flux.py` | holonomy inequality on random polygons; Theorem 2.6 by minimisation; duality |
| `two_diagonalisation.py`, `two_large.py`, `two_sectors.py` | Theorem 2.5 with optimised W; the operator inequality of Section 4 with random matrices; Gaussian domination with complex shifts; 4x2 torus with 398567 states; charge sectors; controls |
| `two_flux.py` | Theorem 2.6 by minimisation over fields and vectors together; holonomy inequality on every plaquette; a control with a wrong sign |
| `three_thermal.py`, `three_thermal_more.py`, `three_control.py` | Theorem 2.8: general matrices, the matrix equation, the two cost bounds; control without the entropy term |
| `three_information.py` | the bound on the mutual information, by sampling |
| `three_insulator.py` | the tree expansion of Section 8 against exact diagonalisation, and the bound (8.4) |
| `three_density.py` | the elementary step of Theorem 2.9 (ii); constants for T > 0 |
| `four_steps.py` | the steps of Section 10 (trace inequality, plaquette inequality, hypothesis of Lemma 10.2), the trial field of Section 12, the choice of K in Section 13 |
| `four_junction.py` | Section 11: reflection inequality with junction capacitance and two controls, the measurement protocol as matrices, the bound against exact energies on a ring of 4 |

Controls that do not fail, although a log line says that they should: in `two_diagonalisation` the gain raised to 1.15 J/2 at one field on the ring (margin
+0.020; the gain is controlled in `two_large`), and in `three_thermal` and `three_thermal_more` the ratio without the entropy term (0.90 and 0.996; it exceeds 1
in one of the four cases of `three_control`). The checker does not count them as controls.
In the test programs the matrix K of the paper is called T or TT.

`logs/` contains the reference logs. Those of the programs of version 1 are from the complete run for version 1 (the two logs `three_insulator_*` were made again after the
bound in the program was sharpened to U/8, as in Section 8); these programs are unchanged except for comments. `sizes.py` and all programs new in version 2 were run for version 2.
