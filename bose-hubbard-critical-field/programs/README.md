# Programs for "A positive lower critical field for the three-dimensional Bose-Hubbard model with finite repulsion"

The two sets were written separately; set two does not use the code of set one. Only part 1 of `one_range.py` and `two_range.py` (exact fractions,
Table 2) is part of a proof. Everything else is a test in floating point on small systems.

| program | what it does | control that must fail | time (s) | memory (MB) |
|---|---|---|---|---|
| `one_crowding.py` | Lemma 4.1, Theorems 2.1 and 2.2, random fields, states optimised | a quarter of the constant; a larger factor in Theorem 2.2 | 24 | 50 |
| `one_measurement.py` | commutators of Lemma 4.1, Lemma 8.1, coherent states | cost bound without the term with U | 1 | 56 |
| `one_copies.py` | Lemmas 3.1, 3.2, 3.3, 7.2, formula (7.5) | different potentials in the copies; factor 5; half of the right side of (7.2) | 2 | 43 |
| `one_range.py` | Table 2 (exact), a larger bound of rho_* (floating point) | a larger value of lambda_2 | 1 | 43 |
| `two_crowding.py` | Lemma 4.1 and Theorem 2.1, ascent over the field, up to 46 bosons | a quarter of the constant | 10 | 82 |
| `two_measurement.py` | Lemma 8.1 on two sites; the operations in the proof of Lemma 7.2(b) | formula without U; half of the double commutator | below 1 | 58 |
| `two_comparison.py` | Lemma 3.2 and Theorem 2.2, ascent over state and field | ten times the right side | 1 | 78 |
| `two_copies.py` | Lemma 3.1, ascent over the matrices | matrices of norm 1.1 | 7 | 41 |
| `two_range.py` | Table 2 (exact, another way), a larger bound of rho_* (floating point) | a larger value of lambda_2 | 2 | 73 |

Time and memory were measured in the run of the reference logs, one thread, on a machine that was busy with other work (Python 3.12, numpy 2.5,
scipy 1.18). The whole run took 54 s.

`verify_all.sh` runs all programs and then `check_paper.py`, which compares the results with the numbers printed in Table 2 and in Sections 2.3 and 14
of the paper. With the argument `logs` it only checks the reference logs. It ends with FAILED and a non-zero status if there is no Python, if a
program crashes, if a test fails, if a control does not fail, or if a number differs. The controls do not depend on random numbers: their fields,
states and matrices are fixed in the programs. In a new run printed values have to agree with the paper within two per cent; inequalities have to
hold as printed.

What cannot be tested in this way: the limits of large boxes in Sections 7 and 11, and the constants of Theorems 2.5 and 2.6.
The searches find local extrema only.
