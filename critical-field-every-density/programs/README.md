# Tests for "A positive lower critical field for hard-core lattice bosons at every density"

Floating point, small systems. No program is part of a proof. The two sets were written separately; set two does not use the code of set one.

| program | what it tests | control that must fail | time (s) | memory (MB) |
|---|---|---|---|---|
| `one_descent.py` | Lemma 3.1, unitary matrices, 7 graphs, descent | the six stored counterexamples | 45 | 74 |
| `one_inequalities.py` | Lemma 3.1 for traces; the identity in the proof of Theorem 2.1; Theorem 2.1 | 10 m in the place of m | 26 | 153 |
| `one_boxes.py` | Lemmas 6.1 and 6.2, covering (9.1) | threshold that grows with the scale | 1 | 129 |
| `one_interactions.py` | the examples of Section 3.2 | no coupling: no violation | below 1 | 192 |
| `one_reference.py` | Lemma 4.1: the double commutator (4.2); the exact excess energy of the reference state against (12 + \|mu\|)/(2 a_0), also on the 3x3x3 torus | 3.9 in the place of 4; one tenth of the bound | below 1 | 215 |
| `two_copies.py` | Lemma 3.1, any contraction, 6 graphs, random potentials | the six stored counterexamples | 55 | 67 |
| `two_comparison.py` | Lemma 4.1, Theorem 2.1, Lemma 5.1; fields on the 4x3 torus | see `two_controls.py` | 42 | 283 |
| `two_controls.py` | other factors in the place of m^2/2; walls; Lemma 6.2; covering (9.1) | factors 1.5 and 3 | 79 | 104 |

Time and memory were measured in the run of the reference logs, one thread, on a machine that was busy with other work (Python 3.12, numpy 2.5, scipy 1.18).
A complete new run took 208 s and at most 266 MB. In version 2 of the paper `one_reference.py` is new, and `two_comparison.py` compares with the sharper bound of Lemma 4.1 (4 in the place of 16
for each bond). The other six programs and their logs are those of version 1; the number 27 of that version occurred in no program.

`verify_all.sh` runs all programs and then `check_paper.py`, which compares the results with the numbers printed in Section 11 of the paper.
With the argument `logs` it only checks the reference logs. It ends with FAILED and a non-zero status if there is no Python, if a program crashes,
if a test fails, if a control does not fail, or if a number differs. The controls do not depend on random starts: the matrices
and states are fixed (`counterexamples.json` holds six counterexamples to Lemma 3.1 with one hypothesis dropped; both sets evaluate them with their
own functions, and each must violate the inequality by at least half of the printed value). In a new run numbers of this kind have to agree with the
paper within one per cent. Inequalities have to hold as printed.

What cannot be tested in this way: the limits of large boxes in Section 8, and the constant C of Theorem 2.4.
The searches find local minima only.
