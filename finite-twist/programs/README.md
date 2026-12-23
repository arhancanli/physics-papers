# Programs for "The energy of a finite twist for hard-core bosons at half filling"

| program | what it does | status of its output |
|---|---|---|
| `constants_1.py` | lower bounds for the order constants m_2, m_3, m_3' by upper sums on a uniform grid | used in the proof |
| `constants_2.py` | the same constants, written separately: two-sided sums on a graded mesh, Bessel functions in ball arithmetic | used in the proof (second program) |
| `constant_d2_better.py` | the better constant 0.0565 for d = 2 (Section 10); integer arithmetic for the two energy bounds | used in Section 10 |
| `section10_second.py` | all numbers of Section 10 (J_2, J_3, spin 1, 0.0565, the two energy bounds) and once more those of Proposition 2.1, written separately: interval arithmetic, exact fractions | used in Section 10 (second program) |
| `tests_energy.py` | exact diagonalisation: Propositions 3.1 and 4.1, controls, energies of the 4 x 4 torus | test, floating point |
| `tests_constant.py` | the constant that Proposition 3.1 needs, by ascent; controls | test, floating point |
| `tests_pointer.py` | Propositions 5.1 and 8.1 as operator inequalities | test, floating point |
| `tests_spin.py` | Propositions 3.1 and 4.1 for spin 1, with a control | test, floating point |
| `check_paper.py` | compares logs and paper | |
| `verify_all.sh` | runs everything | |

The proof uses the computer only for the order constants. The upper sums of `constants_1.py` and the mesh sums of `constants_2.py` are done in double precision with a relative safety margin of 1e-9; the margins of the stated constants are above 5e-5.

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3 paper     # reference logs against the paper
    sh programs/verify_all.sh python3           # everything, about five minutes
