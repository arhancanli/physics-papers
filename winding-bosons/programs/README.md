# Programs

`sh verify_all.sh [python] [logs]` ends with `ALL VERIFIED` and status 0, or with `FAILED` and a non-zero status. It also fails if there is no
Python interpreter, if a package is missing, if a program crashes, if a control that must fail does not fail, or if a number in the paper is not
the number in the logs. Python 3.9 or later with the packages in `requirements.txt`; one thread; below 250 MB; 40 to 60 seconds on a laptop (30 s of processor time). Without `logs` the new logs are
written to `out/`.

| program | what it does |
|---|---|
| `constants_one.py` | all numbers: the constant m of Lemma 4.2, the rate for L = 1000, Lemma 9.1, Table 1, d = 2. Ball arithmetic (python-flint); mode sums and upper sums in double precision with allowances |
| `constants_two.py` | the same numbers, written separately: double precision with allowances, graded meshes, other formulas, logarithms; also L = 2000 and 10000 |
| `parameters.txt` | the parameters alpha, beta, rho, k, r0 of Sections 8 and 9 |
| `check_paper.py` | reads the logs, checks tests and controls, compares the numbers with the paper; with `control` it must refuse a changed number |

`tests/`: two sets, `one_*` and `two_*`, written separately from the statements in the paper. No set uses code of the other. Floating point.

| test | content | control that must fail |
|---|---|---|
| `one_operators.py` | the one-site measurement; the double commutator on slabs of 4 to 9 spins; the averaged inequality of Section 4 on the torus 4 x 4 | a quarter of the bound; no cost of the measurement |
| `one_polygon.py` | stability of the winding number at good points; merging of windows | displacements of 40 r0; no condition on the step |
| `two_coherent.py` | matrix elements between coherent states of 2 to 7 spins; the step for one slab in Lemma 7.1 | exponents 1/2 and 1/6 instead of 1/8 |
| `two_ring.py` | windows and tails for the low states of the torus 4 x 4; the collective measurement of Section 11 on a ring of 8 sites | no error term; no double commutator; no cost; gain x 4 |

`logs/` contains the reference logs of one complete run.
