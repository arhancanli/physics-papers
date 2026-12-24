# Programs

`sh verify_all.sh [python]` runs everything and ends with `ALL VERIFIED` and status 0, or with `FAILED` and a non-zero status. It also fails if there is
no Python interpreter, if a package is missing, if a program crashes, if a control that must fail does not fail, or if a number in the paper is not the
number in the logs. `sh verify_all.sh python3 logs` only compares the reference logs with the paper. `sh verify_all.sh python3 two_rotors5` (or another
name from the table) runs one piece. New logs are written to `out/` (or to `$OUT`). Python 3.9 or later with the packages in `requirements.txt`; one thread.
Everything is floating point.

Measured on a laptop that was busy with other work: 164 seconds for the full run (115 seconds of processor time), largest resident memory 256 MB.

| program | set | what it does | time | memory |
|---|---|---|---|---|
| `one_tables.py` | one | all tables at the parameters in `parameters.txt`, and its searches; `one_tables.py search` looks for the parameters again | 5 s | 65 MB |
| `two_tables.py` | two | the same numbers with other formulas and searches of its own | 6 s | 225 MB |
| `tests/one_small.py` | one | Lemmas 3.1, 3.2, 4.3 to 4.6 on one to four rotors, exact diagonalisation | 20 s | 256 MB |
| `tests/one_blocks.py` | one | equal sides: W_1 <= D, algebra of Lemma 8.2, gradients and twists of random fields | 1 s | 125 MB |
| `tests/two_onesite.py` | two | Lemma 4.3 in 162 random potentials | 1 s | 45 MB |
| `tests/two_rotors5.py` | two | five rotors: entropy inequalities and both bounds for the current at 31 times | 20 s | 256 MB |
| `tests/two_montecarlo.py` | two | classical limit in d = 3: Lemma 4.4 and inequality (4.4) | 100 s | 215 MB |
| `check_paper.py` | | reads the logs, checks tests and controls, compares the numbers with the paper; with `control` it must refuse a changed number | 1 s | |
| `parameters.txt` | | the parameters of the finite rings | | |

Controls that must fail: Lemma 4.4 without the thermal term (`one_small`) and with half of it (`two_montecarlo`); 0.4 of the exponent in Lemma 4.5; 0.3 of the
constant in Lemma 3.2; Lemma 4.6 without the price of the twist (both sets); 2 W_1 instead of W_1; 1.002 b_T instead of b_T; 0.4 ln(1/p) in the entropy bound;
inequality (5.1) without the energy of the twist; and a changed number in the paper.

No set uses code of the other. Not tested: d = 2, 3 as quantum systems, a positive lower bound for a current, Lemma 8.2 as a whole.
`logs/` contains the reference logs of a complete run.
