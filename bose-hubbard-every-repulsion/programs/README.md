# Programs

All programs use one thread and less than 500 MB. They need Python 3.10 or newer and a C++17 compiler (`c++`, or set `CXX`).

| file | content |
|---|---|
| `cert_a.py`, `cert_a.cpp`, `boxes_a.txt` | program A: ball arithmetic (Arb) for the constants, C++ with outward rounding for the sums over cells |
| `cert_b.py`, `cert_b.cpp`, `boxes_b.txt` | program B: other boxes, other multipliers, midpoint rule with interval second derivatives |
| `search_a.cpp`, `search_b.cpp` | floating-point searches that produced the boxes; no part of the proof |
| `higher.py` | drives programs C and D for the densities above 1/2, the coverage test and the controls |
| `cert_c.cpp`, `bins_c3.py`, `bins_c2.py` | program C, and the programs that compute its bins in momentum space for d = 3 and d = 2 |
| `cert_d.py`, `bins_d.py` | program D and its own bins |
| `trees/`, `states3d.txt`, `states2d.txt` | the witnesses that C and D share: boxes, bisections and parameters; density, correlation and pair number of the trial states |
| `trial_states.py`, `trial_states.txt` | certifies the energies of all trial states that the boxes use, by exact sums and ball arithmetic; the parameters of the states |
| `insulator.py` | control: no positive value inside the insulator |
| `exact_tests_higher.py` | like `exact_tests.py`, for the sections on higher densities and on large U |
| `controls.py` | controls that must fail, densities up to 1/2 |
| `exact_tests.py` | the inequalities of the paper on exactly diagonalised small systems, in floating point; illustration only |
| `check_paper.py` | compares the table and quoted numbers of the paper with the logs |
| `verify_all.sh` | runs everything, or single parts |

A line of a box file is: scheme, rho_1, rho_2, y_1, y_2, 1-t, lambda, nu, v (nu is not used in scheme F). In boxes with rho_1 = 0 the entries 1-t, lambda, nu are the scaled ones. In the programs c_0 stands for the number t of the paper.

## How to run

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 paper          # reference logs in ../logs against the paper (one second)
    sh verify_all.sh python3 A1 B           # single parts, see the head of verify_all.sh
    sh verify_all.sh python3                # everything, about half an hour

The last line must be `RESULT verify_all PASS`. Set `OUT` to keep the logs in a folder of your choice.

## How the programs came about

Program A was written together with the proof. Program B was written by an AI system that had been asked to look for errors in an earlier version of the proof; it had read the proof and program A. The programs share no code, no boxes, no multipliers and no method of summation, but both follow the same reduction of the proof to boxes. The names and the output of program B were changed later. The earlier version had U* = 22, y* = 0.26 and the constant 0.004. The present values and all boxes were found afterwards with the two searches; they change numbers in the programs, not formulas. Program A now takes the affine part at the corners of a box, as program B did before.

Program C was written together with the proof for higher densities. Program D was written by an AI system that had been asked to look for errors in this part. It has its own formulas, bins, interval arithmetic and amplitudes, and takes only the witnesses. Its file handling and output were changed later. All trial energies are raised by 10^-5 in programs C and D. `trial_states.py` proves that the true energies are at most 5*10^-6 above the table; the rest is left for the corrections of finite boxes.

## Controls that must fail

Densities up to 1/2 (`controls.py`):

1. Constant 0.0105 raised to 0.02: refused by both programs in a very small box, where 0.0105 is accepted.
2. Scheme W started at U = 18: refused by both programs in a very small box.
3. Scheme F up to U = 24: the product state does not reach y*.
4. One box removed: the boxes do not cover the region.
5. One dimension (floating point): the best value of the final inequality falls like -log L.
6. One particle per site (floating point): the value is negative for U = 15 and larger. An insulator exists there for large U.

Higher densities (`higher.py controls`, `higher.py insulator`):

7. U <= 22 at density 0.92 to 1, and every U at density 0.915 to 0.93, are reported as not covered; so is a row of the table after one box has been removed.
8. The margin raised from 0.0005 to 0.05 is refused by programs C and D.
9. One particle per site inside the insulator (floating point): a search over the multipliers finds only negative values.

## Assumptions

IEEE 754 double arithmetic with rounding to nearest and no contraction (`-ffp-contract=off`) in the C++ parts; python-flint (Arb) for the rest.
