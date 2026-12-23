# Programs

All programs use one thread and less than 500 MB.

| file | content |
|---|---|
| `interval.py` | interval arithmetic in double precision, every result widened by one unit in the last place; used by programs A |
| `cert_a.py`, `boxes_a.json` | program A for Certificate 2: boxes, star bound, exact check of the algebra, controls |
| `cert_b.py` | program B for Certificate 2: ball arithmetic (Arb), finds and proves its own boxes, controls |
| `cert_a_all.py`, `boxes_a_all.json` | program A for Certificate 1; with the word `search` it finds new boxes in floating point |
| `cert_b_all.py`, `cert_b_all.cpp`, `boxes_b_all.json` | program B for Certificate 1: Arb for constants and the last inequality, C++ with outward rounding for the sums |
| `search_a.py` | floating-point search that produced `boxes_a.json`; no part of the proof |
| `figure_data.py` | data of the figure, floating point, not certified (two minutes, not part of `verify_all.sh`) |
| `exact_tests_v2.py` | version 2: strict convexity in the particle number, connectedness of the fold, and electrons that move as pairs, on small systems; floating point, illustration only |
| `exact_tests.py` | the inequalities of the paper on exactly diagonalised small systems, in floating point; illustration only |
| `check_paper.py` | compares the tables and quoted numbers of the paper with the logs |
| `verify_all.sh` | runs everything, or single parts |

## How to run

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 paper          # reference logs in ../logs against the paper (one second)
    sh verify_all.sh python3 A B            # single parts, see the head of verify_all.sh
    sh verify_all.sh python3                # everything, about five minutes

The last line must be `RESULT verify_all PASS`. Set `OUT` to keep the logs in a folder of your choice, and `CXX` to choose a compiler.

## How the programs came about

Program B for Certificate 2 was written by an AI system that had been asked to check an earlier version of the proof. It had read the whole proof and a description of the first program. It shares no code, no boxes and no multipliers with program A. Its names and output were changed later, and boxes with a margin below 0.001 are now divided further. The first version of program A had no rigorous rounding; the present one was written after program B.
For Certificate 1 the order is the other way round: program B was written by the system that found the proof, program A afterwards while the paper was written. They share no code and use different boxes, different cells and a different bound for the supremum. Both follow the same reduction of the proof to boxes.
An earlier version of program B took a function in the upper bound of the double commutator at the wrong end of a box in f. This was found while the paper was written, and corrected; no constant changed.

## Controls that must fail

- Constant 1/2 raised to 4/5; d = 2 with S = 1; d = 3 with S = 1/2 at half filling: at one fixed point of the parameters no trial pair of a fine grid satisfies the inequality of Certificate 2.
- d = 1, and d = 2 at positive temperature: the integral diverges (part `A-controls`) and program B refuses.
- Wrong sign of the field term: the double commutator of a product state becomes negative (part `A`), and it differs from the spectral sum (part `exact`).
- One box removed: the coverage check of Certificate 1 fails. The constant 1/2 in place of the stated ones is refused.
- A coupling of the z components with unequal bonds: the second-order inequality is violated (part `exact`).

## Assumptions

Programs A rely on IEEE 754 double arithmetic with rounding to nearest in numpy. Programs B rely on python-flint (Arb), the C++ part on IEEE doubles without contraction (`-ffp-contract=off`).
