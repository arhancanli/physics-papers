# Programs

All programs use one thread and less than 600 MB.

| file | content |
|---|---|
| `cluster_a.cpp` | program A for Certificate 1: exact 128-bit integers |
| `cluster_b.py` | program B for Certificate 1: Python integers of any length |
| `controls.py` | inputs that both programs for Certificate 1 must refuse, with the expected reason |
| `rows.json` | the rows of the table of the paper |
| `lengths_a.py`, `lengths_b.py` | the last four columns of the table: ball arithmetic, and rational arithmetic |
| `boxes.json` | boxes, trial functions and radii for Certificate 2 |
| `region_a.py` | program A for Certificate 2: ball arithmetic (Arb), covering by bisection |
| `region_b.py` | program B for Certificate 2: fixed-point integers, covering by intervals |
| `make_boxes.py` | how `boxes.json` was made; floating point, no part of the proof |
| `exact_tests.py` | the statements of the paper on small chains and rings built from fermion matrices; floating point, illustration only |
| `figure_data.py` | numerical phase boundary for the figure; floating point, no part of the proof |
| `check_paper.py` | compares the table, the figure and quoted numbers of the paper with the logs |
| `verify_all.sh` | runs everything, or single parts |

## How to run

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 paper               # reference logs in ../logs against the paper (one second)
    sh verify_all.sh python3 cluster-a lengths   # single parts, see the head of verify_all.sh
    sh verify_all.sh python3                     # everything, about five minutes

The last line must be `RESULT verify_all PASS`. Set `OUT` to keep the logs in a folder of your choice, and `CXX` to choose a compiler.

## How the programs came about

For each certificate the two programs share no code. They follow the same reduction of the proof to finitely many inequalities, and for Certificate 2 they read the same file of boxes. Programs A are cleaned versions of programs that belonged to an earlier version of the proof; programs B and the programs for the lengths were written while the paper was written, with programs A known. All were written by AI systems.
An AI system that had been asked to check the earlier version computed the flow of the cluster for seven rows in another basis, and the condition for all boxes, with its own floating-point programs. Its values agree with the logs here. Those programs are not included.

## Controls that must fail

- A point beyond the phase boundary for attraction; a gap above the excitation energy of the cluster; a cluster of 9 instead of 17 sites (`controls.py`).
- A box with four times its width; the opposite sign of the interaction; a stronger interaction with the same trial function; half the radius; one box removed (`region_a.py controls`, `region_b.py controls`).
- The correlation inequality with J in place of |J| on the right side (`exact_tests.py`).

## Assumptions

Program A for Certificate 1 relies on the compiler's 128-bit integers; the comments in the file give the reason why nothing overflows. `region_a.py` and `lengths_a.py` rely on python-flint (Arb). The other checking programs use only integers and rational numbers of Python for what they claim. numpy and scipy propose trial vectors and store arrays of integers.
