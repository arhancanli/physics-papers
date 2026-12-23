# Programs

All programs use one thread and less than 700 MB.

| file | content |
|---|---|
| `cert_a.py` | program A for the certificate: tables in interval arithmetic (mpmath), sums over cells in doubles from nonnegative expressions with an enclosing factor |
| `cert_b.py` | program B for the certificate: ball arithmetic (Arb), other cells, other splitting of the lattice sums, other boxes, other multipliers |
| `rawlib.py`, `raw_checks.py` | the same quantities in floating point without bounds, by code of its own; compared with the one-sided bounds of both programs at random points |
| `controls.py` | statements that are false or out of reach and must be refused |
| `exact_tests.py` | the inequalities of the paper on exactly diagonalised small systems, floating point; illustration only |
| `reach.py` | table and figure of the largest temperatures at single densities, floating point, not certified |
| `check_paper.py` | compares the tables and quoted numbers of the paper with the logs |
| `verify_all.sh` | runs everything, or single parts |

## How to run

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 paper                 # reference logs in ../logs against the paper
    sh verify_all.sh python3 A-plane               # single parts, see the head of verify_all.sh
    sh verify_all.sh python3                       # everything

Every part takes at most about two minutes of computing time. The last line must be `RESULT verify_all PASS`. Set `OUT` to keep the logs in a folder of your choice.

## Controls that must fail

- Temperature multiplied by 3, or constant 0.95: refused at the single density 1/2, for all four lattices and in both programs.
- alpha >= 4, and nearest neighbours in two dimensions, at T > 0: the integral of 1/omega over small wave vectors diverges; the shells do not decrease (or only like 1/j for alpha = 4). With this integral infinite, program A returns no margin.
- Nearest neighbours in two dimensions at T = 0: the inequality fails at every density tested.
- One box removed: the coverage check fails.

## How the programs came about

Both programs were written by the AI system that wrote the paper. They replace two earlier programs, which covered rounding errors only by a tolerance. They share no code. Both follow the same reduction of the proof to boxes.

## Assumptions

IEEE 754 double arithmetic with rounding to nearest in numpy (`+ - * /` and `sqrt`); the interval arithmetic of mpmath for program A; python-flint (Arb) for program B. Libraries for exp, erfc, cos in double precision are used only in the parts that are marked as floating point.
