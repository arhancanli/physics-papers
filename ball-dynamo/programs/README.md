# Programs

| file | content |
|---|---|
| `statements.jsonl` | the 85 statements of Proposition 6.1: class m, cut-off K, interval [a,b] of Rm (or a square with half side rho), line g, number of negative directions `neg`, and hints for the proposal of H (`kind`, `cc`, `center`) |
| `program1.py`, `run_program1.py` | program 1: tables in ball arithmetic (Arb), matrix algebra in double precision with proved error bounds |
| `program2.py`, `run_program2.py` | program 2: other formulas (appendix of the paper), all matrix products and the test of positivity in ball arithmetic |
| `propose.py` | solves a Lyapunov equation in floating point; proposes H, no proof depends on it; used by both programs |
| `check_cover.py` | do the statements accepted by both programs cover what the proof needs? |
| `flow_speed.py` | enclosures of the maximal and the root mean square speed (Table 1) |
| `controls.py` | statements that must be refused, with the reason |
| `figure_data.py` | data of the figures and of Table 3, floating point, not certified; needs matplotlib |
| `verify_all.sh` | runs everything, or single parts |

## How to run

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 reference              # the logs in ../logs against the needs of the proof
    sh verify_all.sh python3 p1-m1 p1-m0            # single parts
    THREADS=2 sh verify_all.sh python3              # everything

The last line must be `RESULT verify_all PASS`. Set `OUT` to choose the folder for the logs. The parts are independent, and a part that was interrupted goes on where it stopped when it is started again with the same `OUT`.

| part | content | time | memory |
|---|---|---|---|
| `reference` | the logs in `../logs` against what the proof needs | 1 s | |
| `speed` | enclosures of the two speeds | 1 s | |
| `p1-m1`, `p1-m0`, `p1-rest` | program 1, K = 72: m = 1, m = 0, m = 2 to 51 | 5, 4, 14 min | 0.5 GB |
| `p1-high` | program 1, K = 84: m = 1, 57 <= Rm <= 66 | 3 min | 0.8 GB |
| `p1-controls`, `p1-controls-high` | controls with program 1 | 3 min each | 0.5 and 0.8 GB |
| `p2-m1`, `p2-m0`, `p2-m2m3`, `p2-rest` | program 2, K = 72: m = 1, m = 0, m = 2 and 3, m = 4 to 51 | 40, 42, 12, 30 min | allow 1 GB |
| `p2-high` | program 2, K = 84 | 14 min | allow 2 GB |
| `p2-controls`, `p2-controls-high` | controls with program 2 | 11 and 15 min | allow 1 and 2 GB |
| `cover` | do the statements of both programs in `OUT` cover the proof? | 1 s | |

Times were measured on a laptop with Apple silicon that was busy with other work, with one or two threads. The memory of program 1 for K = 84 was measured; the other values are rounded observations.

## Controls

For each program, all with m = 1, and with K = 72 unless K = 84 is mentioned; the logs give the largest eigenvalue of the matrix of Lemma 4.1 and the growth rate, both in floating point.

- The matrix H that proves decay at Rm = 53.55859375 is used at 53.56640625, on the other side of the critical value: refused, the matrix of Lemma 4.1 has a positive eigenvalue. The same the other way round.
- One element of W, the one with the largest influence on the critical mode, is changed by five per cent: growth at 53.56640625 is refused.
- The flow without its poloidal part, which cannot maintain a field: decay is accepted, growth is refused because H has no negative direction.
- K = 84: growth at Rm = 66 is accepted; the same H is refused at 53.55859375; decay at 66 is refused because H has a negative direction; growth of the toroidal flow at 66 is refused.
- A list of zeros of Bessel functions that starts too short is refused by both programs: each degree loses one zero at the end of the list, and a zero below K could be missing.

## Origin of the logs

All logs were written by the released files, in one run of all 85 statements with both programs on a Linux machine; the times in the table above were measured on a laptop. Exceptions: `figure_data.log` was written on the laptop, by the released file `figure_data.py`. In the run on the Linux machine every class m was a process of its own, and their outputs are joined here. Two lines with a message of the Python installation of that machine, which every program wrote at its start, are left out.

## Assumptions

Program 1 relies on IEEE 754 double arithmetic with rounding to nearest and on a linear algebra library that computes sums of products in some order in this arithmetic. Both programs rely on python-flint (Arb). Program 2 uses the library for double precision only for proposals.
