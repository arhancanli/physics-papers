# Programs

All programs use one thread and less than 700 MB.

| file | content |
|---|---|
| `cert_a.py` | program A: windows, Dirac points, Euler number, parameter range, comparison at Gamma, controls; double precision with a posteriori error bounds |
| `cert_b.cpp` | program B: the same statements; windows by interval arithmetic and inertia counts, whole Brillouin zone in Theorem 1.1 |
| `cert_c.py` | program C: only the windows of Theorem 1.1, by a third method, with its own model code and without symmetries |
| `figure_data.py` | data of Figure 1 and the columns "floating point" of Table 1; not certified; needs scipy; not part of `verify_all.sh` |
| `check_paper.py` | compares the table and the quoted numbers of the paper with the logs |
| `verify_all.sh` | runs everything, or single parts |

## How to run

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 paper                    # reference logs in ../logs against the paper (one second)
    sh verify_all.sh python3 quick                    # paper, comparison at Gamma, controls (two minutes)
    sh verify_all.sh python3 A-row-105-80 B-range-E1-0   # single parts, see the head of verify_all.sh
    sh verify_all.sh python3                          # everything

The last line must be `RESULT verify_all: ... parts, PASS`. Each part ends with a line `RESULT ... OK`. Set `OUT` to keep the logs in a folder of your choice, `CXX` to choose a compiler.

The controls are false statements. `OK` in a part `*-controls` means that every one of them was refused and that a certified energy at a named point k contradicts it.

In the first complete run the window for alpha <= 0.55 in Theorem 1.3 was 0.155. That was wrong: at alpha = 0.55 and w_AA/w_AB = 0.82 the other bands start at about 0.154. Programs A and B both refused that piece. The window is now 0.136, and all logs are from a new complete run.

## How the programs came about

Programs A and B were written by the system that found the proof, with different discretisations and different error bounds. Program C was written by another AI system that checked an earlier version of the proof; it had read the proof and the first two programs and was written separately. Its names, its table of parameters and its controls were adapted later; the loop that prints the controls is taken from program A.
