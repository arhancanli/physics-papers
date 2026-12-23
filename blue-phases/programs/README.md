# Programs

All programs use one thread and less than 500 MB. In comments, output and logs "Theorem 2(b)" means Theorem 2.2(b) of the paper and "Theorem 3" means Theorem 2.4.

| file | content |
|---|---|
| `program_a.py` | program A: convolution of Fourier series over the Gaussian integers, Bernstein coefficients, Sturm chains, interval arithmetic for the constants of Theorem 2.4 (label `constants`) |
| `program_b.py` | program B: grids over prime fields with the Chinese remainder theorem, calculus, subdivision, rational bounds of power series |
| `fields.json` | the trial fields. For each: space group, `r` (a fraction), `den`, and `modes`: a list of [n, X, Y] with integer 3x3 matrices. The field is the sum of (X + iY)/den times exp(i r n.x). `design` is the pair (kappa, t) at which the field was found |
| `cells.json` | number of the field for the clearing line and the corners of the region of Theorem 2.2(c) |
| `search_fields.py` | floating-point search for trial fields; no part of the proof |
| `select_cells.py` | floating-point choice of fields and corners from the candidates of the search; no part of the proof |
| `figure_data.py`, `figure_cubic.py` | data of Figure 1, with the planar states, and Figure 2; floating point |
| `check_paper.py` | compares the table and the numbers of the paper with the files and logs |
| `verify_all.sh` | runs everything, or single parts |

## How to run

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 paper          # reference logs in ../logs against the paper (one second)
    sh verify_all.sh python3 line           # single parts, see the head of verify_all.sh
    sh verify_all.sh python3                # everything, about three minutes

The last line must be `RESULT verify_all PASS`. Set `OUT` to keep the logs in a folder of your choice.

The fields were found with commands of the form `python3 search_fields.py OUT.json P4_232 1:1.93 1:1.5 1:1.0` (pairs kappa:t). Another run gives slightly different fields; this does not matter for the proof.

## How the programs came about

Both programs were written by the AI system that also wrote the paper. They share no code and no intermediate results; only the two JSON files are common input. Earlier versions of both, for field 0 and the clearing line, were run again and compared with a third program by another AI system. The parts for the region of Theorem 2.2(c) are later; a second AI system checked them with a program of its own and with altered inputs.

## Controls that must fail

Part `controls` of each program: the mirror image of field 0; no chirality (kappa = 0, t = 1); doubled amplitudes; one altered coefficient (field not real); one altered pair of coefficients (cubic symmetry broken); a corner of the region moved up by 0.01; Theorem 2.4 with kappa = 3000. Program B also tests that the reason for the refusal is the right one.

## Assumptions

Program A uses Python integers and fractions, and the interval arithmetic of mpmath for the constants of Theorem 2.4. Program B uses Python integers and fractions, and 64-bit integers of numpy for arithmetic modulo primes below 2^31.
