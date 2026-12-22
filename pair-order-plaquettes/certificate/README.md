# Programs for Table 1, Table 2 and the integrals

| program | statement in the paper |
|---|---|
| `two_plaquettes_a.py`, `two_plaquettes_b.py` | Table 1: hypotheses (H1), (H2) and Δ < 1 for the block of two plaquettes, with v₀, Γ, J₀, Δ, ν₀, c_Φ |
| `one_plaquette_a.py`, `one_plaquette_b.py` | Table 2: the facts (F1) to (F5) for one plaquette |
| `integral_d3_a.py`, `integral_d3_b.py` | I₃ < 0.3540 |
| `integral_d2_a.py`, `integral_d2_b.py` | I₂ < 0.6470 |
| `tables.py` | reads the logs, checks that A and B agree, bounds K₃, F₃, τ₀ and θ in ball arithmetic, prints both tables |
| `compare_logs.py` | compares new logs with `reference_logs/` |
| `verify.sh` | runs everything, or single parts |

Programs A and B of each pair were written separately and share no code. For Table 1 they do share the reduction of J₀ and Δ to seven numbers and the error estimate, both described in Appendix B of the paper.

## How to run

    python3 -m pip install -r requirements.txt
    sh verify.sh my_logs                        # everything, about 50 minutes on the machine of the reference logs
    sh verify.sh my_logs row4                   # one line of Table 1, both programs
    sh verify.sh my_logs tables compare         # after all other parts

Set `PYTHON` to use another interpreter and `THREADS` to change the number of threads (default 4). One process runs at a time and needs up to 2 GB of memory.

| part | content | must end with |
|---|---|---|
| `integrals` | the four programs for I₃ and I₂ | OK |
| `one` | nine values of U; then controls: U = 5, flux 0, equal potentials on both blocks | OK (18 lines), then REFUSED (6 lines) |
| `row1` ... `row10` | the lines of Table 1 | OK |
| `control1` | U = 5, t' = 1/64: (H1) holds, but Δ > 1 | REFUSED |
| `control2` | U = 2, t' = 1/32 with flux 0: J₀ is not positive | REFUSED |
| `control3`, `control4`, `control5` | a shift slightly above the next level, in the sector with 6, 7, 8 electrons | REFUSED |
| `tables` | prints Tables 1 and 2 | `RESULT TABLES OK` |
| `compare` | comparison with `reference_logs/` | `58 logs compared, 0 differences, 0 missing` |

One case alone: `python3 two_plaquettes_a.py 2 1 32` (arguments: numerator and denominator of U, 1/t'), `python3 one_plaquette_a.py 2 1` (U).

## What is rigorous

- `two_plaquettes`: floating point only proposes matrices and vectors. Every accepted statement is checked in exact integer or rational arithmetic. Program A uses products of integer matrices in double precision whose partial sums stay below 2^53; they are exact, and each is tested again modulo a prime.
- `one_plaquette`: program A uses exact inertia over the rationals and ball arithmetic (Arb, through python-flint). Program B uses characteristic polynomials over the rationals with certified roots, and residuals in exact integers; the last error bounds are converted to double precision.
- `integral`: ball arithmetic, exact counting, interval arithmetic.
- The column "limit of Delta" of the second table comes from program A in ball arithmetic and from program B in double precision.

The reference logs were made with Python 3.12.13, numpy 2.5.4, scipy 1.18.1, python-flint 0.9.0 (FLINT 3.6.0) and mpmath 1.4.1 on an Apple M-series computer.
