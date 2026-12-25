# When is a line of trapped ions the ground state?

A bound for every number of ions and the sharp threshold for long chains

Arhan Canli

| file | content |
|---|---|
| `line-of-trapped-ions.pdf`, `line-of-trapped-ions.tex` | the paper and its source |
| `programs/` | the programs |
| `logs/` | complete output of the runs behind the paper; `verify_summary.txt` is the output of `verify.sh` |
| `verify.sh` | runs everything again |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Link: https://github.com/arhancanli/physics-papers/tree/main/line-of-trapped-ions

The proofs and programs were made by AI systems; no human specialist has checked them.

## What the paper proves

Classical energy of N equal ions in a static harmonic trap; a = (transverse / axial frequency)^2; a_c(N) = value below which the straight line is unstable.

1. Every N: the line is the only arrangement of lowest energy if a >= (64/27) a_c(N). Proof of one page, no computer.
2. There is N_1 such that for all N >= N_1 the exact condition is a >= a_c(N). Computer-assisted.
3. Infinite chain with equal distances: the line is optimal exactly up to the instability. Computer-assisted.
4. a_c(N) = (63 zeta(3)/128 + o(1)) N^2 / ln N. The constant was found by Dubin (1993) with a density approximation; here it is proved.
5. 3 <= N <= 9: the exact condition is a >= a_c(N). Computer-assisted. For 3 <= N <= 8 this was proved before by E. J. Moreno Mejía (Zenodo 24606002, 27 November 2026), with the same plan of proof and other programs.

## Limits

- N_1 is not computed; with the proof as written it would be enormous. Between N = 9 and N_1 only the factor 64/27 is proved.
- Ideal static harmonic trap, classical ions at rest: no micromotion, no temperature, no quantum effects.

## How to run the programs (this does not verify the proofs)

    sh verify.sh PYTHON WORKDIR        (N = 3 to 9, infinite chain, controls: about 10 minutes, one core, below 300 MB)
    sh verify.sh PYTHON WORKDIR 10     (also N = 10: about 20 minutes more)

Needed: a C++17 compiler (`c++`) with IEEE double precision, Python 3 with `python-flint` (0.9) and `numpy`. The last line must be `RESULT verify PASS`.
Do not compile with options such as `-ffast-math`: the error bounds need rounding to nearest after every operation.

| program | task |
|---|---|
| `covA.cpp` | program A for N ions: interval arithmetic, neighbourhood of the line and covering by boxes |
| `localB.py`, `covB.cpp` (with `ball.h`) | program B for N ions: neighbourhood of the line (Arb), covering by dyadic boxes |
| `winA.cpp` | program A for the window inequality (W), outside the small cube and inside |
| `winB.cpp`, `winlocalB.py` | program B for (W), outside and inside the cube |
| `scalarA.py`, `scalarB.py` | conditions (S) and (F) and the pair inequalities of Lemma 3.1; in the output, G(s) is the largest value of -F(d,s) over d (inequality (3.4)) and `inequality (G)` is (3.5) |
| `window_table.txt` | the table of Appendix A |
| `control_table_1.txt`, `control_table_2.txt` | changed tables; the programs must reject them |
| `make_figure.py` | floating point data of Figure 1 and of Section 9 |

Programs A and B were written separately. The options `frontier=` and `boxes=` of `covA` and `covB` divide a long run into parts.
