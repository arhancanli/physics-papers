# Programs

Five finite statements of the paper depend on a computer. Each has at least two separately written programs that share no code. All programs use one thread and less than 600 MB.

| part of `verify_all.sh` | statement | files | time |
|---|---|---|---|
| `plaquette-A` | Proposition 2.1 and Table 1, nine values of U | `plaquette_ball.py U_num U_den`: ball arithmetic (Arb), tensor product of two plaquettes | 20 s |
| `plaquette-B` | the same | `plaquette_integer.py U_num U_den`: fractions and integers, Slater determinants on eight sites | 40 s |
| `cube-A` | Lemma 3.3, classes | `cube_search.py`: breadth-first search over the 65536 configurations | 2 s |
| `cube-B` | the same | `cube_union.c`: union-find over all hops | 1 s |
| `paths-A` | path lengths: 12 hops in Lemma 3.3; 6, 7, 10 hops, or one exchange and two hops, in Section 7.2 | `paths.c`, `paths3.c`: complete enumeration | 40 s |
| `paths-B` | the same | `paths_check.c`: complete enumeration, other code (*) | 10 s |
| `certificate-A` | Proposition 5.3 | `cert_a_all.py`, `interval.py`, `boxes_a_all.json`: interval arithmetic in double precision, uniform cells, 24 boxes | 15 s |
| `certificate-B` | the same with its own list | `cert_b_all.py`, `cert_b_all.cpp`, `boxes_b_all.json`: Arb for constants and the last inequality, C++ with outward rounding for the sums, 34 boxes | 15 s |
| `certificate-B-list-A` | the same for the 24 boxes of program A, which Section 7 uses | `cert_b_list_a.py` (program B, list of program A) | 10 s |
| `constants-ball` | all inequalities between numbers in Section 7, for every lambda <= 10^-80 | `constants_ball.py`: ball arithmetic, 160 bits (*). Input: Table 1 and the list of 24 boxes | 5 s |
| `constants-ball-list-B` | the same with the 34 boxes of program B | `constants_ball.py list-b` | 10 s |
| `constants-A` | the same numbers at lambda = 10^-80, search of the parameters | `lambda0_a.py [N]`: 60 digits, no enclosures | 3 s |
| `constants-B` | the same with rounded parameters, own code | `lambda0_b.py`: 50 digits, no enclosures; also tests of the lemmas | 3 s |
| `plaquette-controls`, `cube-controls`, `certificate-A-controls`, `certificate-B-controls`, `constants-controls` | altered input must be refused | `controls.py` | 1 min |
| `tests` | not part of the proof: Lemma 2.2 and formula (2.7) on six plaquettes; Lemma 4.3 and the expansion of Proposition 4.1 on a ring of four sites; paths of Lemma 3.4 for random sets; Theorem 3.1(b) by exact diagonalisation; Section 7.3 on rings and small tori (*) | `tests/` | 10 s |
| `count` | not part of the proof: the identity between (3.10) and (3.13) and the bound (3.12) against exact sums over words on small clusters | `tests/count_words.py` (*) | 1 min |
| `paper` | the numbers printed in the paper against the logs in `../logs` | `check_paper.py` | 1 s |

(*) written by AI systems that had no part in the paper, during a critical reading of it.

## How to run

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3                        # everything
    sh verify_all.sh python3 cube-A certificate-B   # single parts

After a full run the last line must be `ALL VERIFIED`, after a run of single parts `PARTS VERIFIED: ...`. The exit status is 1 if anything fails or Python is missing. Set `OUT` to keep the logs in a folder of your choice, `CC` and `CXX` to choose the compilers. The reference output in `../logs` was made on macOS (arm64). On another machine the last digits of `plaquette-A` can differ, because the proposed vectors differ. What counts are the lines that start with CERT and RESULT.

## Where the programs come from

The two plaquette programs are those of the paper "Pair order from repulsion away from half filling: a scaling-limit theorem for coupled plaquettes", the certificate programs those of the paper "Bose-Einstein condensation of hard-core lattice bosons in three dimensions at every density, and order of XY magnets in a uniform field"; only comments were changed, and the files with the boxes contain only the case that is needed here (spin 1/2, three dimensions, zero temperature, called `d3-half`). In the output of the certificate programs `n_0 >= s (S^2-m^2)` stands for the inequality of Proposition 5.3 with s in place of 0.0903; the smallest certified ratio is printed at the end of the line. The cube programs, the controls and the test of the twist formulas were written for this paper.

The multipliers in the two files with boxes come from a floating-point search (`cert_a_all.py search`), which is no part of the proof: a bad choice can only make the proof fail.

## Assumptions

`cert_a_all.py` relies on IEEE 754 double arithmetic with rounding to nearest, `cert_b_all.cpp` on IEEE doubles without contraction (`-ffp-contract=off`), the ball arithmetic on python-flint (Arb). `cube_union.c` and the programs for the paths use integers only.

## What the programs do not check

They check finite statements. That these imply the theorems is proved in the paper, and this part has to be read.
