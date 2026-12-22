# Programs for "Pair order from repulsion away from half filling"

Three steps of the proof depend on a computer. Each has two programs that share no code. Two more programs check the numbers quoted in Section 7. The rest of the proof is on paper.

## Part of the proof

| file | what it checks | method | time |
|---|---|---|---|
| `plaquette_ball.py U_num U_den` | Proposition 2.1 and Table 1 for U = U_num/U_den | ball arithmetic (Arb), tensor product of two plaquettes | 2 s |
| `plaquette_integer.py U_num U_den` | the same | fractions and integers, Slater determinants on eight sites | 10 to 20 s |
| `infrared_float.py` | Lemma 3.5 | double precision with a margin, upper sums | 5 s |
| `infrared_integer.py` | the same | integers with directed rounding, upper sums | 20 s |
| `bosons_float.py check boxes.txt` | Proposition 4.6 | double precision with a margin, upper sums | 2 s |
| `bosons_integer.py boxes.txt` | the same | integers with directed rounding, upper sums | 10 s |
| `graphs_float.py [directory]` | the numbers of Section 7 (v, the condition f < 1 for the graphs named there, the room for T and zeta) | double precision with a margin; reads the output of `plaquette_ball.py` in the directory, default `logs` | 1 s |
| `graphs_integer.py [directory]` | the same | fractions; reads the output of `plaquette_integer.py` | 1 s |

`boxes.txt` holds 66 boxes in the variables rho and y with the multipliers `lambda` (called nu in the paper) and `kappa`. It was found by
`bosons_float.py find boxes.txt`; how it was found does not matter for the proof, since both programs check the boxes and that they cover the rectangle.

Controls with wrong data must be refused: U = 5; the argument `wrong-edge` (a contact that joins edges of opposite d-wave sign);
`double-alpha` (twice the tuned ratio); `control` for the other programs (integrals enlarged by 10 per cent, multipliers divided by 4, a bipartite graph).

## Not part of the proof

`tests/six_plaquettes.py` (Lemma 5.1 and formula (5.1) by brute force), `tests/exact_small_tori.py` (the inequalities of Sections 3 and 4 on small
tori) and `tests/electrons_24_sites.py B` (two blocks of electrons at small lambda, uses `tests/plaquette_data.py`). Double precision, less than a minute together.

## How to run

Python 3.12 or newer.

    python3 -m pip install -r requirements.txt
    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    sh verify_all.sh python3             # two to four minutes; last line: ALL VERIFIED

One processor core and less than 1 GB of memory are enough. `verify_all.sh` writes to `out/` and compares with the reference output in `logs/`,
which was made with Python 3.12, python-flint 0.9.0, numpy 2.5.4 and scipy 1.18.1 on macOS (arm64). On another machine the last digits of the
double-precision logs may differ, and also those of `plaquette_ball`, because the proposed vectors differ. What counts are the lines starting with CERT and RESULT.

## What the programs do not check

They check finite inequalities. That these imply the theorems is proved in the paper, and this part has to be read.
