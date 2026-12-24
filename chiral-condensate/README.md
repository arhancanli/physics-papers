# A lower bound for the chiral condensate in strongly coupled SU(3) lattice gauge theory with one staggered fermion field, for all 0 <= beta <= 1/2

Arhan Canli. Version 1, December 2026. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers

| file | content |
|---|---|
| `chiral-condensate.pdf`, `chiral-condensate.tex` | the paper and its source |
| `programs/` | both programs of the certificate, the lattice sums, tests, `verify.sh`, `requirements.txt` |
| `programs/second/` | a second set of test programs, written separately from the text of the proof |
| `logs/` | reference outputs of a complete run of `verify.sh` (stage full) |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

The model: Euclidean lattice gauge theory in four dimensions, gauge group SU(3), one staggered fermion field, Wilson's plaquette action,
beta = 6/g^2, even sides, antiperiodic fermions. The condensate is taken in the usual units (hopping 1/2), and the fermion mass goes to zero
AFTER the infinite-volume limit (sides to infinity with bounded ratios).

1. All sides large: the condensate is at least 0.232 for every beta in [0, 1/2], at least 0.60 for beta <= 1/4 and at least 0.68 for beta = 0.
   So the U(1) remnant of chiral symmetry of the lattice action is spontaneously broken.
2. Fixed even extent N_t >= 8 in time: at least 0.089, 0.56 and 0.65 in the same three cases.
3. Large hopping in time (factor gamma), fixed N_t, small beta: the condensate vanishes. An existence statement; no constants are computed. Results of
   this type were proved before for SU(2) by Tomboulis and Yaffe (1984, 1985) and for SU(N) at large chemical potential by Tomboulis (2013, 2014).

The infrared bound behind it (Proposition 3.3, Lemma 3.4) holds for every beta >= 0. The condensate is proved only up to beta = 1/2.

## Limits

- Strong coupling only. Simulations that aim at the theory without lattice use beta of about 6 and more. Nothing is proved there.
- Only the U(1) symmetry of the staggered action; one staggered field; no other lattice fermions.
- No particle mass, no confinement, no transition temperature.
- Computer-assisted: one inequality in four real variables is certified by interval arithmetic, by two separately written programs; two lattice sums are
  bounded with ball arithmetic.
- The papers of Salmhofer and Seiler (1991) on the strong-coupling limit are known to us by their abstracts only. Nothing here is called new in comparison
  with them.
- No specialist from outside has reviewed the proof or the programs.

These sentences would be wrong or are not proved here: "chiral symmetry breaking is proved for the strong force of nature"; "the result holds for physical quarks";
"the chiral transition temperature is computed".

## How to verify

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 quick      # about one minute
    sh programs/verify.sh python3 full       # 10 to 30 minutes, less than 300 MB of memory

Start it in this folder. A C++17 compiler is needed. The last line is ALL VERIFIED, or FAILED with exit code 1. The outputs go to `verify-out/`.

| check | program | proof or test |
|---|---|---|
| inequality F > 0 (Lemma 6.2) | `inequality_1.cpp`, `inequality_2.py` | proof, interval arithmetic |
| lattice sums (Lemma 4.2) | `lattice_sum.py`, `lattice_sum_time.py` | proof, ball arithmetic |
| wrong numbers must be refuted | `inequality_1.cpp` with beta = 0.6 and with b = 0.0150 | control |
| kernel and signs (Lemmas 3.1, 3.2) | `ingredients.py`, `second/kernel.py`, `second/signs.py` | test |
| Gaussian domination (Proposition 3.3), with wrong signs as controls | `second/ring.py`, `second/gaussian_domination.py`, `second/monte_carlo_2d.py` | test |
| formulas (6.1) to (6.4), column of Section 7 | `second/formulas.py` | test |
| one-link integral and bound (a1) | `ingredients.py`, `second/onelink_formula.py` | test |
| F against the true value | `spot.py`, `lower_bound_test.py`, `second/inequality_true.py`, `second/inequality_grid.py`, `second/compare.py` | test |
| lattice sums directly | `second/lattice_sums_direct.py` | test |
| small lattices, exact determinant | `monte_carlo.py` | test |

The files in `logs/` come from the programs in this folder (macOS, arm64). The checks of the stage `full` were run one by one, with the same script.
Floating-point outputs can differ in the last digits on other machines; only the lines RESULT count.
