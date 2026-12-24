# Saturated lattice and heavy quarks at infinite coupling: a proof that at zero temperature the baryon density jumps from 0 to 1 per site in SU(3) lattice gauge theory with one staggered quark field of mass am >= 3

Arhan Canli. Version 1, December 2026. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers

| file | content |
|---|---|
| `nuclear-matter.pdf`, `nuclear-matter.tex` | the paper and its source |
| `programs/` | three programs for the certified inequality, controls, tests, `verify.sh`, `requirements.txt` |
| `logs/` | reference outputs of all checks of `verify.sh` (stage full), each called alone by its name |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

The model: Euclidean lattice gauge theory in four dimensions, gauge group SU(3), one staggered quark field with chemical potential mu, box
(Z/L)^3 x Z/N_t with L a multiple of 4 and N_t even, antiperiodic quarks. The quarks are heavy. The dense phase is the saturated lattice: one baryon on every site.
M = 2am, and P_0 is the pressure of the vacuum (mu = 0) in lattice units.

1. Infinite coupling (beta = 0), temperature zero, quark mass am >= 3: the baryon density is exactly 0 below and exactly 1 per site above mu_c, and
   3 mu_c = P_0. Every droplet of N baryons has a positive surface energy, at least b for each boundary bond, with M^2 b >= 0.02 for 6 <= M <= 7, >= 0.04 for
   7 <= M <= 10 and >= 0.1 for M >= 10. To leading order for heavy quarks two static neighbouring baryons attract with 3/(4 (am)^2).
2. Infinite coupling, low positive temperature, very heavy quarks (M >= M_1, N_t >= c_1 M^2): the density jumps by at least 0.9. The constants exist but are
   not computed.
3. Temperature zero, small beta = 6/g^2 (M >= M_2, beta <= beta_2): the density still jumps from exactly 0 to exactly 1. The constants exist but are not computed.

The transition is known from mean-field theory and simulations (Karsch and Muetter 1989; de Forcrand and Fromm 2010; Kim, Pattanaik and Unger 2023, with a quark mass
and small beta). For massless quarks and large mu Tomboulis (2013, 2014) proved that chiral symmetry is not broken. The paper gives a proof of the jump.

## Limits

- Heavy quarks only: am >= 3 is a mass above the cutoff of the lattice. Nothing is proved for light quarks.
- Very strong coupling only. Simulations that aim at the theory without lattice use beta of about 6 and more.
- The dense phase is a lattice effect. It is not the matter of real nuclei, and no binding energy of nature is computed.
- The jump for am >= 3 is proved at temperature zero. At a fixed positive temperature the jump is expected to disappear for heavy quarks.
- Nothing is proved for positive temperature together with beta > 0.
- Only one inequality of statement 1 is certified by computer. Statements 2 and 3 have a proof on paper only, and no program checks them.
- The sign problem of simulations is not solved.
- No specialist from outside has reviewed the proof or the programs.

## How to verify

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 quick      # about one minute
    sh programs/verify.sh python3 full       # about 10 minutes, at most about 120 MB of memory

Start it in this folder. A C++17 compiler is needed. The last line is ALL VERIFIED, or FAILED with exit code 1. The outputs go to `verify-out/`.

| check | program | proof or test |
|---|---|---|
| inequality M^2 b >= 0.02, 0.04, 0.1 (Lemma 5.2) | `certificate_1.py`, `certificate_2.py`, `certificate_3.py` | proof: ball arithmetic, exact rational numbers, interval arithmetic |
| the same inequality on [5, 7], where it is false, must be refused | `certificate_1.py`, `certificate_2.py` | control |
| exact sums over all 65536 subsets of the 4x4 torus: formula (2.3), Lemma 4.1, Lemma 4.2, Theorem 1.1(a) | `loops_4x4.cpp` | test |
| signs of all loops, by the traces of a separately written transfer matrix | `transfer_matrix.py`, `transfer_matrix.cpp`, `slice.h` | test |
| wrong signs must be detected | `transfer_matrix.py ... wrong` | control |
| average of the determinant over random SU(3) matrices | `determinant_average.py` | test |
| steps of Lemma 4.2 with random matrices | `gain.py` | test |
| last passages and excursions (Lemmas 5.1 and 8.3) | `last_passages.py`, `excursions.py` | test |
| positive beta, sums with fixed quark number | `beta_positive.py` | test |
| energies of droplets in small boxes (Table 1) | `energies.cpp` | test, floating point |

The files in `logs/` come from the programs in this folder (macOS, arm64). Floating-point outputs can differ in the last digits on other machines; only the lines
RESULT count.
