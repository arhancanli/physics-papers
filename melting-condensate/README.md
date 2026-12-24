# Explicit bounds for chiral symmetry breaking and its loss at high temperature in strongly coupled lattice gauge theory with one staggered fermion field

Arhan Canli. Version 1, December 2026. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers

| file | content |
|---|---|
| `melting-condensate.pdf`, `melting-condensate.tex` | the paper and its source |
| `programs/` | the certificates (two programs each), tests, controls, `verify.sh`, `requirements.txt` |
| `logs/` | reference outputs of a complete run of `verify.sh` (stage full) |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

The model: Euclidean lattice gauge theory in three space dimensions and one time dimension at infinite coupling (beta = 0), gauge group SU(3) or U(3),
one massless staggered fermion field, hopping in time multiplied by gamma, N_t slices in time. The symmetry is the exact U(1) remnant of chiral
symmetry, the same on both sides of all statements.

1. U(3), every even N_t >= 4 and every volume: no condensate for gamma^2 > (5/2) N_t.
2. The limit N_t -> infinity with T = gamma^2/N_t fixed exists in a fixed volume and is a quantum spin model (known from work of Klegrewe and Unger, 2020).
3. In this limit: SU(3) has a chiral condensate for 0 < T <= 1 and none for T > 1.7, where correlations decay exponentially.
   U(3): condensate for T <= 1.2, none for T > 2.5.
4. Fixed N_t: a condensate for 1 <= gamma^2 <= 2.25, 2.75, 3, 3.25 for N_t = 4, 6, 8, 12 (both groups); none for SU(3) if gamma^2 >= 24 N_t.
   For N_t = 4 and SU(3): condensate for 1 <= gamma^2 <= 2.25, none for gamma^2 >= 96; in between nothing is proved.

For comparison: simulations of the same limit model put the transition at T = 1.4276 for SU(3) (Klegrewe and Unger, 2020) and at 1.8843 for U(3)
(Unger and de Forcrand, 2011).

## What is not proved

- That there is one single transition point. Between the proved ranges lies at least one transition.
- Anything at finite coupling, beta > 0, or for a theory without lattice.
- That in item 3 the infinite volume may be taken before N_t -> infinity. In the proofs N_t -> infinity comes before the infinite volume, and the mass
  goes to 0 at the end. On the cold side the other order is open; on the hot side it is proved for U(3), and for SU(3) only for T >= 24.
- Anything for SU(3) and N_t = 4 between gamma^2 = 2.25 and 96.
- T = gamma^2/N_t is a temperature in lattice units of this limit only, not a temperature in physical units.
- That the model has two phases in kind is not new: see Salmhofer and Seiler (1991, U(N) with N <= 5, known to us from the abstracts only), Tomboulis and Yaffe
  (1984, 1985, SU(2)), and our paper on the chiral condensate at small beta. We add explicit numbers on both sides and the treatment of the baryons of SU(3).
- No specialist from outside has reviewed the proof or the programs.

## How to verify

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 quick      # certificates, exact tests, controls
    sh programs/verify.sh python3 full       # also the floating-point tests; a few minutes, less than 600 MB of memory

Start it in this folder. A C++17 compiler is needed. The last line is ALL VERIFIED, or FAILED with exit code 1. The outputs go to `verify-out/`.

| check | program | proof or test |
|---|---|---|
| bond energy (Lemma 4.5) | `energy_1.py`, `energy_2.cpp` | proof, positive terms with error margins |
| lattice sums (Lemma 5.3) | `lattice_sum_1.py`, `lattice_sum_2.cpp` | proof, upper sums with error margins |
| polymer sum (Lemma 6.2) | `polymer_sum.py` | proof, exact fractions |
| T = 1.1 instead of 1; N_t = 4, gamma^2 = 2.7; T = 20 instead of 24; SU(3) without baryon loops | `energy_1.py control`, `lattice_sum_1.py`, `polymer_sum.py`, `reduction.py` | controls that must fail |
| word lemmas (Lemmas 3.1, 3.2), one column (Lemma 6.1) | `words.py` | test, exact arithmetic |
| reduction to spins and baryon loops (Section 2) | `reduction.py` | test |
| Gaussian domination, commutators, hot inequalities (Sections 3, 4) | `spin_tests.py` | test |
| the expectation does not always increase with the couplings (Section 8) | `monotonicity.py` | floating-point search |

Floating-point outputs can differ in the last digits on other machines; only the lines RESULT count.
