# One lattice model of fermions with exact continuous chiral symmetry: a massless phase at weak coupling, and at strong coupling a condensate, an exponentially decaying fermion function and slowly decaying correlations of the order parameter

Arhan Canli. Version 1, December 2026. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers

This paper is about one simplified model on a lattice. It has no gauge field, it is not quantum chromodynamics, and no continuum limit is taken.
The proofs were made by AI systems; no human specialist has checked them.

| file | content |
|---|---|
| `both-phases.pdf`, `both-phases.tex` | the paper and its source |
| `programs/` | the two certificates, the tests, the controls, `verify.sh`, `requirements.txt` |
| `logs/` | reference outputs of a complete run of `verify.sh` (stage full) |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

The model: Euclidean lattice in four dimensions, one staggered fermion field, a coupling G between neighbours of the Nambu-Jona-Lasinio type,
and an exact continuous U(1) chiral symmetry that forbids a mass term. S is the two-point function of the fermions, M the condensate.

1. Weak coupling. There is a number G_1 > 0 such that for 0 <= G <= G_1, in infinite volume, S is Z_G times the free massless function plus a
   remainder O(G |x|^(-7/2)); the free one decays like |x|^(-3). With a mass m the condensate is at most C m, in every volume.
2. Strong coupling. For every G >= 3.9 two facts hold together: the condensate is positive, with 8 G M^2 >= 0.10 (infinite volume, then m -> 0),
   and S decays exponentially.
   The correlations of the order parameter tend to 0, but not faster than c r^(-6) at odd distances r on the axes, so not exponentially.

## What is not proved

- One single transition point. The condensate is zero for G <= G_1 and positive for G >= 3.9, so its behaviour changes at least once.
- Anything for G_1 < G < 3.9. The number G_1 is not computed; by a rough estimate the proof would give about 1e-17 or less.
- That the condensate is the cause of the exponential decay. The proof of the decay does not use the condensate.
- A continuum limit, or anything about particles in the physical world.
- That there is a particle without mass. Proved is only that there is no exponential decay in the channel of the order parameter.
- The proved rate of the decay is only 8.6e-5 per lattice step at G = 3.9; it is 0.12 at G = 5 and 0.47 at G = 10.

## What was known

Condensate at strong coupling for related models: Salmhofer and Seiler (1991; the limit G -> infinity of this model is contained in their work, as far
as we can tell from the abstract), Taggi (dimer model), Goto and Koma (2023, Hamiltonian lattice, discrete symmetry). Massless phase at weak coupling for a neighbouring
model: Pereira and Procacci (2000, Gross-Neveu model with a cutoff in d >= 3, known to us from the abstract), by a method that goes back to
Gawedzki and Kupiainen, Feldman, Magnen, Rivasseau and Seneor, Lesniewski, Benfatto, Gallavotti and Mastropietro. The tools at strong coupling
(reflection positivity, infrared bounds, sum rules) go back to Froehlich, Simon and Spencer and to Kennedy, Lieb and Shastry. Details are in Section 1.5 of the paper.

## How to run the programs (this does not verify the proofs)

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 quick      # the two certificates, tests in exact arithmetic, controls; about ten seconds
    sh programs/verify.sh python3 full       # also the floating-point tests; about a minute, less than 100 MB of memory

Start it in this folder. The last line is ALL VERIFIED, or FAILED with exit code 1. The outputs go to `verify-out/`.
ALL VERIFIED means that the programs gave the expected results. The proof uses a computer in one place only, the bound W < 1.24.

| check | program | proof or test |
|---|---|---|
| lattice integral W < 1.24 (Lemma 3.1) | `lattice_integral_1.py`, `lattice_integral_2.py` | certificate, two separately written programs |
| interpolation formula (Lemma 6.1) | `interpolation.py` | test, exact fractions |
| algebra of the flow (Lemmas 7.1, 8.1) | `flow_algebra.py` | test, generic matrices, a more general form |
| Sections 2 and 3 on small tori | `torus_1.py`, `torus_2.py` (exact), `torus_3.py` | tests by three methods |
| order G^2 of the two-point function; free function | `second_order.py`, `free_propagator.py` | floating-point tests |
| false statements that must be rejected | `controls.py`, `flow_algebra.py control` | controls |

The estimates of the multiscale expansion (Sections 4 to 8) are not checked by a program, apart from the algebra.
Floating-point outputs can differ in the last digits on other machines; only the lines RESULT count.
