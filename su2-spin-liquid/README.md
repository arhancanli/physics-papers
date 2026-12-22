# A uniform gap for SU(2)-symmetric chiral spin liquids of Yao-Lee type

| file | content |
|---|---|
| `su2-spin-liquid.pdf`, `su2-spin-liquid.tex` | the paper and its source |
| `programs/` | three check programs, their output, and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

The models are exactly solvable and have exact SU(2) symmetry. Each site is a triangle of three spins 1/2. There are two models: (S) on the star lattice, with coupling J inside the triangles of the lattice and J' between them, and (K) on the honeycomb lattice, with a three-site term of strength kappa.

1. For 0 < J'/J < sqrt(3) in model (S) and 0 < |kappa| <= |J|/1000 in model (K), on all sufficiently large tori of bounded aspect ratio, every state with n flux defects has at least the energy of the ground state plus a constant times n. The constant does not depend on the size. In model (K) it is 0.027 |J|. In model (S) at J' = J it is 0.012 J, for tori of side at least 850 that are not exponentially long.
2. Model (S) has six ground states up to a tiny splitting, three for each sign of the chirality, so time reversal is broken spontaneously. Model (K) has three, or one if J < 0 and the number of cells is odd. All of them are singlets of the total spin, and there is a uniform gap above them.
3. The statements hold for the models of spins 1/2 with any positive coupling that favours total spin 1/2 on each triangle of three spins.
4. In the infinite plane an isolated vortex carries half-odd-integer spin, and two vortices can be separated at bounded cost.
5. The gap, the number of ground states and their singlet character survive all sufficiently weak SU(2)-symmetric perturbations of finite range. In model (S) the perturbation must also respect time reversal. Without SU(2) symmetry of the perturbation the gap and the number of ground states survive.

## Limits

- The interactions involve six and nine spins. Nothing is proved about Heisenberg models with two-spin exchange.
- The anyon theory SU(2)_2 is an identification. Braiding is not proved. That the spin of a vortex is exactly 1/2 is seen in the numerical tests but not proved.
- The admissible strength of the perturbation is not explicit and would be extremely small.
- The size of the torus from which the statements hold is explicit only for model (S) at J' = J.
- The proof uses energy bounds for the corresponding models with one Majorana flavour, from the paper "A uniform spectral gap in the Yao-Kivelson model throughout its phase with odd Chern number". Section 2 of the paper lists what is used.
- The models and the physical picture are due to Yao and Lee (2011). Section 1.4 says what was known.
- The proof has not been reviewed by a human specialist. The programs test the algebra on small systems only; the proof is in the text and has to be read.

## How to verify

Python 3.12 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS                # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/run_all.sh python3             # five to ten minutes, below 1 GB of memory

Each program ends with a line `RESULT ... OK`. `programs/README.md` says what each part tests.

## Author, licence, use of AI

Arhan Canli, 22 December 2026. Paper and programs: CC BY 4.0, see `LICENSE`.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. No human specialist has reviewed the proof yet. Corrections are welcome: please open an issue.
