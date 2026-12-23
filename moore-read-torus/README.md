# A uniform spectral gap for the bosonic Moore-Read state on large tori, and for a lattice model with exact degeneracy

| file | content |
|---|---|
| `moore-read-torus.pdf`, `moore-read-torus.tex` | the paper and its source |
| `programs/` | the planar certificate, two programs for every finite computation, negative controls, floating-point illustrations, reference logs, and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

1. Continuum. Bosons in the lowest Landau level on a flat torus, with the three-body contact interaction whose zero-energy states are the Moore-Read states. If the shortest period is at least 14.5 magnetic lengths, there is no energy strictly between 0 and 0.05; from 16 magnetic lengths on, none between 0 and 0.05205. The unit is the energy of three particles in contact. This holds for every shape of the torus, every twist, every flux and every particle number.
2. Lattice. Bosons on an L1 x L2 torus of the square lattice with Kapit-Mueller hopping (infinite range, Gaussian decay) and an on-site repulsion U that acts when three bosons meet, of any strength up to the constraint of at most two bosons per site. Flux phi per cell between 0.008 and 2/11, phi L1 L2 an integer, both sides at least 14.5 magnetic lengths (for phi = 1/6 this means 15 sites, for phi = 1/7 it means 16). At filling one there are exactly 3 ground states if the particle number is even and exactly 1 if it is odd, and the gap above them is bounded below by a positive number that does not depend on the size. This number is below 1e-5 t: about 8e-6 t for phi = 1/6 and U = t, and only about 1e-10 t for phi = 0.008. The Hall conductance is 1 per ground state, averaged over the twists.

## Limits

- Bosons with an artificial three-body repulsion. Nothing is proved here for two-body forces, electrons, Coulomb forces or real materials.
- The constants are tiny and not optimised. The smallest gap found numerically in the continuum model on tori of the allowed size, with three to five particles, is 0.66, against the proved 0.05.
- Thin tori are not covered. A minimal size is necessary: at the shortest period 1.94 a numerical gap is 0.016.
- No braiding statistics, and no proof that local measurements cannot distinguish the ground states.
- No stability under any perturbation.
- The proof rests on a finite certificate for the plane (63 matrix inequalities, checked by two programs) from the paper https://github.com/arhancanli/moore-read-gap. This finite part of the certificate, condition (F1), is also checked in Lean 4, as one theorem about 4, 5 and 6 bosons in the plane that uses only the three standard axioms of Lean. In the plane, the gap for every particle number is also proved in Lean, with the constant 1/25. The passage to the torus and to the lattice, the remaining scalar estimates of this paper and its theorems are not checked in Lean. The Lean files are in the folder `lean` of https://github.com/arhancanli/moore-read-gap.
- The number of ground states and the Chern numbers are proved in the companion paper, folder `torus-degeneracy` of https://github.com/arhancanli/physics-papers.
- The paper was reviewed internally by AI systems only; no external human review.

## What was known

Lattice models whose exact zero-energy states are the Moore-Read states are not new, and neither are the numbers 3 and 1; the paper names the sources. We know of no earlier proof of a gap, uniform in the particle number, for a non-Abelian quantum Hall state on the torus or for a lattice model. Our search was limited. It is described in Section 1.3 of the paper and does not prove that there is none.

## How to verify

Python 3.12 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS                    # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3              # all parts, one processor core
    sh programs/verify_all.sh python3 lattice_a    # one part; the names are in programs/README.md

The last line must begin with `RESULT verify_all PASS`. The programs check numbers and small examples only. That the lemmas imply the theorems is proved in the text, and this part has to be read.

## Author, licence, use of AI

Arhan Canli. Version 3, 23 December 2026; versions 1 and 2: 23 December 2026. Version 2 added one sentence and one reference on a Lean formalisation by spqlife. Version 3 brings two statements on what has been checked in Lean up to date; nothing else has changed. Paper, certificate and programs: CC BY 4.0, see `LICENSE`. Programs: https://github.com/arhancanli/physics-papers

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.

Corrections are welcome.
