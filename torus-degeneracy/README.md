# Kapit-Mueller bosons on the torus: a uniform gap at filling 1/2, and the exact degeneracy of the ground states at fillings 1/2 and 1

| file | content |
|---|---|
| `torus-degeneracy.pdf`, `torus-degeneracy.tex` | the paper and its source |
| `programs/` | two programs that certify every printed constant, negative controls, floating-point illustrations, reference logs, and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Two companion papers are in the same place, https://github.com/arhancanli/physics-papers:

- folder `laughlin-contact-gap`: a uniform gap for the contact interaction V_0 in the lowest Landau level. The gap in this paper uses its torus theorem as input. That proof is computer-assisted and has had no external human review.
- folder `lattice-boson-gap`: the same lattice bosons on the infinite lattice.

## What the paper proves

Bosons on an L1 x L2 torus of the square lattice, Kapit-Mueller hopping (infinite range, Gaussian decay), magnetic flux phi per cell, on-site repulsion of any strength U, hard core included. The number of flux quanta phi L1 L2 is an integer; nothing else is assumed about L1 and L2. All statements hold for every twist of the boundary conditions.

Proved in this paper alone:

1. The lowest band is flat and consists of the lowest-Landau-level functions of the torus, restricted to the sites. It has phi L1 L2 states, an explicit distance to the next band, and Chern number 1. Range: 0.008 <= phi <= 0.992.
2. Two-body repulsion at filling 1/2, 0.008 <= phi <= 0.496: the ground-state energy is 0 and the degeneracy is exactly 2. Three-body repulsion at filling 1, 0.008 <= phi <= 0.33: exactly 3 for even and exactly 1 for odd particle number. The Chern numbers over the torus of twists are 1, 3 and 1.
3. Two implications. A gap of the continuum contact Hamiltonian on the torus gives a gap of the lattice model, with explicit constants. A gap larger than 1/3 of the planar contact Hamiltonian (unit: the energy of one pair in contact) gives a gap on all large tori.

Proved with one input, the torus gap H^2 >= 0.4716 H of the companion paper `laughlin-contact-gap` (computer-assisted, no external human review):

4. Two-body repulsion at filling 1/2, flux 0.008 <= phi <= 0.47, both sides at least 9/sqrt(pi phi): the gap above the two ground states is bounded below by a positive number that depends on phi, U and t only, not on the size, the particle number and the twist. For flux up to 0.496 the same holds on all large enough tori. So at filling 1/2 the model is a fractional Chern insulator in this sense: exactly two ground states, a uniform gap, twist-averaged Hall conductance 1/2 per ground state. Example, flux 1/3, U = t, both sides at least 9: gap at least 0.0066 t; hard-core bosons: 0.0080 t.

Two public statements of other authors can take the place of the input, with smaller constants and on larger tori: Hou, with advice from Wu (torus, 1/3; flux up to 0.466), and Seidel and Tang (plane, 0.5347; flux up to 0.455, with implication 3). Neither has been independently reviewed, and we have not checked them.

## What was known

The numbers of ground states in item 2 are not new as statements. Kapit and Mueller (2010) describe the two Laughlin states on finite square tori of the lattice. Liu, Bergholtz and Kapit (Phys. Rev. B 88, 205101, 2013) and Behrmann, Liu and Bergholtz (Phys. Rev. Lett. 116, 216802, 2016) state the exact degeneracies at every finite size; the second paper gives a one-sentence argument and exact diagonalisation. The paper adds a complete proof, for all sides with phi L1 L2 an integer, all twists, all U and an explicit range of the flux, the Chern numbers, and the uniform gap. For the continuum torus the count is known from the literature; the paper gives the credit and writes the proofs out. Our search for earlier proofs was short, is described in the paper, and does not prove that there is none.

## Limits

- Item 4 rests on the input named there.
- For three-body repulsion no gap is stated.
- Not shown: stability under any perturbation; that no local measurement distinguishes the ground states; a uniform gap for thin tori; anything for hopping of finite range; the Hall conductance at a fixed twist.
- Electrons, Coulomb forces and real materials are not covered.
- The constants are small and not optimised.
- No external human review, neither of this paper nor of the input. The programs check numbers and small examples only; that the lemmas imply the theorems is proved in the text, and this part has to be read.

## How to verify

Python 3.10 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS                       # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt

    sh programs/verify_all.sh python3 constants       # the certified constants and the controls: a few seconds
    sh programs/verify_all.sh python3                 # everything: three to six minutes

The last line must begin with `RESULT verify_all PASS`. `programs/README.md` describes the parts.

## Author, licence, use of AI

Arhan Canli. Version 2, 23 December 2026; version 1: 23 December 2026. Version 2 adds one sentence and one reference on a Lean formalisation by spqlife. Paper and programs: CC BY 4.0, see `LICENSE`. Programs: https://github.com/arhancanli/physics-papers

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.

No external human review yet. Corrections are welcome.
