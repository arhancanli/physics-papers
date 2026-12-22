# A spectral gap above all zero-energy states of lattice bosons with Kapit-Mueller hopping: three-body repulsion, and two-body repulsion conditional on planar gaps

| file | content |
|---|---|
| `lattice-gap.pdf`, `lattice-gap.tex` | the paper and its source |
| `programs/` | two programs that certify every printed constant, negative controls, floating-point illustrations, reference logs, and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

Bosons on the infinite square lattice, Kapit-Mueller hopping (infinite range, Gaussian decay), magnetic flux phi per cell, on-site repulsion U. For every particle number the zero-energy states form a space of infinite dimension. The gap is the distance from zero to the rest of the spectrum. All bounds are independent of the particle number and hold for the band-projected model and for the full hopping model, up to infinite repulsion.

1. A comparison theorem. If a pair Hamiltonian made of projectors has a gap that is uniform in the particle number, a change of the one-particle inner product keeps a gap, with an explicit loss.
2. Three-body repulsion, Moore-Read type, flux at most 2/11: a uniform gap above all zero-energy states. This uses the planar gap 0.05205 from the paper "A uniform spectral gap for the bosonic Moore-Read parent Hamiltonian", version 2 (https://github.com/arhancanli/moore-read-gap), by the same author.
3. Two-body repulsion, Laughlin type: the same statement, CONDITIONAL on a planar gap that others have stated and that has not been reviewed: Shen's constant 1/3 for flux at most 0.466, or Seidel and Tang's constant 0.5347 for all flux below 1/2. Example, flux 1/3 and U = t: gap at least 0.0046 t or 0.0080 t.
4. Ideal bands (lowest-Landau-level functions times a fixed factor) with contact interaction: a lower bound for the gap, given a planar gap.

## Limits

- The gap lies above all zero-energy states, for each finite number of particles on the infinite lattice. A torus at filling exactly 1/2 or 1, with a finite number of ground states, is open here. So is any statement on infinitely many particles at positive density.
- Item 3 is conditional. We have not checked the two planar gaps it needs.
- The planar gap used in item 2 has a computer-assisted proof that no human specialist has reviewed.
- Truncated hopping, band dispersion and other perturbations are not covered.
- Electrons in a lattice, Coulomb forces, twisted MoTe2 and pentalayer graphene are not covered. Neither are the Hall conductance of the interacting model and the braiding of quasiparticles.
- The constants are small and not optimised.
- No human specialist has reviewed the paper. The programs check numbers and small examples only; that the lemmas imply the theorems is proved in the text, and this part has to be read.

## How to verify

Python 3.10 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS                       # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt

    sh programs/verify_all.sh python3 constants       # the certified constants and the controls: a few seconds
    sh programs/verify_all.sh python3                 # everything: two or three minutes

The last line must be `RESULT verify_all PASS`. `programs/README.md` describes the parts.

## Author, licence, use of AI

Arhan Canli, 23 December 2026. Paper and programs: CC BY 4.0, see `LICENSE`. Programs: https://github.com/arhancanli/physics-papers

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.

No human specialist has reviewed the proof. Corrections are welcome.
