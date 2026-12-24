# A positive lower critical field for the three-dimensional Bose-Hubbard model with finite repulsion

| file | content |
|---|---|
| `bose-hubbard-critical-field.pdf`, `bose-hubbard-critical-field.tex` | the paper (version 1, December 2026) and its source |
| `programs/` | two separately written sets of programs with controls, reference logs, and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

The model: bosons with nearest-neighbour hopping 1 and a finite on-site repulsion U > 0 on the periodic cubic lattice of side L, chemical
potential mu > -6, temperature zero. A gauge field A sits on the bonds, as if the bosons were charged. n_x is the number of bosons at the site x.

1. Theorem 2.1, explicit, for every L >= 3, every U > 0, every gauge field A and every set S of sites (no crowding):

       H_mu(A) - E_mu(A)  >=  sum over x in S of (U n_x^2 / 4 - C),      C = 6 + (72 + 6 mu)/U + (U/2 + 6 + mu)^2/U .

2. Theorem 2.2, explicit, for every U > 0: the energy of every state in every field is bounded from below by the covariant gradient of its order
   parameter, up to an error that is small when the ground state without a field has a condensate.
3. Theorem 2.5: let the magnetic field B be static and classical, with the energy (1/2g^2) sum (B_p - H_p)^2, and 0 < U <= 21.5. For each
   chemical potential above -6 and below the left derivative of the energy per site at density 1/2, and also for each fixed density below a number
   rho_*(U) <= 1/2, there is a threshold H_0 = c min(g^2, 1) > 0 that does not depend on L: for |H| < H_0 and all large L the state of
   lowest total energy has B = 0 on every plaquette. Theorem 2.6 is the bound for all fields behind it.
4. Lemma 2.4: rho_*(U) >= 0.0167 for all 0 < U <= 21.5. This bound is poor. The larger values in Section 14 are floating point and not proved.

## Limits

- H_0 and the size L_0 have no numbers (the proof uses compactness). Theorems 2.1 and 2.2 are explicit.
- For fixed density the statement is not proved up to density 1/2. Nothing is said about one particle per site.
- Three statements come from earlier papers: condensation without a field and one inequality that is certified by programs (folder
  `bose-hubbard-every-repulsion`, version 2) and an elementary inequality for flux (folder `hard-core-critical-field`, version 2).
  The comparison of two copies (Lemma 3.1) is Theorem 2.2 of the folder `bose-hubbard-fixed-twist`, version 1; it is proved here again.
  Nothing in the present paper has been checked by a proof assistant.
- Temperature zero, three dimensions, a torus without surface, a static classical field, no force between different sites.
- A model: neutral atoms in optical lattices do not feel a magnetic field as charges do, and artificial gauge fields in such experiments are
  imposed from outside and have no energy of their own. No electrons, no real material. H_0 is a lower bound for the critical field of the model.
- The search for earlier work was limited. No human specialist has reviewed the proofs.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 logs        # a second: reference logs against the paper
    sh verify_all.sh python3             # about a minute, below 100 MB: runs everything again; last line: ALL VERIFIED

Only the exact fractions behind Table 2 are part of a proof; all other programs are tests in floating point. The certificate that the paper
takes from the folder `bose-hubbard-every-repulsion` has its own programs there. The paper was compiled with tectonic
(`tectonic bose-hubbard-critical-field.tex`).
