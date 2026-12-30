# A uniform spectral gap for lowest-Landau-level bosons with contact interaction, on tori and in the plane

| file | content |
|---|---|
| `v0-gap.pdf`, `v0-gap.tex` | the paper and its source |
| `certificate/` | the two certificates (torus, plane) and a description of their format |
| `programs/` | three verifying programs, altered certificates that must be refused, floating-point tests and illustrations, reference logs, and a README of its own |
| `lean/` | a formal proof in Lean 4 of the weaker bound with 1/3 in the plane, with a README and a licence (Apache 2.0) of its own |
| `LICENSE` | CC BY 4.0, for everything except `lean/` |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

Bosons in the lowest Landau level repel each other when they meet (contact interaction, Haldane's pseudopotential V_0). The Laughlin state at filling 1/2 has energy zero. The unit of energy is the energy of one pair with relative angular momentum zero.

1. Torus: H^2 >= 0.4716 H on every flat torus whose shortest period is at least 9 sqrt(2) = 12.73 magnetic lengths, for every shape, every twist, every number of flux quanta and every number of particles.
2. Plane: H^2 >= 0.4725 H for every number of particles.

So no energy lies strictly between 0 and these constants. The proof is computer-assisted: the text reduces the theorem to finitely many inequalities between explicit matrices, and the programs check these.

3. Checked in Lean 4: the weaker bound H^2 >= (1/3) H in the plane, for symmetric polynomials and every number of particles. This is the method of the paper with a smaller certificate. It covers neither the constants 0.4725 and 0.4716 nor tori. The step from polynomials to the whole N-particle space is short and is written out in Appendix B, but it is not part of the Lean text.

## Limits

- Nothing is shown for tori with a shorter period, in particular for thin tori. The certificate fails at 8.5 sqrt(2) magnetic lengths.
- Only the interaction V_0 is treated. The Coulomb interaction, other repulsions of positive range, and fermions are not covered.
- Stability under perturbations, disorder or mixing with higher Landau levels is not shown.
- Nothing is claimed on the sphere, the number of zero-energy states, the Hall conductance or quasiparticles.
- The constant in the plane is smaller than the constant 0.53475 stated by A. Seidel and X. Tang (version 0.7-draft, 17 December 2026). For the torus, X.-J. Hou, with advice from Y.-H. Wu (October 2026), states 1/3 for shortest period at least 20 sqrt(2) magnetic lengths; for the sphere, X. Shen (7 October 2026) states 1/3. An earlier Lean formalisation by spqlife (13 December 2026, https://doi.org/10.5281/zenodo.25147274) states a uniform gap on the square torus, with an explicit constant for at least 16 particles. On general tori the same author stated the larger constant 0.483 on 14 December 2026 (https://github.com/spqlife/laughlin-double-collision-gap, https://doi.org/10.5281/zenodo.25191636), before version 1 of this paper, which missed it: for shortest period at least 10 sqrt(2) magnetic lengths and at least two flux quanta per particle. What part 1 above adds to it are periods from 9 sqrt(2) on and every flux. On 27 December 2026, after versions 1 to 3 of this paper, A. Seidel and X. Tang published notes on flat tori (https://github.com/aseidelusa/laughlin-torus-gap, https://doi.org/10.5281/zenodo.25700800): a gap of at least 0.0106 times the lowest positive two-particle energy of the torus, for every number of flux quanta and also for thin tori, which are not covered here; on the tori of part 1 the constant above is larger. The paper has a table and the credits. We have not checked these works and do not use them.
- The proof is computer-assisted and reviewed internally (twice, by AI systems with their own programs). There has been no external human review. The programs check the finite inequalities and small examples only; that the lemmas imply the theorem is proved in the text, and this part has to be read.

## Changes

- Version 4, 30 December 2026: references added, no theorem changed. The notes of A. Seidel and X. Tang on flat tori (27 December 2026) are named.

- Version 3, 25 December 2026: references added and corrected; no change of results. The larger constant 0.483 of spqlife on tori is named.
- Version 2, 23 December 2026: the folder `lean`, Section 11 and Appendix B of the paper are new. Version 1: 23 December 2026.

## How to verify

Python 3.10 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS                       # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt

    sh programs/verify_all.sh python3 proof           # programs A, B, C on both certificates: about two minutes
    sh programs/verify_all.sh python3                 # everything: about five minutes

The last line must be `RESULT verify_all PASS`. `programs/README.md` describes the parts. The Lean proof is independent of these programs; `lean/README.md` says how to compile it.

## Author, licence, use of AI

Arhan Canli. Version 4, 30 December 2026; version 3: 25 December 2026; versions 1 and 2: 23 December 2026. Version 2 adds the folder `lean`, Section 11 and Appendix B of the paper, and the reference to the work of spqlife; theorem, proof, constants, certificates and programs are unchanged. Paper, certificates and programs: CC BY 4.0, see `LICENSE`; Lean files: Apache 2.0, see `lean/LICENSE`. Programs: https://github.com/arhancanli/physics-papers

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.

Corrections are welcome.
