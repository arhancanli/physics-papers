# A uniform spectral gap in the Yao-Kivelson model

| file | content |
|---|---|
| `yao-kivelson-gap.pdf`, `yao-kivelson-gap.tex` | the paper and its source |
| `programs/` | the programs behind the numerical constants, their output, the Lean file, and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

1. The Yao-Kivelson model is an exactly solvable spin-1/2 model on the star lattice, with coupling J inside the triangles and J' between them; for 0 < J'/J < sqrt(3), on all sufficiently large tori of bounded aspect ratio, every state with n flux defects has at least the energy of the ground state plus a constant times n, and the constant does not depend on the size.
2. On these tori the model has six or two nearly degenerate ground states (depending on whether the number of unit cells is even or odd), half of them for each sign of a spontaneously chosen chirality, and above them a gap that does not shrink when the torus grows; the fermions have Chern number +1 or -1, and an isolated vortex binds an odd number of zero modes.
3. At J' = J, tori of side at least 850 are large enough if they are not exponentially long, and each defect costs at least 0.004 J; the gap also survives every sufficiently weak finite-range perturbation that respects time reversal, by published theorems on spectral flow.
4. The same method gives a uniform gap for Kitaev's honeycomb model with a three-spin term of strength 0 < |kappa| <= 0.001 (couplings of size 1), but there a preprint by Yuanda Xu (hexagonmath.org/2612.04361, 19 December 2026) has a stronger result for equal couplings, for all |kappa| up to 2/5, and we claim no priority for it.

## Limits

- The model has bond-dependent couplings and conserved fluxes. Nothing is proved about the Heisenberg model on the kagome, triangular or any other lattice.
- The torus size is explicit only at J' = J. The value 850 is what the proof gives, not the true threshold. Some small tori do have states with defects below the defect-free ones, for example 2x2 and 3x3 (Appendix E).
- The constants are not sharp. The admissible strength of a perturbation is not computed; the proof as written would give less than 10^-10.
- On the star lattice a perturbation must respect time reversal, so a magnetic field is not covered, except on top of a field that selects one chirality (Theorem 10.9).
- The exchange of vortices (braiding) is not treated.
- That this phase exists was known from the work of Yao and Kivelson (2007), by perturbation theory and numerics, and that reflection positivity selects the flux sector was known too. Section 1.4 of the paper says what is taken from whom.
- The proof has not been reviewed by a human specialist. The programs check the numerical constants only, and the Lean file proves one lemma (Lemma 3.1). The rest of the proof is in the text and has to be read.

## How to verify

Python 3.12 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS                # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    ./run_all.sh python3                       # one program after the other; about 69 minutes on our busy laptop, at most 595 MB of memory

The last line must be ALL PROGRAMS FINISHED. The script overwrites `programs/output/`; compare with the files that were there before. `programs/README.md` says which program and which output belong to which constant and table. The two or three programs for one constant were written separately and give slightly different bounds; the paper uses the weakest one.

The strict positivity of the cost of a defect (Theorem 5.1), and with it statements 1 and 2 without explicit constants, needs none of these programs.

## Author, licence, use of AI

Arhan Canli, version 2, 23 December 2026 (version 1: 22 December 2026). Paper, programs and data: CC BY 4.0, see `LICENSE`.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. No human specialist has reviewed the proof yet. Corrections are welcome: please open an issue.
