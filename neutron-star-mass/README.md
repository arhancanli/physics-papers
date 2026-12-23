# A comparison theorem for static relativistic stars and the largest mass allowed by causality

Arhan Canli

| file | content |
|---|---|
| `static-star-comparison.pdf`, `static-star-comparison.tex` | the paper and its source |
| `programs/` | the programs, with a README of their own |
| `logs/` | reference logs of all runs used in the paper |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The programs are at https://github.com/arhancanli/physics-papers.

## What the paper proves

1. Let A be a static ball of perfect fluid in general relativity, and let B be an equation of state that is not denser than the matter of A at equal pressure and not too thin near the surface. Then B has a static star of the same mass; each of its mass shells is at least as large as in A, with at most the same pressure. Stability is not used, and stars on unstable branches are included.
2. If the equation of state is known up to the energy density rho_0 and satisfies 0 <= dp/d(eps) <= 1 above, the largest mass over all static stars belongs to the core with dp/d(eps) = 1.
3. An upper bound for the radius and a lower bound for the central density at given mass.

With a published fit of the matter below rho_0 (SLy), two programs with rigorous error bounds give the largest masses 4.1017, 3.3806 and 2.9667 solar masses for rho_0 = 1, 1.5 and 2 times 2.7e14 g/cm^3 (energy density). Without a crust the value for 2.7e14 g/cm^3 is 4.0713 solar masses; this number does not bound stars with a crust.

## Limits

- Static stars, general relativity, perfect fluid at zero temperature for the numbers. No rotation, no anisotropic or elastic stress, no magnetic field, no second fluid.
- `dp/d(eps) <= 1` is used as an assumption about the equation of state.
- The numbers hold for one published fit of the matter below rho_0. For six other fits the largest mass at 5.4e14 g/cm^3 lies between 2.92 and 3.15 solar masses.
- The bound itself is classical (Rhoades and Ruffini 1974). We found no earlier complete comparison proof in a limited search; some older papers could not be opened. The paper names them, and also recent preprints with a related method.
- Nothing is shown about stability or uniqueness of the heaviest star, about M/R or about tidal deformability.
- An internal review by an AI system checked the theorems and the first version of the programs. A second internal review, again by an AI system, checked the corrected text and the revised programs, repeated the numbers with a program of its own and asked for changes of wording. The changes made after it have not been reviewed again. No human specialist has reviewed this work.

## How to verify

Python 3.10 or newer and a C++17 compiler. In this folder:

    shasum -a 256 -c SHA256SUMS                       # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3 reference       # reference logs against the paper
    sh programs/verify_all.sh python3                 # everything; about one hour

The programs check numbers. That the theorems hold is proved in the text, and this part has to be read.

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
