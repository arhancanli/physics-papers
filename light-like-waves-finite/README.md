# Gapless light-like excitations in a three-dimensional quantum lattice model with finite local dimension

| file | content |
|---|---|
| `clock-gapless.pdf`, `clock-gapless.tex` | the paper (22 pages) and its source |
| `programs/` | the two programs for the certified numbers, tests, reference logs and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

The model is a specially constructed Hamiltonian: Z_N lattice gauge theory with matter on the cubic lattice, in unitary gauge, with N = 65536 states on every link and terms of finite range. Its electric and magnetic energies (strengths lambda and K, M the smaller of the two) are periodic Gaussian wells. V is the cost of a charge and J the charge hopping.

1. Let the larger of lambda and K be at most three times the smaller, V >= 0.00121 M, 0 <= J <= 6.4e-7 M and VJ <= v0^2/200, where v0 is the spin-wave speed of the quadratic approximation. On every torus and at every momentum k with 0 < |k| <= 0.0009 there are at least two orthonormal eigenstates with energies between c|k| and C|k| above the ground state, with c = 0.0017 v0 and C = 294 v0, which do not depend on the volume.
2. So in this region the model with periodic boundary conditions is in no gapped phase, whatever the number of nearly degenerate ground states; Z_N topological order is included in this statement.
3. Without hopping (J = 0) the same holds for every V >= 0, with states that satisfy the Gauss law: this is pure Z_N gauge theory with these wells.
4. In the infinite volume there is spectrum between c|k| and C|k| at every such k, and in a decomposition into translation-invariant ground states those without a spectral gap have a weight of at least 4 per cent.

## Limits

- The Hamiltonian was made for the proof. The wells are tailored, N is large, and hopping is allowed only at a tiny size. Nothing is proved for cosine interactions, for small N, or for spins with their usual raising operators.
- There is a momentum in the allowed range only on tori with at least 6982 sites in each direction. The statement is about very large systems and is no evidence about any simulation.
- C/c is about 170000. No velocity, no dispersion law and no one-particle state is proved, and states below c|k| are not excluded.
- That such models have a massless phase is not new. It was proposed in 1979 (Elitzur, Pearson, Shigemitsu; Horn, Weinstein, Yankielowicz) and proved for the Euclidean lattice theory by Fröhlich and Spencer (1982). We know these papers, and the review of Borgs and Nill, only from abstracts, reviews and citing papers, and claim no priority over them.
- The proof has not been reviewed by a human specialist. The programs check finite inequalities only; that these imply the theorems is proved in the text, and this part has to be read.

## How to verify

Python 3.12 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3             # a few seconds; last line: ALL VERIFIED

`programs/README.md` says which program belongs to which step of the paper. The paper compiles with `tectonic clock-gapless.tex` or any recent LaTeX.

A companion paper, "Gapless transverse excitations in a three-dimensional quantum rotor model with dynamical charges", treats rotors, which have infinitely many states per link. It is available at https://github.com/arhancanli/physics-papers, folder `light-like-waves`.

## Author, licence, use of AI

Arhan Canli, 22 December 2026. Paper and programs: CC BY 4.0, see `LICENSE`. This folder is available at https://github.com/arhancanli/physics-papers.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
