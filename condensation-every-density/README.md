# Bose-Einstein condensation of hard-core lattice bosons in three dimensions at every density, and order of XY magnets in a uniform field

Arhan Canli

| file | content |
|---|---|
| `xy-order-in-field.pdf`, `xy-order-in-field.tex` | the paper and its source |
| `programs/` | the programs, with a README of their own |
| `logs/` | reference logs of all runs used in the paper |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The programs are at https://github.com/arhancanli/physics-papers.

## What the paper proves

The model is the nearest-neighbour quantum XY model with spin S in a uniform field h along z, on a periodic box of side L in d dimensions. m is the magnetisation, f = 1 - |m|/S, and n_0 measures the order of the spin components in the plane. For S = 1/2 this is a gas of hard-core lattice bosons with density rho = 1/2 + m, and n_0 is the density of the condensate (the condensed fraction is n_0/rho). For all sufficiently large boxes:

1. d = 3, S = 1/2, T = 0, every density 0 < rho < 1: n_0 >= 0.09 rho (1 - rho). For 0 < T <= 0.0721 f^(5/3): n_0 >= 0.02 rho (1 - rho); for T <= 0.0901 f^(5/3): n_0 >= 0.008 rho (1 - rho).
2. d = 2, S >= 1, T = 0, every field below saturation: n_0 >= 0.12 (S^2 - m^2).
3. T = 0, every field below saturation, S >= 1 in d = 3 and S >= 3/2 in d = 2: n_0 >= (S^2 - m^2)/2.
4. d = 3, S >= 1, 0 < T <= 0.2 S^2 f^(5/3)/ln(2S+1): n_0 >= 0.35 (S^2 - m^2).
5. d = 3, S = 1/2, density at most 1/4 or at least 3/4: n_0 >= 0.35 rho (1 - rho) at T = 0, and n_0 >= 0.30 rho (1 - rho) for 0 < T <= 0.0072 f^(5/3).

## Limits

- No coupling of the z components of different spins, so nothing about the Heisenberg antiferromagnet in a field.
- S = 1/2 in two dimensions is not covered. This case is a theorem of K. Misaki.
- The states are grand canonical: the field (chemical potential) is fixed and rho is the mean density. Canonical states at positive temperature are not treated.
- At half filling the classical results by reflection positivity are stronger; at small density and T > 0 the temperature range of D. Goel is larger.
- The size of the box from which the bounds hold is not computed. The constants are not optimal.
- The two-copy fold and the opposite phases are due to K. Misaki and I. D'Ambrosio. The paper says which steps are theirs, and names earlier results at small density (D. Goel; A. Mishra and A. Senthilkumar) and at zero field.
- An AI system that had not taken part in the work checked the proofs; the paper says what it did. No human specialist has reviewed this work.

## How to verify

Python 3.10 or newer and a C++17 compiler. In this folder:

    shasum -a 256 -c SHA256SUMS                       # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3 paper           # reference logs against the paper
    sh programs/verify_all.sh python3                 # everything; about five minutes

The programs prove the finite part, Propositions "Certificate 1" and "Certificate 2" and one eigenvalue bound. The rest of the proof is in the text and has to be read.

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
