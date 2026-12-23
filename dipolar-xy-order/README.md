# Condensation of hard-core bosons with dipolar hopping in two dimensions at positive temperature and every density

Arhan Canli

| file | content |
|---|---|
| `dipolar-xy-order.pdf`, `dipolar-xy-order.tex` | the paper and its source |
| `programs/` | the programs, with a README of their own |
| `logs/` | reference logs of all runs used in the paper |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The programs are at https://github.com/arhancanli/physics-papers.

## What the paper proves

Hard-core bosons with hopping amplitude t on a lattice; this is the ferromagnetic spin-1/2 XY magnet, and the chemical potential is a uniform field along z. rho is the mean density, f = 2 min(rho, 1 - rho), n_0 is the density of the condensate, T the temperature in units of the hopping over the nearest distance. For all sufficiently large periodic boxes (how large depends on a lower bound for f):

1. Hopping r^-3 in two dimensions, every density: n_0 >= rho (1 - rho)/4 for 0 <= T <= theta f^(1/2)/(1 + 0.1 ln(1/f)), with theta = 0.4 on the square and 0.5 on the triangular lattice.
2. Nearest neighbours in three dimensions, every density: n_0 >= 0.3 rho (1 - rho) for 0 <= T <= theta f^(2/3)/(1 + 0.1 ln(1/f)), with theta = 0.12 on the fcc and 0.03 on the bcc lattice.
3. Small density (or density near 1), constants not explicit: finite-range hopping on any Bravais lattice in three or more dimensions, if the jumps generate the lattice, r^-alpha with 2 < alpha < 4 in two dimensions, r^-alpha with 1 < alpha < 2 in one dimension.

## Limits

- Only the ferromagnetic sign (hopping amplitudes >= 0). Nothing is shown for the antiferromagnetic r^-3 coupling or for couplings of the z components.
- Nothing in two dimensions for alpha >= 4 or for nearest neighbours; at T > 0 there is no order there.
- At half filling on the square lattice the known method of reflection positivity gives a larger temperature (about 2.3, not certified), and nothing new is claimed for that case.
- The states are grand canonical. The size of the box from which the bounds hold is not computed. The temperatures are low: about a tenth of the numerical transition temperature at half filling on the square lattice.
- The theorem is about large periodic systems in equilibrium. It does not describe the experiments with about 100 atoms in numbers.
- The two-copy fold, the opposite phases and the lower half of the bound for the z correlations are due to K. Misaki; positive temperature in the fold also to I. D'Ambrosio.
- AI systems that had not taken part in the work checked the proof twice: an earlier version, and then the printed text with the present programs (section "What has been checked, and by whom"). No human specialist has reviewed this work.

## How to verify

Python 3.10 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS                       # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3 paper           # reference logs against the paper, one second
    sh programs/verify_all.sh python3                 # everything; about ten minutes

The programs prove the finite part, Proposition "Certificate". The rest of the proof is in the text and has to be read.

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
