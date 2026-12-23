# Skyrmion lattices below all one-dimensional states in the two-dimensional chiral magnet: a proof in a field window and energy bounds for all states

Arhan Canli

| file | content |
|---|---|
| `skyrmion-lattice.pdf`, `skyrmion-lattice.tex` | the paper and its source |
| `figure-lattices.pdf`, `figure-energies.pdf` | the two figures |
| `programs/` | the programs, with a README of their own |
| `logs/` | reference logs and results of all runs used in the paper |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The programs are at https://github.com/arhancanli/physics-papers.

## What the paper proves

The model: a unit vector field m(x1, x2) with energy density |grad m|^2/2 + m . curl m + h (1 - m3): exchange, Dzyaloshinskii-Moriya and Zeeman energy at zero temperature. Energies are per area; the saturated state m = e3 has energy 0.

1. For every field h >= 0, every state without topological charge, and so every one-dimensional state, has at least the energy of the planar spiral (at least 0 for h >= pi^2/16 = 0.617).
2. An explicit skyrmion lattice has lower energy than all of them for 0.503 <= h <= 0.674 (by hand).
3. With computer assistance: explicit hexagonal skyrmion lattices have lower energy than all of them for 0.2325 <= h <= 0.800. The energy of all states, periodic or not, is bounded from below. The energy of our lattices exceeds the minimum over all states by at most 0.0122 on [0.2325, 0.36], 0.0052 on [0.36, 0.74] and 0.0006 on [0.74, 0.80]; relative to the largest possible energy gain over the saturated state this is at most 4.2 %, 2.6 % and, up to h = 0.78, 4.7 %.
4. The saturated state has minimal energy for h >= 0.802 and does not for h <= 0.800.
5. At five fields, two-sided bounds for the density of skyrmions in every state whose energy is at most that of our lattice.

## Limits

- It is not proved that the best state is a hexagonal lattice, or that it is periodic. For 0 < h < 0.23 it is not proved that the spiral is the best state.
- Zero temperature only. The skyrmion phase of MnSi near its ordering temperature is not explained.
- In a bulk crystal without anisotropy the conical state lies below all states considered here (0 < h < 1); in thin films of such a crystal states that vary across the film can lie lower still. The model describes fields that do not vary across a film.
- Magnetic anisotropy and dipolar energy are left out.
- The lattice phase has been known numerically since the work of A. N. Bogdanov and co-authors. The two null Lagrangians behind the lower bounds were used before for a single skyrmion by X. Duan and by X. Li.
- Two AI systems that had not taken part in the work checked it, one an earlier version of the proof, the other the present text; both ran the programs. The paper says what they did and what was corrected afterwards. No human specialist has reviewed this work.

## How to verify

Python 3.10 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS                       # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3 paper           # reference logs against the paper
    sh programs/verify_all.sh python3                 # everything; about ten minutes

The programs prove Propositions 6.1 and 6.2, bounds for the energy of the spiral, and the comparison of the numbers. The rest of the proof is in the text and has to be read.

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
