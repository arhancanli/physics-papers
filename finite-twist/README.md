# The energy of a finite twist for hard-core bosons at half filling

Arhan Canli

| file | content |
|---|---|
| `finite-twist.pdf`, `finite-twist.tex` | the paper and its source |
| `programs/` | the programs, with a README of their own, and reference logs in `programs/logs/` |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers

## What the paper proves

Hard-core bosons with nearest-neighbour hopping 1 on the periodic square or cubic lattice of even side L, half filling; this is the spin-1/2 quantum XY model. E(phi) is the ground state energy with boundary twist phi, |phi| <= pi.

1. Zero temperature, d = 2 and 3: every limit point of [E(phi) - E(0)] / (phi^2 L^(d-2)) lies in [0.036, 0.307] for d = 2 and in [0.136, 0.289] for d = 3. The same for exactly L^d/2 particles.
2. The same type of bound for external gauge fields, with the lowest eigenvalue of the covariant lattice Laplacian: weak fields for d = 2 and 3, all fields for d = 3.
3. d = 3, low positive temperature: a lower bound of this form for the free energy, up to a loss of order T that does not grow with L, and a positive superfluid density in the sense of winding numbers. No explicit constants.
4. Section 10, added later (derived twice, two programs): every spin S >= 1 (lower and upper constant agree to leading order for large S), and 0.0565 instead of 0.036 for d = 2.

## Limits

- Half filling only.
- The numbers are for zero temperature and large L. The size from which they hold is not computed.
- The existence of a limit (a superfluid density in the strict sense) is not proved.
- Lowest energies and free energies only: nothing about flow, persistent currents or a critical velocity.
- For infinitesimal twists a positive stiffness of this model follows from earlier work; see Section 2.6 of the paper.
- No specialist from outside has reviewed this work.

## How to verify

Python 3.9 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS                       # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3 paper           # reference logs against the paper
    sh programs/verify_all.sh python3                 # everything; about five minutes

The programs prove only the three numbers of Proposition 2.1 and the numbers of Section 10. The rest of the proof is in the text and has to be read.

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
