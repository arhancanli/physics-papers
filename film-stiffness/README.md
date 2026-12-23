# Superfluid stiffness of two-dimensional quantum rotors at positive temperature

| file | content |
|---|---|
| `film-stiffness.pdf`, `film-stiffness.tex` | the paper (version 1) and its source |
| `programs/` | one program for the constants, four test programs, their logs, `verify_all.sh` |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

Quantum rotors on the square lattice, charging energy (U/2) n^2 on each site, coupling J between neighbours, temperature T > 0, no
offset charges. The stiffness measures the free energy cost of a twist of the phase.

1. For all U, J, T exactly one of two cases holds. (S) On every L x L torus the winding number is odd with probability at least 1/7; then
   the stiffness of the torus is at least T/7 for every L. (N) Correlations and the response to a twist decay exponentially. One size with
   a probability below 1/7 is enough for (N). For T > 2J and for U >= 8J case (N) holds.
2. For U <= J/400 and T <= J/48 case (S) holds, and the stiffness is at least J/672 for every L.
3. The stiffness Y defined with fixed phases on two walls is zero in case (N) and at least 3T/(4 pi) in case (S). It cannot tend to zero
   continuously. Correlations are at most the power T/(2 pi Y) of the inverse distance, up to an arbitrarily small loss in the exponent.
4. The cost of a twist does not decrease in J and does not increase in U (for equal couplings on tori already in the folder `rotor-twist`).

## Limits

- The constants are far from physical values. The uniform bound for every twist has the constant exp(-730).
- The value 2T/pi predicted by Nelson and Kosterlitz is larger than 3T/(4 pi) and is not proved.
- A single critical temperature at fixed U is not proved. Convergence of the stiffness of large tori is not proved.
- Spins, bosons, offset charges and real helium films are not treated.
- Item 2 uses a theorem of Lammers and a computer-assisted certificate of an earlier paper (folder `quantum-rotors`).
- For U = 0, the classical XY model, the discontinuity of the stiffness is a theorem of L. Chayes (1998), not of this paper; we
  have read only its abstract. A recent preprint of Goel states stronger results for U = 0. A preprint of Misaki states an alternative like
  item 1 for quantum XY spins. We have read only the public descriptions of these preprints.
- No human specialist has reviewed the proofs. The programs check numbers and test lemmas on small systems; the proofs have to be read.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3             # last line: ALL VERIFIED

About five minutes with one processor, below 300 MB. See `programs/README.md`.
