# Quasi-long-range order in two-dimensional quantum rotors and oscillators at positive temperature and finite charge density

Arhan Canli, version 3, 23 December 2026 (version 1: 22 December 2026). Paper and programs: CC BY 4.0, see `LICENSE`.
The proofs, programs and internal checks were produced by AI systems under the author's direction. No human specialist has reviewed them.

| file | content |
|---|---|
| `quantum-rotor-qlro.pdf`, `quantum-rotor-qlro.tex` | the paper (version 3; the last sections before the references list the changes, which concern credits only) and its source |
| `programs/` | the programs for the constants, their output, and a README of its own |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

1. Quantum rotors on the square lattice with charging energy U and coupling J: for U <= J/400 and every temperature 0 < T <= J/48 the correlation of two rotors at distance r
   is at least 1/(12 r) in infinite volume. For T >= 4J correlations decay exponentially. So the order at low temperature is of the Berezinskii-Kosterlitz-Thouless type.
2. Arbitrary offset charges never lower these correlations. Power-law upper bounds hold uniformly in the offset charges.
3. A similar lower bound for a quantum O(2) anharmonic crystal with large mass and a ring-shaped potential, at every real chemical potential.

## Limits

- The constants are far from physical values.
- Quantum spins are not treated here; see the folder `quantum-spins`.
- The proof uses published theorems, among them one of Lammers on height functions and an inequality of Regev and Stephens-Davidowitz.

## How to verify

See `programs/README.md`. `shasum -a 256 -c SHA256SUMS` checks the files.
