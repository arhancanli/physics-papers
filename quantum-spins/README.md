# Power-law correlations in a two-dimensional quantum XY model with large spin (version 4)

The paper proves, for the quantum XY model with spin S on the square lattice (also with an easy-plane term D), that for every sufficiently large S there is a temperature at which the two-point function is at least a positive constant divided by the distance, at all distances, while at high temperature it decays exponentially.

Since version 2 the constants are explicit. On the classical scale, on which the energy of a bond is of order J, the lower bound holds at these temperatures, for every spin S from the given value on:

| D/J | temperature | S at least | two-point function at distance r (sum of the two coordinate distances) at least |
|---|---|---|---|
| 0 | J/260 | 10^932 | 1/(2000 r) |
| 0.1 | J/37 | 10^154 | 1/(300 r) |
| 1 | J/16 | 10^84 | 1/(45 r) |
| 100 | J/6 | 10^66 | 1/(27 r) |

The spin must be astronomically large. Nothing is proved about spin 1/2 or any spin of physical size, about a single transition temperature or a critical exponent, or about the limit of zero temperature at fixed S.

Parallel work: K. Misaki, doi:10.5281/zenodo.25569340 (23 December 2026, one day after version 1 of this paper), states a power-law phase for the model with D = 0 for every spin S >= 196 at low temperature, down to zero, with a formal proof in Lean. We know only its public description. The ranges of temperature are different; the paper compares them. Version 4 adds this comparison and changes no theorem.

That classical plane rotators keep a power-law phase on a diluted lattice is a theorem of P. Dario and C. Garban (Comm. Math. Phys. 406 (2025), arXiv:2311.16546). The paper proves a version with explicit numbers, which it needs for the quantum model.

The proof uses a computer for two finite checks, made by the two programs in `programs/`. The proof has not been reviewed by a human specialist.

Files: `quantum-xy-large-spin.tex` and `quantum-xy-large-spin.pdf` (the paper), `programs/` (the two programs, their output and checksums).
