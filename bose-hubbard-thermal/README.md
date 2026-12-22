# Condensation of the weakly repulsive Bose-Hubbard gas close to the free critical temperature, with explicit constants

| file | content |
|---|---|
| `bose-hubbard-thermal.pdf`, `bose-hubbard-thermal.tex` | the paper (version 1) and its source |
| `programs/` | the programs for the computer-assisted steps, certificates, a test, controls, reference logs and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

Bosons hop with amplitude 1 between neighbouring sites of a periodic cubic box of side L and repel each other with energy
U n(n-1)/2 on a site; there is no bound on the occupation numbers. The state is the grand canonical Gibbs state at temperature T
with mean density rho. Tc is the condensation temperature of the free lattice gas at density rho, f(T) its condensate fraction, and
u = U rho^(1/3). All bounds hold for all large L and do not depend on L.

1. For rho <= 1. (a) If T < Tc and u <= f(T)^4/610, the fraction of the particles with momentum zero is larger than
   max(f/2, f - 12.4 u^(1/2)/f). In particular there is a condensate for all T <= (1-eta) Tc if u <= eta^4/610.
   (b) If T >= (1+eta) Tc with 0 < eta <= 1 and u <= eta^2/300, the one-particle density matrix decays exponentially, so there is no
   condensate. (c) For T <= Tc the fraction is at most f + 4.4 u^(1/3).
   The parameter u is small for weak repulsion at a fixed density and for low density at a fixed repulsion.
2. For 18 pairs (rho, U) explicit temperatures T_0 and T_1: a condensate for all T <= T_0, exponential decay for all T >= T_1.
   For rho = 1 (Tc = 5.591): U = 0.1: 3.089 and 6.56; U = 1: 2.252 and 9.54; U = 8: 0.587 and 22.8.

## Relation to earlier work

For the dilute gas in the continuum, with hard cores and in the canonical ensemble, condensation up to the free critical temperature
was announced by L. Price (preprint, hexagonmath.org, 2612.00856, December 2026). The present paper concerns the lattice gas and uses a
different method. The folding of two copies is due to K. Misaki and, for soft-core bosons and Gibbs states, to I. D'Ambrosio; the method
for the upper bound of the transition temperature is due to R. Seiringer and D. Ueltschi. A preprint (hexagonmath.org, 2612.02847)
proposes a bound with the better exponent 2/3 for the gas in the continuum; ours has 1/2. The paper says in detail what is taken from
whom.

## Limits

- Lattice, not continuum. Hard cores (U infinite) are not covered. The canonical state is not treated.
- Nothing is proved between T_0 and T_1. It is not proved that there is a single transition, and nothing is said about its order.
- No statement about the size or the sign of the shift of the critical temperature.
- Nothing is proved about superfluidity.
- Part 1(a) is a limit theorem: it is empty unless u < 1/610.
- The box sizes from which the bounds hold exist but are not computed.
- No human specialist has reviewed the proof. The programs check finite inequalities only; that these imply the theorems is proved in
  the text, and this part has to be read.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 4           # a few minutes; last line: ALL VERIFIED
