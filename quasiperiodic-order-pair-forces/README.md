# Quasiperiodic layering at positive temperature in a three-dimensional lattice gas with pair forces

Arhan Canli

| file | content |
|---|---|
| `quasiperiodic-order-pair-forces.pdf`, `quasiperiodic-order-pair-forces.tex` | the paper (version 2, 25 December 2026) and its source |
| `programs/` | tests, the constants of Table 2, the data of the figures, a simulation |
| `logs/` | output of these programs from our run |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The proofs were made by AI systems; no human specialist has checked them.

## What the paper proves

A quasicrystal is ordered as sharply as a crystal but has no period. The paper studies a simple model of such order at positive temperature.
Particles sit on the cubic lattice, at most one per site. Neighbours in a horizontal plane attract each other (strength 2J). Two particles on the same
vertical line at distance r repel each other with energy V(r), for example V(r) = A g^r / r^s with 0 < g < 1 and s > 1. There are no other forces.

At low temperature (an explicit condition; for V(r) = 2^(-r)/r^2 and J = 4 (V(1)+V(2)+...) it is beta J >= 15.4 in floating point), for every
translation-invariant equilibrium state:

1. Each plane is almost full or almost empty, and two blocks of equally many planes contain numbers of full planes that differ by at most one.
2. The density rho of full planes depends continuously on temperature and chemical potential, and every value between 0 and 1 occurs.
3. If rho is irrational, the order of the planes is a Sturmian sequence (for rho = 0.618... the Fibonacci sequence). It has no period, and the
   diffraction pattern has sharp peaks at the wave vectors (0, 0, 2 pi m rho), for m = 1 at low temperature and for more and more m as the
   temperature tends to zero.
4. With one fixed interaction there is no periodic ground state, and uncountably many temperatures below any given one have such order.
5. Three kinds of particles that do not act on each other, one for each axis, give the pattern of the Fibonacci cubes (cubic symmetry, no period
   in any direction). This is a direct consequence of 1 to 3.

## What is not shown

- Nothing about the alloys in which quasicrystals were found. The order is quasiperiodic in one direction, not icosahedral; the particles sit on a
  lattice; the force is chosen by hand and has an exponential tail of unlimited range.
- No quasiperiodic order in three directions with a force between the kinds of particles.
- No uniqueness of the equilibrium state; no statement on whether the density stays constant on intervals of the chemical potential.
- No power laws, no forces of finite range.

## Earlier work

Quasicrystalline order at positive temperature is known in other models. Douglas and Mghirbi (doi:10.5281/zenodo.25135643, December 2026) have a
nearest-neighbour rule with a large alphabet, without period in all directions, with a unique invariant state and stable against small changes of the
force; this answered, before the present paper, a question of van Enter, Miekisz and Zahradnik from 1998. We have not checked their proof. The model here is an elementary second example with two states per site and an explicit
force. For convex pair repulsions it answers a question of van Enter, Koivusalo and Miekisz (2020, Section 6). Adhikari, Gheissari and Peled
(arXiv:2609.01499) proved the same kind of order, and more, for integer height functions. The paper compares these works in Section 1.5.

## Changes

Version 2, 25 December 2026: reference completed; no change of results. Version 1 mentioned a model that was posted on a public forum on
19 December 2026 without names and without its statement. Version 2 names the authors, H.-M. Yu and Q. Qian
(https://github.com/OpenRSI-Foundation/physics-commons/issues/3664), and says what the post states: finite range, three dimensions, no period in
any direction, low positive temperature. We have not checked the proof. Version 1: 25 December 2026.

## How to run the programs (this does not verify the proofs)

    shasum -a 256 -c SHA256SUMS                    # or: sha256sum -c SHA256SUMS
    sh programs/run_all.sh python3 out             # about ten seconds
    sh programs/run_simulation.sh out              # repeats Table 3: about a minute, needs a C compiler

Python 3.9 or newer, no packages, less than 100 MB of memory. The last line of a good run of `run_all.sh` is `ALL PROGRAMS GAVE THE EXPECTED RESULT`.

| program | what it does |
|---|---|
| `check_inequality.py` | tests the inequalities (5.1) to (5.3) in exact rational arithmetic on all sequences of length up to 9 |
| `check_exchange.py` | tests Lemmas 6.3 and 6.4 on 1500 random finite systems, in floating point |
| `constants.py` | computes Table 2 in floating point |
| `figures.py` | computes the data of Figures 1 and 3 |
| `simulate.c`, `run_simulation.sh` | simulates the gas in a small periodic box, an illustration |

The programs look for mistakes on small examples. The proofs are on paper only. The paper was compiled with `tectonic quasiperiodic-order-pair-forces.tex`.
