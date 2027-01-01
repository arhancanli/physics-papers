# Nearest-neighbour coherence, a random walk, and the condensate of lattice bosons

A short paper with proofs, three programs and the simulation data. Preprint, 1 January 2027.

**In one sentence.** Let x be the coherence between neighbouring sites divided by the density and p = 0.3405 the probability that a random walker on the cubic lattice returns to its start; if one assumes that at every even distance other than zero the coherence is not larger than its mean over the neighbouring sites, the condensate fraction is at least (x - sqrt p)/(1 - sqrt p).

**What is proved.**
1. For every translation invariant state of lattice bosons in three or more dimensions, and with explicit weights on every torus with even side: a lower bound of the condensate fraction from x and from the even distances at which the coherence exceeds its mean over the neighbours.
2. The other direction: a state with x > sqrt p = 0.5836 and without condensate has such an excess at some even distance other than zero.
3. With all sites instead of half of them the number is p; that is the classical argument of the spherical model. With one sublattice no number below 0.5578 is possible; the gap between 0.5578 and 0.5836 is open.
4. No measurement in windows of bounded size can confirm the assumption on the infinite lattice.
5. Hard-core bosons with neighbour repulsion V = 2t below half filling: the ground state has no condensate at or next to the momentum (pi,pi,pi), with an explicit bound.

**What is not proved.** No new case of condensation. The assumption on the coherence is not derived from any Hamiltonian. A simulation that measures the coherence at all distances can test it on a finite lattice; it is false, for example, for two particles in a large box. A trapped gas is not translation invariant and is outside the theorems. Simulation results are in floating point.

The proofs in this paper were made by AI systems; no human specialist has checked them.

## Files
- `random-walker-condensate.pdf`, `.tex`: the paper
- `programs/bound.py`: weights of the torus, random tests with controls that must fail, the states without condensate, evaluation of the data
- `programs/exact.py`: exact small systems for item 5 and for two particles; with the name of a data file of a ring: comparison of the Monte Carlo program with the exact result
- `programs/sse.c`: quantum Monte Carlo (stochastic series expansion) for hard-core bosons
- `data/`: coherence on 8 x 8 x 8 sites, 24 batch means per site, for V = 0 (`V0.txt`, and two more runs with other random numbers, `V0b.txt`, `V0c.txt`), V = 2t and V = 4t; `sse.log`: output of the runs
- `verify.sh`: checks `SHA256SUMS`, runs both Python programs and tests the Monte Carlo program on a ring of 8 sites (Python 3 with numpy and scipy, a C compiler, about one minute, below 280 MB)
- `LICENSE`: CC BY 4.0
