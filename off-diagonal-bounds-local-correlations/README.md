# Off-diagonal correlations bound all local correlations in easy-plane quantum magnets: explicit inequalities on every finite graph

Preprint, 1 January 2027. Hard-core bosons on any finite graph with hopping t >= 0, interactions |V| <= 2t on every
pair of sites and arbitrary site energies (equivalently easy-plane spin-1/2 magnets with unfrustrated coupling in the plane).

**What is proved.** In the ground state with a fixed number of particles and in every grand canonical state the covariance of
two local operators of norm one on disjoint sets P and Q is at most an explicit constant (it depends on the sizes of the sets) times the largest `<b*_x b_y>`, x in P, y in Q.
So density waves, valence-bond solids, current patterns, condensates of pairs and the coexistence of two phases do not occur
without off-diagonal order. The gap at fixed particle number is at least half the charge gap, which excludes insulators (states with a charge gap) with topological degeneracy.
For the spin-1/2 Heisenberg antiferromagnet on bipartite graphs: no dimer order without spin order.

**What is not proved.** That any order exists. Not excluded: an insulator without a pattern and with one ground state; a gapless
state without order. Frustrated coupling in the plane (negative hopping) is outside the theorems.

The proofs in this paper were made by AI systems; no human specialist has checked them.

## Files
- `off-diagonal-bounds-local-correlations.pdf`, `.tex`: the paper
- `programs/local_patterns_test.py`: random systems, all inequalities of the paper (no eigenvalue solver)
- `programs/space_time_test.py`: separately written test of the same inequalities
- `programs/frustrated_tori_test.py`: the gap inequality on kagome, triangular and pyrochlore tori
- `programs/heisenberg_bipartite_test.py`: dimer and spin correlations of the Heisenberg antiferromagnet
- `programs/lines_and_thermal_test.py`: third program: real zeros on lines, negative association, permanents, thermal states
- `programs/verify.sh`: runs everything, with controls that must fail; `programs/reference-output.txt`: its output here

All tests are in floating point on small systems. They illustrate the theorems and do not replace the proofs.

## Relation to earlier work
K. Misaki (hexagonmath.org/abs/2612.06186, 22 December 2026, proof of Theorem 4.3) showed for the square lattice and |V| <= 2t,
by the same kind of polynomial and a compactness argument, that all local operators factorise where the pairs b*, b do, and for
|V| < 2t that all periodic ground states of the infinite lattice are rotations of one state or mixtures of them.
Added here: an explicit bound, linear in `<b*_x b_y>`, for all finite graphs, site energies, fixed particle number and imaginary
time, structure factors of finite systems, 2n points, and the consequence of the gap inequality.
The density alone, with the constant 1/2, and the gap inequality are in our earlier preprint `density-wave-forces-pair-order`.

## Searches (1 January 2027)
DataCite and Crossref, 28 queries (strongly Rayleigh measures and quantum spins; negative association and hard-core bosons; stable
polynomials and the quantum Heisenberg model; Lee-Yang theorem and charge gap; valence-bond solids without magnetic order, and others);
titles of 15255 preprints of hexagonmath.org, September to December 2026, with seven abstracts and parts of the text of two; the newest arXiv
listings of math-ph and cond-mat.str-el; GitHub, 8 queries (the last 4 also in issues and pull requests); three web searches. HAL was not searched.

Licence: CC BY 4.0.
