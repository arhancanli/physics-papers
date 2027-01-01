# A lower bound on the charge gap of hard-core bosons from one imaginary-time slice of the Green function, and a finite-box criterion

Preprint, 1 January 2027. Hard-core bosons on any finite graph with hopping t >= 0, interactions |V| <= 2t on every pair of
sites and arbitrary site energies (equivalently spin-1/2 XXZ magnets, easy-plane or isotropic, unfrustrated in the plane).

**What is proved.** From the Green functions for removal and addition of a particle at ONE imaginary time T: a lower bound
on the charge gap, (2/T) log 1/(4 B- B+), without a fit, next to the elementary upper bound from the same data. And a finite
criterion: if an explicit sum over the surface of one space-time box is below 1, the Green function decays exponentially and
the gap is bounded below, with constants that do not depend on the volume.

**What is not proved.** No order and no insulator in a thermodynamic limit. The Green function is that of the large system,
not of an isolated box: diagonalising a small cluster alone is no certificate for larger systems. If the bound is not
positive, nothing follows. With one site per unit cell these models have no charge gap in large volumes at densities between
0 and 1 (preprint in the folder `no-plateau-easy-plane` of the same repository): the criterion is for several sites per cell. All numbers are floating-point results for small systems.

Example (isotropic Heisenberg ladder, 16 sites, t = J/2, T = 11/t, exact data): 1.44 t <= 2.23 t <= 2.45 t. With simulated
counting noise (10^6 events) the lower bound is 1.0 t; an absolute error of 10^-3 in the Green function leaves no bound.

The proofs in this paper were made by AI systems; no human specialist has checked them.

## Files
- `charge-gap-box-slice.pdf`, `.tex`: the paper
- `programs/check_inequalities.py`: all inequalities on random systems (matrix exponentials), control with interactions up to 6t
- `programs/second_check.py`: separately written test of the surface inequality and the product inequality
- `programs/slice_bound.py`: one-slice bounds, exact and noisy data (Tables 1 and 2)
- `programs/staggered_field_example.py`: box criterion for rings with a staggered field (Table 3)
- `logs/`: outputs behind the tables and the tests
- `verify.sh`: checksums and short runs (a few minutes; Python 3 with numpy and scipy; PYTHON=... selects the interpreter)
- `SHA256SUMS`, `LICENSE`
