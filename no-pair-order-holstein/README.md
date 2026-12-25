# No pair order above the phonon frequency in the strongly coupled Holstein model

Version 3, 25 December 2026: references added; no change of results (versions 1 and 2: 25 December 2026).
Paper: `no-pair-order-holstein.pdf` (source `no-pair-order-holstein.tex`, figure `figure1.pdf`). Author: Arhan Canli. Link: https://github.com/arhancanli/physics-papers/tree/main/no-pair-order-holstein.

The model: electrons coupled to one local lattice vibration of frequency Omega per site, no Coulomb repulsion. U is the attraction energy, t the hopping, kappa = 2dt the hopping sum per site. "No pair order" means: the correlations of electron pairs in the equilibrium state without pair field decay exponentially, uniformly in the size of the lattice.

**What is shown.**

- Theorem 1 (version 1): for U >= 25 kappa no pair order at every T >= Omega; for U >= 80 kappa at every T >= Omega/3; every dimension, every chemical potential.
- Theorem 2 (version 1): for every coupling a weaker bound of order Omega^(2/3), up to a logarithm, in every dimension. On the square lattice this power was known (D. Rens, doi:10.5281/zenodo.24372238).
- Theorem A (new in version 2): for U >= 3 kappa no pair order at every T >= C Omega, with C = 330 on the square lattice and 212 on the cubic lattice (table from 2.8 and 2.5 kappa to 8 kappa).
- Theorem B (new in version 2): the same form of the law, with a constant that is not computed, for U >= 1.75 kappa = 7t (square lattice) and U >= 1.5 kappa = 9t (cubic lattice). It follows from a condition (G) on static lattice distortions.
- Theorems A and B are for periodic lattices with all sides of length at least 3. Theorems 1 and 2 hold on every finite graph.

A law linear in Omega had been stated as a conjecture by D. Rens (doi:10.5281/zenodo.24406996). It is proved here for the grand canonical state in the ranges above, not at weak coupling and not at fixed density.

**What Theorems A and B are worth: the form of the law, not a better number.** The constant does not depend on the hopping. At U = 3 kappa Theorem 2 gives the smaller bound unless t exceeds 14000 Omega (square) or 2200 Omega (cubic); at U = 7t on the square lattice unless t exceeds 3*10^32 Omega. The constants 330 and 212 are 2000 to 4000 times larger than the transition temperatures seen in simulations of the model.

**What is not shown.** The linear law is open at weak coupling. Condition (G) is false there for special chemical potentials (Proposition 6), so metals need another idea. Not treated: states selected by a pair field, twisted boundary conditions and the superfluid stiffness, fixed particle number, order of four electrons, Coulomb repulsion. Nothing follows for a real superconductor, and this is not a general bound for transition temperatures: other electron-phonon models can have an arbitrarily large ratio T_c/Omega (Hofmann et al., npj Quantum Materials 7, 83 (2022)).

The proofs, the programs and the text were made by AI systems; no human specialist has checked them.

## Changes in version 3

References added; no change of results. The table of earlier results (Section 1.6) now also names two works of D. Rens: doi:10.5281/zenodo.24374043 (19 November 2026; estimates and eight obstructions to particular methods; the linear law is called open) and arXiv:2612.03342 (2 December 2026; decay of correlations for temperatures above a very large multiple of the hopping, for every Omega). Neither states a bound linear in Omega.

## Changes in version 2

New: Theorems A and B with complete proofs (Sections 1.3, 10, 11), Proposition 6 on the limits of the method (Section 12), a clearer statement of what "no pair order" covers (Section 1.4), ten programs, ten references. Theorems 1 and 2, their proofs, numbers and programs, the figure and the title are the same as in version 1. The sentences of version 1 that called the linear law open for all U < 17 kappa are replaced.

## How to run the programs (this does not verify the proofs)

    ./verify.sh            # or: ./verify.sh /path/to/python

Needs Python 3.10 or newer, `python-flint`, `numpy`, and a C compiler for one check. About 5 minutes, one thread, below 150 MB. The script also runs two controls that must fail.

**Computer-assisted parts of the proofs.** These programs verify inequalities between finitely many real numbers; everything else in the proofs is on paper.

| File | What it does |
|---|---|
| `code/cert_ball.py`, `code/cert_sum.py` | Theorem 1(i), table: inequality in one variable; ball arithmetic, and decimal arithmetic rounded upwards |
| `code/const_ball.py`, `code/const_decimal.py` | Theorem A, constants: four inequalities for each column; ball arithmetic, and decimal interval arithmetic (parameters in `code/const_params.txt`) |
| `code/static_ball.py` | Theorem B, inequality (S) in three variables: **ball arithmetic, this program is the proof** |

**Checks and tests in ordinary floating point, not proofs.**

| File | What it does |
|---|---|
| `code/static_box.py`, `code/static_box.c` | the same inequality (S) in double precision with a margin of 1e-9, other variables and box strategies |
| `code/kill_test.py`, `code/two_sites.py` | tests of the lemmas behind Theorems 1 and 2 |
| `code/test_linear.py` | tests of the lemmas behind Theorem A |
| `code/test_static.py`, `code/test_chain.py` | tests of the lemmas behind Theorem B |
| `code/weak_coupling.py` | the floating-point numbers of Section 12 |
| `code/compare.py` | where Theorems A and B are better than Theorem 2 |
| `code/figure.py` | draws Figure 1 (needs `matplotlib`) |
| `logs/` | output of these programs |

In the outputs `u` is U/T and `m` or `mu` the chemical potential; `two_sites.py` writes `W` for Omega. Checksums: `shasum -a 256 -c SHA256SUMS`.

License: CC BY 4.0 (see `LICENSE`).
