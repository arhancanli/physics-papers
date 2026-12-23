# Programs

`sh verify_all.sh python3` runs all parts and compares their output with `logs/`. A single part: `sh verify_all.sh python3 kappa_1`.
Every part is a separate short run of at most about two minutes and 600 MB. A part that is killed from outside (status 137) is repeated.
Versions used for the logs: Python 3.12, numpy 2.5, scipy 1.18, mpmath 1.4, python-flint 0.9, clang on macOS.

| statement in the paper | program 1 | program 2 |
|---|---|---|
| Lemma 6.1, kappa = 1527/140 (2^19 cases) | `kappa_1.c` | `kappa_2.py` |
| Theorem 2.2 and Table 1 | `numbers_nn_1.py` (interval arithmetic) | `numbers_nn_2.py` |
| Lemma 8.1, Tables 2 and 4 | `check_kernel_1.py` | `check_kernel_2.c` |
| Lemmas 9.1(ii), 9.2 (near hops), 9.4 | `lemmas_1.py` | `lemmas_2.c` |
| Tables 2 and 3 | `numbers_lr_1.py` | `numbers_lr_2.c` |

Tests of the written proof on random configurations: `slide_nn_1.py` and `slide_nn_2.py` (nearest neighbours; the second one works with fermion operators, spin and a
magnetic field), `slide_lr.py` and `merging.py` (two gates, d = 1). Exact diagonalisation of small boxes: `exact_1.py`, `exact_2.py`.

Controls that must be refused (exit status 1, output identical to the log, and the expected reason printed; a crash does not count):
no shift (`slide_nn_1.py ... control`), a wrong shift and a missing magnetic phase (`slide_nn_2.py ... wrongshift`, `fluxplain`),
a certificate with one entry changed by 0.001 (`kernels/control_d1_altered.txt`), lambda raised to 1.02 times the edge midpoint value (last argument `1.02`),
and `slide_lr.py ... control`. The last line of `logs/exact_1.log` is the control without repulsion.

## Certificates

`kernels/kernel_dX.txt` belongs to d = X. First line: d, m, R0, denominator, number of P entries, number of Q entries. Then one line `i j c` for each entry: the value
c/denominator at the lattice point i e1 + j e2, first for P, then for Q. Only one point of each symmetry class is listed. P(r) is the interaction of two up (or two down) triangles at
relative position r, Q(z) that of the up triangle {0, e1, e2} and the down triangle {z, z-e1, z-e2}. `make_kernel.py` shows how the certificates were found
(a linear programme); it is not part of the proof.

What is not interval arithmetic: the positivity check of Lemma 8.1 uses double precision on a fine grid with explicit Taylor bounds and a safety margin of 1e-10.
