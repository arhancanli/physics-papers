# Programs

| part | file | what it does | control (must fail) |
|---|---|---|---|
| 1 | `part1_constants.py` | kappa_min and M for \|x\|^(-alpha) by a heat-kernel integral and by Ewald sums, double precision; for 1/r in d = 3 the supremum M is the limit 4 pi for k -> 0; L for alpha = 3/2 | `--control`: w(0) = 1.5 is too small for positive type |
| 2 | `part2_ed_operators.py` | exact diagonalisation of the spin model, program A (sparse matrices on the whole space, ARPACK) | |
| 3 | `part3_ed_configurations.py` | the same, program B (configurations in charge sectors, own Lanczos iteration); no common code with part 2 | |
| 4 | `part4_compare.py` | compares both programs and checks the bounds; `--size=3x3 --J=0.05` for one case | `--control`: attraction instead of repulsion |
| 5 | `part5_onsite.py` | bare 1/r in two dimensions: checkerboard energies, complete enumeration of small boxes | `--control`: attraction |
| 6 | `part6_field.py` | average over the Gaussian field; reality and positivity of the trace at fixed field | `--control`: hopping of the Bose-Hubbard model |
| 7 | `part7_polarised.py` | the example without symmetry: growth of the potential at a face, signs in the exact ground state | `--control`: pairs of both orientations |
| 8 | `part8_certified.py` | the constants kappa_min, M and L of Section 2 in ball arithmetic (rigorous enclosures; needs python-flint); no common code with part 1 | `--control`: targets below the true values of M |
| 9 | `part9_inhomogeneous.py` | exact sums over polymers for local terms that differ from place to place: Lemma 4.1 and the counting of edges from the insertions | `--control`: averages over the sites instead of sums at a fixed place |

`verify_all.sh PYTHON` runs every part and every control as a separate short process and compares the printed numbers with the reference logs in `logs/` (the last digits of rounding errors may differ; they are not compared). `verify_all.sh PYTHON large` also runs the clusters 4x2 and 3x3. A part that is ended from outside (exit code 137) is repeated.
One thread, below 0.5 GB.
