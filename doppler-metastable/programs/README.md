# Programs

Floating point tests of lemmas, and simulations. They do not prove anything. The three sets were written separately; no set uses code of another one.

| program | what it does | log |
|---|---|---|
| `set1/drift_smooth.py` | drift of the function G (Lemma 3.2) with constants chosen as in the proof, thousands of digits; about five minutes | `logs/drift_smooth.log` |
| `set1/operator_identities.py` | elimination identity and matrix elements for two levels, lower bound of Q (Section 4) | `logs/operator_identities.log` |
| `set1/vector_atom.py` | matrix elements for the transition J = 0 to 1, weight identity (Section 5) | `logs/vector_atom.log` |
| `set1/jump.c` | weak-light process, photon by photon (Figure 1) | `logs/figure1_*.log` |
| `set1/grid1d.py`, `set1/box2d.py` | stationary law in one dimension; invariant law in a momentum box in one and two dimensions, without sampling | `logs/grid1d.log`, `logs/box2d.log` |
| `set1/full1d.py`, `set1/full2d.c` | the full master equation in one dimension; quantum trajectories in two dimensions (Table 1) | `logs/full1d.log`, `logs/full2d.log` |
| `set1/losses.py` | diffusion in space, flight, fall (Section 9) | `logs/losses.log` |
| `set2/inequalities.py`, `set2/temperature.c` | lemmas of Sections 3, 4, 6; temperature on the plateau | `logs/inequalities.log`, `logs/temperature.log` |
| `set3/exponent.py`, `set3/barrier.py`, `set3/quasipotential.py` | exponent c(theta), the integral over all u, and the escape path; the lifetimes of the paper use a finite threshold (`set3/figure2_curves.py`) | `logs/exponent.log` |
| `set3/jump_process.c` | mean number of photons until escape, direct and by splitting (Figure 2); second run without the point eps = 0.07 | `logs/lifetime.log`, `logs/lifetime_second_run.log` |
| `set3/figure2_curves.py` | the two curves of Figure 2, exponents with a finite threshold (no other package needed) | `logs/figure2_curves.log` |
| `set3/jump_process.c` with the environment variable DIP=1 | dipole law against isotropic law, Section 9.2 | `logs/dipole_law.log` |
| `set3/atoms_table.py`, `set3/jump_gravity.c`, `set3/cadmium.py` | Tables 2 and 3 | `logs/atoms_table.log`, `logs/narrow_lines.log`, `logs/cadmium.log` |
| `set3/trajectories.c` | quantum trajectories, a second program for the full equation | `logs/trajectories.log` |

`verify.sh` compiles the C programs, runs the quick tests and finishes with a control that must fail (`logs/verify.log`).
