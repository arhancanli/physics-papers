# When the sign of Coulomb drag cannot reverse

Paper: `the-sign-of-coulomb-drag.pdf` (source `the-sign-of-coulomb-drag.tex`), 1 January 2027.

**The question.** Two nearby layers, one with electrons and one with holes, normally drag each other with a fixed sign. Reversed signs have been reported at low density. When is a reversal excluded?

**What is proved.**
- Second order in the interaction between the layers, no magnetic field, every temperature: if each layer is isotropic, has the same bands and transport times for electrons and holes, and tau(k) v(k) does not fall with k, the drag has the normal sign for all n1 > 0 > n2. Different gaps, masses or densities of the two layers do not matter.
- Second order, no magnetic field, two equal layers, any bands, static screening: the table of numbers -R(n_i, n_j) is a positive matrix, so the line n1 = n2 never reverses.
- All orders, but only at the imaginary frequencies 2 pi i m kT/hbar: for lattice mirror images at densities n and -n, in the same magnetic field or none, that repel each other, the drag conductivity is not positive. For the dc drag this gives the sign only at T = 0, under hypotheses written in the paper.

**For the laboratory.** Compare R(n,-n), R(-n,n), R(n,n) and R(-n,-n); page 1 of the paper says what each pattern excludes. Table 1 gives the mass ratio, the ratio of transport times and the density puddles that reverse the sign (computed, one set of parameters).

**Not decided.** Strong coupling between the layers, that is the dc sign at T > 0 beyond second order; collisions inside a layer that make electron and hole transport times unequal; drag by heat flow and contacts (not computed); which mechanism acts in published samples.

The proofs in this paper were made by AI systems; no human specialist has checked them.

**Check it.** `sh verify.sh` (Python 3 with numpy, some minutes, below 250 MB). Seven programs; each ends with an error if a check fails or if a control that must fail does not fail. The logs of our run are in `programs/logs`.

- `mirror_exact.py`: mirror theorem by exact diagonalization, and the screening factor of the matrix theorem
- `mirror_field.py`: mirror theorem in a magnetic field (no Hall part), and the third-order sign at neutrality
- `lemma_sign.py`: sign of the nonlinear susceptibility, cell by cell
- `thresholds.py`: Table 1 (with `energy_shell.py`)
- `table_check.py`: Table 1 by a second method (with `hist_drag.py`), four-band Bernal bands
- `warping.py`: bands that are not isotropic (trigonal warping), by a third method
- `lab_test.py`: the matrix test with unequal layers and noise; density puddles

Text CC BY 4.0, see LICENSE.
