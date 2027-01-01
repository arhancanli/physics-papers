# How much superconductor does a screening signal prove?

A short paper with proofs, four programs and their output.

- `screening-signal.pdf`, `.tex`: the paper.
- `programs/shielding_bound.py`, `.log`: test of the screening inequality on long cylinders of irregular pattern and on flat discs; controls that must fail.
- `programs/vortex_energy.py`, `.log`: test of the energy bound for vortex lattices and of the inequality for the equilibrium moment on irregular superconductors; controls that must fail.
- `programs/second_check.py`, `.log`: a second, independent program for both inequalities; controls that must fail.
- `programs/sample_numbers.py`, `.log`: all numbers of the tables.
- `verify.sh`: checks `SHA256SUMS` and runs the programs (Python 3 with numpy and scipy).

In one sentence: a screening fraction f_i, measured without trapped flux on a sample of radius R, proves a superconducting volume fraction of at least (4 lambda^2/R^2) f_i/(1 - f_i), and for the published pressurised nickelate samples this is a few hundredths of a per cent if the penetration depth lambda is 0.5 micrometres, which is an assumption. This does not say that these materials are not superconductors, nor how large the true volume is. The equilibrium moment as a function of the field can prove much more (mean-field theory).

The published values are readings from the cited papers. The proofs in this paper were made by AI systems; no human specialist has checked them.
