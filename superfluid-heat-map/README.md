# Superfluid weight against residual heat: a map and a lever rule for dirty d-wave superconductors

A short paper with proofs, five programs and their output.

- `superfluid-heat-map.pdf`, `.tex`: the paper. `map.pdf`: its figure.
- `programs/heat_jump.py`, `.log`: the table and the figure: residual heat and heat jump of overdoped Tl2Ba2CuO6 at the published superfluid weight, and the residual heat that the measured jump asks for when the scatterers next to the dopants are weak, of 45 degrees, or unitary. `python3 heat_jump.py map.pdf` draws the figure (matplotlib).
- `programs/absolute.py`, `.log`: a second program with another method. It repeats the published calculation for Tl2Ba2CuO6 without a fitted number, with and without the changes of hopping, and recalculates the last lines of the table. `nan`: the jump is not reached with a share of up to 0.6.
- `programs/line.py`, `.log`: weak scattering by lattice potentials and point scatterers on a Fermi line; the numbers for La2-xSrxCuO4.
- `programs/lens_test.py`, `.log`: random mixtures against Theorem 1, the lever rule, controls that must fail, two cases with 34-digit arithmetic.
- `programs/angle_test.py`, `.log`: Theorem 2 against a finite phase gradient. Rows with y = 0 are cases in which the 192 angles do not resolve the gap nodes; they test the identity only.
- `READINGS.md`: which published number was read where.
- `verify.sh`: checks `SHA256SUMS` and runs all programs (Python 3 with numpy, scipy and mpmath).

In one sentence: at given residual heat, any mixture of point scatterers leaves a superfluid weight between two curves, and for overdoped Tl2Ba2CuO6 near 25 K the residual heat, not yet measured on these crystals, would tell which scatterers are present next to the dopants: about 0.35 of the normal value for weak ones, 0.41 for a phase shift of 45 degrees, 0.58 for resonant ones, at the published superfluid weight and heat jump.

The numbers are floating point. The data are quoted from published texts or read by eye from published figures. The proofs in this paper were made by AI systems; no human specialist has checked them.
