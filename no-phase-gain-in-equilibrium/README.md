# Unfrustrated easy-plane magnets in thermal equilibrium sense a phase no better than independent spins

A short paper with proofs, two programs and their output.

- `no-phase-gain-in-equilibrium.pdf`, `.tex`: the paper.
- `programs/gibbs_check.py`, `.log`: random Gibbs states of spins 1/2, larger spins and bosons against the bounds, a climbing search, and controls that must fail (easy axis, frustrated exchange, fields of different directions).
- `programs/zeros_and_table.py`, `.log`: zeros of the number polynomials with 40 digits, the two-spin lemma, and all numbers of the table and of Sections 5 and 6.
- `verify.sh`: checks `SHA256SUMS` and runs both programs (Python 3 with numpy and mpmath, about ten seconds, below 100 MB).

In one sentence: cooling an unfrustrated easy-plane magnet in a field of one in-plane direction never makes it a better sensor of uniform rotations about its hard axis than the same number of independent spins; for rotations about an axis in the plane, or rotations that differ from site to site, it can.

The bound is elementary when the mean in-plane field is at most twice the temperature; the theorem is about lower temperatures. The proofs in this paper were made by AI systems; no human specialist has checked them.
