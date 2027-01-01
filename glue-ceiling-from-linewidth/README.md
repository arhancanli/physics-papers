# A ceiling for T_c from the normal-state linewidth, for every boson glue and bands of any shape, in Eliashberg theory

If the electrons of a superconductor attract each other by exchanging bosons (phonons, spin, charge or current fluctuations, in any mixture and for any symmetry of the gap), the same bosons damp the electrons in the normal state. Within Eliashberg theory this gives a necessary condition on the half width Gamma_k = -Im Sigma_k measured at T_c. At some point k

    max over -E <= w <= 0 of [ Gamma_k(w) - 0.9 Gamma_k(0) / kappa ]  >=  C(kappa, E) k_B T_c .

E is the energy to which the width is known (the statement then concerns bosons up to E - 5 k_B T_c), kappa the ratio of the largest density of final states at any energy to the smallest one within E of the Fermi level. For E = 40 k_B T_c: C = 12.50 (kappa = 1), 8.88 (1.5), 7.06 (2), 5.14 (3). Table 1 of the paper has more values.

- Width below the ceiling at every k: part of the attraction is instantaneous on the scale of the measurement, or kappa was too small, or a named assumption of the theory fails.
- Width above the ceiling: says nothing about the origin of the pairing.

**Version 3 (1 January 2027): what was wrong.** Versions 1 and 2 gave as the main rule a rise of the half width by 13.59 k_B T_c, which is true only for a band much wider than all boson energies with a constant density of states, and a sharper test that would have excluded true superconductors with ordinary bands. Both are replaced; the old rule is now a special case (Section 5).

Proved on paper: the theorems and propositions. Computed in floating point, not certified: all constants. Estimated from published tables and figures: the materials. First-order transitions are covered only for the infinitely wide band.

Run `PY=python3 bash verify.sh` (numpy 2 and scipy, about 300 MB, two to three minutes).

- `programs/bandrule.py`: checks the functions behind Table 1 (`certificates.json`) and prints the table; `bandrule.py make OUT.json` finds them again (five minutes); `bandrule.py test CURVE.txt T E KAPPA` applies the sharper test to measured curves.
- `programs/check_band.py`: the theorem for a band of any shape (Section 3) on random models. `programs/finite_band.py`: bands of finite width at their own T_c against the old and the new tests.
- `programs/constants.py`, `programs/check.py`: the infinitely wide band. `programs/materials.py`: published numbers; `python3 programs/materials.py figure out.png` draws the figure (matplotlib).

Every test has a control that must fail. The proofs in this paper were made by AI systems; no human specialist has checked them. Licence: CC BY 4.0.
