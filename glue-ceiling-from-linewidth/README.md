# A ceiling for T_c from the normal-state linewidth, for every boson glue in Eliashberg theory

If the electrons of a superconductor attract each other by exchanging bosons (phonons, spin, charge or current fluctuations, in any mixture and for any symmetry of the gap), the same bosons damp the electrons in the normal state. Within Eliashberg theory this gives a necessary condition: at some point k of the Fermi surface the half width -Im Sigma_k, measured at T_c, must rise by at least 13.59 k_B T_c between the Fermi level and high energy (full width: 27.19 k_B T_c). That is 108 meV for 92 K.

- T_c above the ceiling: part of the attraction is instantaneous on the scale of the measurement, or a named assumption of the theory fails.
- T_c below the ceiling: says nothing about the origin of the pairing.

Proved on paper: Theorem 1, Propositions 2 to 4. Computed in floating point: the constants (`programs/constants.py`). Estimated from published tables and figures: the materials (`programs/materials.py`).

**Version 2 (1 January 2027): a warning added, no theorem changed.** The sharper test (recipe, step 5) assumes a band much wider than the boson energies. For a flat band of half width 80 k_B T_c it gives r = 0.70 to 0.90 at the true T_c instead of 1: no exclusion may be read from such values. The one-number rule moves by about 2 per cent in the same example (`programs/finite_band.py`).

Run `PY=python3 bash verify.sh` (numpy, less than 300 MB, one to two minutes). `programs/check.py` tests every statement on random models; each test has a control that must fail. `python3 programs/materials.py figure out.png` draws the figure (matplotlib).

The proofs in this paper were made by AI systems; no human specialist has checked them. Licence: CC BY 4.0.
