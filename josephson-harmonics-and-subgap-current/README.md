# Josephson harmonics and sub-gap current: two-sided bounds for every distribution of transmissions

Paper: `josephson-harmonics-and-subgap-current.pdf` (source `.tex`), 1 January 2027.

**The question.** The second harmonic E_2 of a Josephson junction in a qubit can come from the barrier or from an inductance in series. The direct sub-gap current of the same junction sees only the barrier. This method, with the relation to leading order in the transmissions, is that of Perello and others, arXiv 2611.17511 (12 November 2026). Here we ask what remains true for every distribution of transmissions.

**The answer.**
* One electrode normal, sub-gap conductance G_A at zero bias (proved): `.0277 <= |E_2| / [Delta (h/2e^2) G_A] <= 2/(15 pi) = .04244...`. This needs a junction made for it.
* Both electrodes superconducting, two voltages (computed): `|E_2| <= (h/2e) [.0152 I(1.2 Delta/e) + .0093 I(.85 Delta/e)]`; if all the current flows through the channels and the second current is at most 5 per cent of the other one, `|E_2| = (h/2e) (.0146 +- .0010) I(1.2 Delta/e)`.
* Test of the model on one junction (computed): `I(1.1 Delta/e) / (G_A Delta/e)` lies between 1.75 and 2.21.

**Limits.** Short junction, BCS leads, transmissions that do not depend on energy on the scale of the gap, no charging effects, no radiation, low temperature. Charging, radiation and voltage noise can lower the current and would make the ceilings unsafe.

The proofs in this paper were made by AI systems; no human specialist has checked them.

## Files
* `programs/series_check.py`: coefficients, an exact certificate in rational arithmetic, random sets of channels.
* `programs/transport_check.py`, `programs/scattering_check.py`: the currents by two different methods, the windows, the limits. Floating point.
* All three contain controls that must fail.
* `programs/verify.sh PYTHON OUTFOLDER`: runs all three; needs numpy, a few minutes, below 280 MB. Last line: `RESULT ALL PASSED`.
* `programs/logs`: the logs of our run.
* `figures/make_figure.py OUT1.json OUT2.json FIGURE.pdf`: the figure from the outputs of the programs (needs matplotlib).

Licence: see `LICENSE`. Author: Arhan Canli.
