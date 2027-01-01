# A floor for the cooling time of an ion in a gas from its mobility

Paper: `cooling-time-from-mobility.pdf` (source `cooling-time-from-mobility.tex`), 1 January 2027.

**The question.** An ion or atom of mass m, slightly warmer than a dilute gas of atoms of mass M, cools down by collisions. How fast can this go, if only its mobility K is known and not the interaction potential?

**The answer.** For every law of elastic scattering

    tau_E >= [(m+M)/(2m)] tau_v = (m+M) K / (2q),   D <= 2 k T tau_E / (m+M),

where tau_E and tau_v are the areas under the decay curves of a small excess of temperature and of a small mean velocity. Equality holds when the rate of momentum transfer does not depend on the relative speed g. If this rate changes no faster than g or 1/g, the cooling time is at most 13.2 per cent above the floor for every mass ratio (proved); a numerical search found at most about 3 per cent.

**Limits.** Dilute, non-degenerate gas at rest, elastic collisions, small excess of temperature, no field. The statement is about areas under decay curves, not about fitted rates: a fit to the beginning of the decay may lie below the floor, and the slowest decay rates obey no such rule. Page 1 says how to measure the area.

**Example.** K+ in helium at 294 K: pressure times cooling time is at least 0.513 microsecond mbar. This is a prediction; we found no measurement with a reliable pressure to compare with.

The proofs in this paper were made by AI systems; no human specialist has checked them.

## Files
* `programs/harmonic_check.py`, `programs/gaussian_check.py`: two independent programs (floating point), with controls that must fail.
* `programs/verify.sh PYTHON OUTFOLDER`: runs both; needs numpy and scipy, a few minutes, below 280 MB. Last line: `RESULT ALL PASSED`.
* `programs/logs`: the logs of our run.
* `figures/make_figure.py OUT1.json FIGURE.pdf`: the figure from the output of the first program (needs matplotlib).

Licence: see `LICENSE`. Author: Arhan Canli.
