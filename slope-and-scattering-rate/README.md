# What resistivity says about the scattering rate of a metal: a floor for the total rate, two correction factors for its slope

Paper: `slope-and-scattering-rate.pdf` (source `.tex`), 1 January 2027.

**The question.** Scattering rates of strange metals are often read from `n e^2 rho/m*`, with `m*` from the heat capacity. What does this number guarantee when the Fermi surface is not a circle and the rate is not the same everywhere on it?

**The answer.**
* Total rate (proved on paper): for closed Fermi surfaces, any velocities and any rate, the estimate is at most the density-of-states average of the total rate; `rho` is the geometric mean of the principal resistivities. Layered metals with open cylinders: a sharp factor `<A>/<sqrt A>^2`.
* Slope (proved on paper): true coefficient of a uniform T-linear rate = estimate x C/F, with C >= 1 from the band and F >= 1 from the anisotropy of the residual rate. Either sign of the error is possible.
* One published model (Nd-LSCO, p = .24; floating point): between 6 and 25 K the usual procedure returns .61 where 1.20 was put in.

**What does not follow.** No Planckian limit is refuted or confirmed. Direct measurements of the rate are not touched. For the other cuprates only C is given; F is not known there.

**Earlier work.** Haldane (arXiv:1811.12120) replaced the estimate by a Fermi-surface integral with one rate; Shekhter et al. (arXiv:2406.12133) introduced the shape factor that is called C here; Cohen (1958) compared optical and thermal mass for every Fermi surface (only the abstract was read; the inequality for a constant rate may stand there).

**Check it.** `bash verify.sh` (python3 with numpy; a few minutes, below 200 MB). `programs/contour.py`: line integrals, random tests, controls. `programs/grid.py`: histogram over the zone, no shared code. `programs/check.py`: compares both on every C of Table 2. `programs/model.py`: written separately, the exercise for Nd-LSCO only. `logs/`: their output.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them.

License: see `LICENSE`.
