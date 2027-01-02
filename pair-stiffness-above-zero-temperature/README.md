# Stiffness of electron pairs above zero temperature, with flux period h/2e, in a designed model in which each hop moves one site electron and one edge electron

Paper: `pair-stiffness-above-zero-temperature.pdf` (source `pair-stiffness-above-zero-temperature.tex`), [DATE], Arhan Canli.

**The question.** A superconductor expels a magnetic field (Meissner and Ochsenfeld 1933). London (1935) explained this by a stiffness: a change of phase along the sample costs free energy. Byers and Yang (1961) showed that the free energy of a ring is periodic in the flux, with period h/2e for pairs. For which electron Hamiltonians can this be proved above zero temperature?

**What was known.** Stiffness above zero temperature in electron models is not new: D. Goel (doi:10.5281/zenodo.25661112 and 25659028, December 26, 2026), K. Misaki (doi:10.5281/zenodo.25771067, 25771615, 25768950, 25768973, December 29, 2026), X. Sun (doi:10.5281/zenodo.25740789, December 29, 2026). Section 1 of the paper says what is different here and what is weaker.

**The answer, for one designed Hamiltonian on the cubic lattice** (that of the paper "Long-range order of electron pairs above zero temperature", same collection), at every temperature 0 < T <= 2.5 t (t is the hopping amplitude):

- A twist phi of the phase, that is a flux through the torus of side L, costs at least c(T) dist^2 L - C L^(1-delta) and at most 14.2 t dist^2 L, where dist is the distance of phi from the multiples of pi. c(T) is explicit: 1.86 t, .86 t, .131 t at T/t = .1, 1, 2.5. The period is exactly h/2e.
- In infinite volume a uniform magnetic field along a lattice axis, with flux b per face, costs at least (c/2)|b|(1-o(1)) per site as b -> 0: linear in the field. Among uniform fields with their own energy the field zero is the best one below a positive threshold.
- Above 43.3 t a twist costs nothing in the limit of large L. Between 2.5 t and 43.3 t nothing is decided.

**What it is not.** The model is designed: an energy J >= 40 t that binds the electrons of each vertex into a chosen singlet is put in by hand, a hop moves one site electron and the electron of the edge, so charge moves in units of two electrons; ten site orbitals per vertex; density 1/2. By an exact map the model is two copies of a quantum XY model that share static numbers 0, 1, -1 on the edges. 2.5 t is no number for a material. Only uniform fields are compared: fields arranged in lines are not treated, so this is not a Meissner effect. No numbers are given for C, delta and the threshold of the field, hence no size L from which the lower bound says anything. The second derivative at zero twist is not bounded by L. Nothing is proved about a current that flows without resistance.

**Check it.** `./verify.sh` (Python 3 with numpy and mpmath, a few minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `constants.py` certifies the numbers of Table 1 with interval arithmetic. `fields.py` (orbitals with real phases, random fields, period), `bond.py` (norms of the bond operators), `source.py` (a source with memory against an operator), `measure.py` (weak measurements and entropy) and `hot.py` (high temperature) are floating point checks on small systems and are not used in the proofs. All programs except `hot.py` contain false versions that have to fail.

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0, see `LICENSE`.
