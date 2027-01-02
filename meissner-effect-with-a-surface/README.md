# A weak magnetic field stays out of the bulk of a thick slab above zero temperature: proofs for a designed electron model and for hard-core pairs

Paper: `meissner-effect-with-a-surface.pdf` (source `meissner-effect-with-a-surface.tex`), [DATE], Arhan Canli.

**The question.** In 1933 Meissner and Ochsenfeld found that a weak magnetic field leaves the interior of a metal that becomes superconducting. The sample has a surface, its temperature is above zero, and the final state is a state of equilibrium. Can this be proved from a Hamiltonian, when the field may choose any form?

**The answer, for two models on the cubic lattice.** The sample is a slab of n layers with two open surfaces, at least as wide as thick, in an applied field H parallel to them. The field is classical and static and has its own energy inside and outside. "Flux" is the flux inside in every field of lowest total free energy, for every thickness, if H is weaker than some H_0 > 0.

- *Electrons* (a designed model with a pairing energy, density 1/2, temperatures up to 2.5 or 5 times the hopping amplitude): the flux is at most C times the surface. So the mean field in the slab is at most C/(n-1), and a thick slab keeps the field out of its bulk.
- *Pairs as single particles* (hard-core bosons, density 1/2, temperatures up to 0.23 times the hopping amplitude, where the critical temperature is about 2.0, slabs at least 1/|H| wide): the flux is at most C (log 1/|H|)^6 |H| times the surface. So the depth is bounded by a power of a logarithm.

**What it is not.** For the electrons the bound on the depth is C/(2|H|), which grows when H gets weaker; a depth that stays bounded, as in the theory of F. and H. London (1935), is not proved for them. The logarithm for the pairs comes from the method. C and H_0 have no numbers, and what is explicit is weak: the theorem for electrons says something only for slabs of more than 7000/g^2 layers, by an estimate 15 centimetres or more for usual constants (g is the coupling of the currents to their own field). Only density 1/2, only fields parallel to the surface. Nothing is proved about the place of the flux, a decay with the depth, a current without resistance, or a material.

**What was known.** J.-B. Bru and W. de Siqueira Pedra (2013) proved for a pairing of infinite range, at low positive temperature and for a sample with a surface, that in every sequence of states of lowest magnetic free energy the induction vanishes in the bulk in the limit of a large sample, cancelled by currents at the surface. New here are interactions of finite range and a bound of the flux by the surface for each thickness. D. Goel (December 2026, hexagon:2612.08798) bounds the linear response of electrons with a repulsion only, on a torus, also at low positive temperature. Two earlier papers of this collection treat the electrons of this paper on a torus (`field-expulsion-above-zero-temperature`) and another electron model with surfaces at temperature zero (`how-deep-a-field-enters`).

**Check it.** `./verify.sh` (Python 3 with numpy and scipy, about two minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `slabs.py` (free energies of small open strips of pairs, cutting and closing, fields of lowest total free energy) and `parts.py` (the steps of the proof for pairs) are floating point tests that are not used in the proofs, except for an upper sum for the temperature 0.23. Both contain false versions that have to fail.

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0, see `LICENSE`.
