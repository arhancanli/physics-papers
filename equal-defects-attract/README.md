# On a neutral honeycomb sheet the electrons pull two equal defects on opposite sublattices together along a bond direction, whatever the on-site repulsion

Paper: `equal-defects-attract.pdf` (source `equal-defects-attract.tex`), 1 January 2027.

**The question.** Two sites are missing in a graphene-like sheet, or two hydrogen atoms sit on it. Do the electrons pull them together or push them apart, and can the repulsion between electrons change the answer?

**Proved.**
- Honeycomb lattice (infinite sheet as limit of finite tori), hopping to nearest neighbours, any on-site interaction, one electron per site, any temperature above zero: for two missing sites (or two equal orbitals at zero level) on opposite sublattices along a bond direction, the free energy rises strictly with every step of three bond lengths. The numbers exp(-F/T) along these steps are the moments of a positive measure on [0,1].
- Without repulsion the nearest pair has the lowest free energy of all pairs, in any direction and on any sublattices.
- In an antiferromagnet on an even torus (any spin, diagonal coupling below half the neighbour coupling in two dimensions) two missing neighbours have the lowest free energy of all pairs.

**Computed (without repulsion).** The sign is fragile at a distance: a doping of .001 per site turns the attraction into repulsion beyond eight bond lengths for missing sites and beyond five to eight for the orbitals, .01 from four to about eleven; hopping to second neighbours of a tenth does it from seven on. The nearest two distances stay bound in every case of the table. Heat weakens the attraction but never turns it.

**Not covered.** The elastic force in the real lattice, defects on equal sublattices, the strength of the attraction when the electrons repel each other, doping, long-range order, clusters with repulsion. Hydrogen on graphene enters only as one local orbital.

**Earlier work.** The method is that of Bachas (2007). Attraction at long distance without repulsion: Shytov, Abanin, Levitov (2009). Levels of order v/R behind the attraction and reversal with the chemical potential: LeBohec, Talbot, Mishchenko (arXiv 1311.1796). Missing spins, spin 1/2, numerically: Bulut, Hone, Scalapino, Loh (1989).

**Check it.** `./verify.sh` (Python 3 with numpy and scipy, about three minutes, below 280 MB; `PYTHON=...` chooses the interpreter). Four programs in `programs/`, logs in `programs/logs/`. Controls that must fail: wrong bond sign, doping, equal potentials, second neighbours, a strongly frustrated magnet.

The proofs in this paper were made by AI systems; no human specialist has checked them.
