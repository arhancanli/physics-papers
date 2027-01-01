# Particles with Coulomb or other fixed pair forces have no equal energy gaps in almost every trap

Paper: `no-equal-gaps-in-traps.pdf` (source `no-equal-gaps-in-traps.tex`), 2 January 2027.

**The question.** An isolated cloud of atoms looks at rest at almost all times if no two pairs of its energy levels have the same distance (von Neumann 1929; Reimann 2008; Linden, Popescu, Short, Winter 2009). This condition is usually assumed. Does it hold for interacting particles when the force between them is given by nature and only the trap can be chosen?

**The answer.** Yes, for almost every trap.

- The force between the particles is fixed: Coulomb of either sign or Yukawa in two and three dimensions, analytic soft forces, and, for bosons in a trap in three dimensions, hard spheres.
- The container is star-shaped about one point (box, ball, cylinder), or the particles are in a growing trap on the whole space.
- For bosons and for fermions in one spin state all levels are simple and no two energy differences are equal. For electrons with spin 1/2 the only equalities left are the multiplets of the total spin.
- "Almost every" means two things at once: the exceptional traps are a countable union of nowhere dense sets, and a random trap is good with probability one. An arbitrarily small smooth dent makes any given trap good.
- So, from every initial state that is spread over many levels, every bounded observable stays near one fixed value at almost all times.

**What is not shown.** No time scale: the time until rest can exceed every laboratory time. Rest is not heat: the value is not shown to be thermal. Nothing follows for one given trap: the perfect harmonic trap is an exception for every force (the centre of mass swings for ever, Kohn 1961), and the perfectly round trap is an exception in two and three dimensions for forces that depend on the distance only; most laboratory traps are close to both. Not covered: containers that are not star-shaped, several fixed nuclei, real helium (a deep attractive well behind a hard core), fermions with hard cores, contact and dipole forces, spins above 1/2.

**What was known.** For one particle: Mason and Sigalotti (arXiv 0911.5650), Privat and Sigalotti (arXiv 0809.2889). For spin chains with free couplings: Huang (arXiv 2104.02053). For random matrices: Roos and others (arXiv 2408.15832). Computed statistics of sums of levels: Riddell and Pagliaroli (arXiv 2307.05417). Simple levels for generic bounded potentials: Chatzakou and Helffer (arXiv 2605.31368). The paper says which texts were read.

**Check it.** `./verify.sh` (Python 3 with numpy and scipy, about a minute, below 280 MB; `PYTHON=...` chooses the interpreter). `programs/traps.py` computes levels of two and three particles and tests the formulas; `programs/spins.py` tests the part on electrons with spin; `programs/spheres.py` tests, for two particles only, the shift of the ground level on which the theorem on hard spheres rests. All three contain controls that must fail. They are floating-point tests of finite statements and no part of a proof. The theorem on hard spheres itself was not tested. Nothing was checked by a proof assistant.

The proofs in this paper were made by AI systems; no human specialist has checked them.
