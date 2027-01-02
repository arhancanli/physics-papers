# No quark condensate at high temperature in SU(3) lattice gauge theory with one staggered field, at every gauge coupling

Paper: `no-quark-condensate-when-hot.pdf` (source `no-quark-condensate-when-hot.tex`), January 2027.

**The question.** Quarks gain most of their mass from pairs of quarks and antiquarks that fill the vacuum (Nambu 1960). When matter is heated enough, these pairs should disappear and the chiral symmetry should come back. Is there a proof in lattice gauge theory with the true gauge group SU(3)?

**The answer.** For one massless staggered quark field, on a lattice with a fixed even number `N_t >= 4` of time slices:

- The lattice is heated by an anisotropy `xi`: quark hopping in time times `xi`, plaquettes with the time direction `beta*xi`, the others `beta/xi`. For every `beta >= 0` and `xi >= B + 4 B^2 beta`, `B = 29600 N_t^(8/7)`, the correlation of psi-bar psi decays exponentially at mass zero, uniformly in the volume, and the condensate at mass `m` is `O(m)`. So psi-bar psi shows no breaking of the chiral symmetry that the lattice action keeps.
- If only the quark hopping in time is raised, by a factor `gamma`, smaller numbers suffice, for example 227 for `N_t = 4`, `beta = 0`, and 29000 for `N_t = 8`, `beta = 1/2`.
- For `beta <= 1/2` and `N_t >= 8`, or `beta <= 1/4` and `N_t >= 4`, there is a condensate at `xi = 1` (folder `chiral-condensate`). So both phases occur on one line of heating, at the same coupling.

**What is not shown.** The thresholds are far from sharp: at `beta = 0` simulations put the transition at `gamma^2/N_t = 1.43`, the bound here is about 13000. The temperatures reached are far above the inverse lattice spacing. Nothing is proved between the two sides, nothing for a theory without lattice, nothing in the limit of many slices. The symmetry is the one U(1) that staggered quarks keep, tested with psi-bar psi only; without a lattice one such field would be four kinds of quarks. `xi` is the anisotropy written into the action, not the measured one.

**What was known.** Tomboulis and Yaffe proved in 1984 and 1985 that SU(2) lattice gauge theory has no chiral symmetry breaking at high temperature, according to a later paper of Tomboulis for all values of the gauge coupling. Salmhofer and Seiler proved chiral symmetry breaking at strong coupling for U(N), N <= 5, and other models. The method, fractional moments, is that of Aizenman and Molchanov (1993). The paper says which texts were read.

**Check it.** `./verify.sh` (Python 3 with numpy, a few minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `programs/one_link.py`: constants and inequalities for one SU(3) matrix. `programs/lattice.py`: determinant, resolvent identity and the decoupling inequality with true cofactors on small lattices, a small simulation on the line of heating, the lattice sums of the cold side. Both contain controls that must fail. They are floating-point tests and no part of the proof. `logs/` holds our runs.

The proofs in this paper were made by AI systems; no human specialist has checked them.
