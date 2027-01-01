# Which glue makes which pair: a sign test for a class of models

Paper: `which-glue-makes-which-pair.pdf` (source `which-glue-makes-which-pair.tex`), 1 January 2027.

**The test.** Put two electrons, then four, on a small cluster with four-fold symmetry and turn it by 90 degrees. If the ground states are not degenerate, they are multiplied by numbers r(2) and r(4). In every model of the class treated here r(4) = r(2)^2, at every coupling and with any number of bosons. The class: hopping and glue respect one antiunitary symmetry U with U^2 = -1 (electron-phonon models without repulsion; two-orbital models of antiferromagnetic fluctuations).

**What a violation excludes.** No model of the class, with any bosons, coupling strength or additional orbitals, has these ground states. Only models of this class are excluded; Coulomb repulsion between the electrons is outside it. The repulsive Hubbard model on four sites has r(2) = +1 and r(4) = -1 (computed), so it is outside.

**How sharp it is (computed).** Of nine repulsive Hubbard clusters, eight break the pattern under turns and shifts; the periodic square lattice of eight sites breaks it only when two sites with equal neighbours are exchanged. With four electrons on four sites r(4) stays +1 until the repulsion reaches 0.98 to 1.00 of the phonon attraction on the same site, so a pass does not show that repulsion is absent.

**Also proved.** 2E(N+1) >= E(N) + E(N+2) for even N. A one-body quantity that is odd under U (spin density, loop currents and similar) has long-range order only if one particular pair, fixed by U, has it too; in chains and layers at positive temperature it has none, if only a fixed finite-range hopping moves electrons between the cells.

**What is not covered.** One-band models with strong repulsion are outside the class: the d-wave superconductivity of the cuprates is neither proved nor explained. No superconducting order is proved. No measured data were examined. Degenerate levels: one state with the stated symmetry exists, nothing is said about the others.

**Earlier work.** The cone of states behind the test is due to Xu and Wei (arXiv:2510.06226), the special role of the pair fixed by U to Zhang and Bultinck (arXiv:2503.07747); in lattice gauge theory such arguments go back to Weingarten (1983), Vafa and Witten (1984) and, for a pair, Kogut, Stephanov and Toublan (hep-ph/9906346). The paper lists what was read and what was not.

**Check it.** `./verify.sh` (Python 3 with numpy and scipy, about three minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `programs/random_models.py` tests the three theorems on random models, with two controls that must fail; `programs/hubbard_table.py` computes four Hubbard clusters and `programs/hubbard_clusters.py` nine, by another method, both with an attractive control; `programs/exact_check.py` checks Theorems 1(b) and 3 by exact diagonalisation with a quantum oscillator; `programs/phonon_threshold.py` finds how much repulsion a phonon tolerates; `programs/two_glues.py` tests Proposition 1 and the extra term of Theorem 2, with one control that must fail. `programs/minors.py` holds the common functions. Results: `logs/`. All numbers are floating point; no proof depends on them.

The proofs in this paper were made by AI systems; no human specialist has checked them.
