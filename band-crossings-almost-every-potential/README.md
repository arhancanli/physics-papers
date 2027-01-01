# Band crossings, critical energies and the density of states for almost every periodic potential

Author: Arhan Canli. Date: [DATE]. Paper: `band-crossings-almost-every-potential.pdf` (source `.tex`). Link: https://github.com/arhancanli/physics-papers/tree/main/band-crossings-almost-every-potential

**The question.** The sharp features in the density of states of a crystal (Van Hove 1953) and the points where energy bands meet (von Neumann and Wigner 1929) are explained by what is "typical". Is the typical picture true for an electron in a real periodic potential, when only the potential can vary?

**The answer.** Yes, for almost every periodic potential V of any strength, and all bands of -Delta + V. In two dimensions no two bands touch. In three dimensions they touch only in pairs, at finitely many points per band, all of them conical (Weyl points) and none critically tilted. Critical energies at different momenta are different, except for k and -k. The density of states is smooth at every energy, also at the Weyl points, except at the critical energies, where it has exactly Van Hove's jump, logarithm or square root. "Almost every" means a residual set and also probability one for random Fourier coefficients.

**For experiments.** A higher-order Van Hove peak needs one tuned knob or a symmetry. A Weyl point gives no kink in the density of states; close to the critical tilt an ordinary Van Hove point lies next to it in energy.

**What is not covered.** Crystals with an inversion centre or another symmetry (for the inversion centre a part is proved), spin-orbit coupling, magnetic fields, interacting electrons. No quantitative bound: "almost every" says nothing about how close to degenerate a given crystal is.

**Nearest earlier work.** Y. Colin de Verdiere 1991 (small potentials in two dimensions; conjecture of the general picture, proved here for the properties named in the theorems); Z. Tao and M. Yang, arXiv 2608.30189v2, 16 November 2026 (edges of spectral gaps, same operator); V. Tewary, hexagonmath 2612.00925 (9 December 2026) and 2612.07584 (25 December 2026) (all critical points of simple bands, for operators with a varied coefficient matrix). Comparison table on page 1 of the paper.

**Check it.** `./verify.sh` (Python 3 with numpy, scipy, mpmath; a few minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `programs/critical_points_2d.py` counts critical points and band distances in two dimensions; `programs/crossing_3d.py` tests the formulas of the paper at critically tilted crossings in three dimensions and the density of states of a tilted cone. Both contain controls that have to fail. The programs are floating point and prove nothing; the theorem rests on the written proof.

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0, see `LICENSE`.
