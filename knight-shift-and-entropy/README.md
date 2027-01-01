# A gap-independent window between the Knight shift and the entropy of clean weak-coupling singlet superconductors

Paper: `knight-shift-and-entropy.pdf` (source `knight-shift-and-entropy.tex`), 1 January 2027.

**The question.** The Knight shift below Tc tests whether the electron pairs carry spin. The usual comparison needs a model of the gap. Can the heat capacity replace the model?

**The result.** K is the spin part of the Knight shift, S the electronic entropy, both over their normal values at the same temperature. For independent quasiparticles in singlet pairs, every gap shape and every number of bands: Y(S) <= K <= S, where Y is the curve of a uniform gap. At Tc the ratio (1 - K)/(1 - S) is 7 zeta(3)/6 = 1.402. Exchange and phonons move both lines through the normal-state Wilson ratio R: R above 1 lowers them, R below 1 raises them.

**Limits.** Clean crystals, weak coupling, no spin-orbit scattering, one g factor and one hyperfine coupling, small field. Strong coupling and spin-orbit scattering can lift K above S with singlet pairs, and R below .713 must do so near Tc. A point above the window never proves triplet pairing. The data are 36 points on two iron arsenides, read from published figures; K and S were measured on different crystals.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them.

**Run.** `bash programs/verify.sh PYTHON OUTFOLDER` (numpy, scipy, matplotlib; about two minutes, one thread, below 280 MB). The last line must be `RESULT ALL PASSED`. It recomputes all numbers and tries six false statements that must be refused. It does not verify the proofs.

| File | Content |
|---|---|
| `programs/window.py` | y, s and Y by three methods, random gap shapes, slope, 1.187 |
| `programs/spinorbit.py` | weak-coupling gap equation, d wave, spin-orbit scattering |
| `programs/eliashberg.py` | strong coupling |
| `programs/data.py`, `programs/points.csv` | published points and the table |
| `programs/check.py`, `programs/figure.py`, `programs/logs/` | comparison with the paper, controls, figure, logs |

Author: Arhan Canli. License: see `LICENSE`.
