# Exact omnigenity on an irrational surface of a smooth plasma equilibrium forces quasisymmetry

Paper: `omnigenity-forces-quasisymmetry.pdf` (source `omnigenity-forces-quasisymmetry.tex`), 1 January 2027.

**The question.** A fusion plasma can be held in a ring-shaped magnetic bottle. Particles trapped between two places of strong field bounce back and forth and may drift out. Stellarators are shaped so that this drift averages to nearly zero over each bounce; the exact form of the aim is called omnigenity. Can it be reached exactly without the stronger property of quasisymmetry (field strength depending on one combination of the two angles)?

**The answer: no, on an irrational flux surface of a smooth equilibrium.**
- *Theorem.* Smooth field, scalar pressure (vacuum and force-free fields included), one flux surface with irrational rotational transform in a smooth family of flux surfaces: if every trapped particle on it has zero net radial drift per bounce, the field strength on it is quasisymmetric. Jumps between classes of wells are allowed. Analyticity is not assumed: along field lines it follows from force balance.
- *Near a non-degenerate magnetic axis* no irrational surface is exactly quasi-isodynamic.
- *With a preprint of F. Rudolph* (arXiv 2612.38852, not peer reviewed, not checked by us; its author writes that the proofs were written by AI and that the complete proof was not personally checked): exact omnigenity on a dense set of irrational surfaces forces axisymmetry. By the same preprint, quasisymmetry on a single surface does not.

**What it does not say.**
- It is about drift exactly zero. Real devices need small errors, not zero, and there is no number here for any real design.
- Nothing about rational surfaces, magnetic islands or current sheets at the surface.
- The numbers for a linear model (smallest error 2.48e-4 with three harmonics) describe functions on a torus, not equilibria.

**Whose work this rests on.** Cary and Shasharina (1997) proved the statement for analytic fields. Analyticity along field lines is known (Shnirelman; Constantin, Vicol, Wu; Rudolph). Landreman (arXiv 2609.26742v3, Section 4) calls the question for equilibria open. Issue 12368 of Physics Commons (28 December 2026) poses it and states that the implication from bounce means to quasisymmetry has been formalised in Lean 4; no proof was attached when read on 1 January 2027. A reply there of 29 December notes that the real-analytic case appears to follow from Cary and Shasharina with Rudolph; the theorem here is for smooth fields, and the proof here was written without access to it.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. Nothing is verified in a proof assistant. HAL, books and theses were not searched.

## How to run the programs (this does not verify the proofs, which are in the paper)

    bash programs/verify.sh python3 OUTFOLDER

One thread, below 280 MB; numpy is needed. The last line must be `RESULT ALL PASSED`.

| file in `programs` | content |
|---|---|
| `omnigenity.py` | identities, drift formula, fields on a torus, certified eigenvalues; 17 tests, 6 of them controls that must fail |
| `figure.py` | draws the figure (needs matplotlib) |
| `verify.sh` | runs the tests and counts them and the controls |
| `logs` | output of a complete run (1 January 2027), the source of the numbers in the paper |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
