# A magnetic field that enters only in part: a proof at temperature zero for a designed model of electron pairs in a classical static field

Paper: `field-enters-in-part.pdf` (source `field-enters-in-part.tex`), [DATE], Arhan Canli.

**The question.** Between a lower and an upper field strength magnetic flux enters some superconductors in part, and the material stays superconducting (Abrikosov 1957, from the equations of Ginzburg and Landau). Can one prove from a Hamiltonian of electrons that there is a state between no flux and full flux, when the field may choose every shape?

**The answer, for one designed Hamiltonian** on a cubic lattice without surface (a torus), at temperature zero, with a classical static field that minimises the total energy. Let b be the mean flux per face, H the applied field and g the coupling.

- (A) At every concentration of holes: |H - b| <= C g^2 log(9/g^2) at every H, so flux is inside above a field of this order. If g is small, there are intervals of applied fields that do not depend on the size of the sample, on which H/2 <= b <= H - c g^2 in every state of lowest energy (c > 0 depends on the concentration): a part of the flux stays out, and a diamagnetic moment remains. It is proved on average and on these intervals, not at every H.
- (B) At one hole for every two sites: in every state of lowest energy the field is exactly straight, for every H and g.
- (C) At the same doping and for small H holes and pairs stay in phase along the field, up to a finite length that is exponentially large in 1/(H log^2(1/H)). At the coupling of a real lattice this statement is empty, see below.

**What it is not.** The pairing is put in by hand. No single vortex, no flux h/2e per vortex, no vortex lattice, no order at infinite distance along the field, no order across the field, no upper critical field, no surface, no temperature above zero, no material. Statement (C) is empty at the coupling of a real lattice, g^2 of about 2e-5: flux is inside at the fields where it says something only for g^2 below about 4e-9 (holes) and 3e-14 (pairs); these are estimates. It is a proof of known behaviour in a model and no new prediction.

**What was known.** States with flux inside have been studied with proofs for classical functionals (Ginzburg and Landau) and for the mean-field functional of Bardeen, Cooper and Schrieffer near the critical temperature in given fields. That weak fields stay out was shown in several models, also in earlier papers of this collection, whose results are used here.

**Check it.** `./verify.sh` (Python 3 with numpy, scipy and mpmath, about one minute, below 280 MB; `PYTHON=...` chooses the interpreter). `constants1.py` and `constants2.py` certify the numbers with exact integers and fractions and with different bounds; `layers.py`, `order.py` and `cells.py` are tests in floating point on small systems. Each has false versions that must fail.

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0, see `LICENSE`.
