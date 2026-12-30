# The hopping sets a ceiling for electron pair order, whatever the interaction of the densities

Arhan Canli, 30 December 2026. Paper: `ceiling-on-pair-order.pdf` (source `ceiling-on-pair-order.tex`, figure `figure.pdf`). Link: https://github.com/arhancanli/physics-papers/tree/main/ceiling-on-pair-order

**In one sentence.** If electrons on a lattice can move only by hopping with amplitude t, then no interaction that depends only on their numbers at the sites, however strong or long-ranged, also carried by phonons, gives pair order of any symmetry at temperatures T >= 3.9 t (cubic lattice) or 2.34 t (square lattice), at any density.

**What is shown**

- Theorem 1: exponential decay of all correlations that carry charge of one spin species, for every such interaction; no pair field at the boundary, however strong, can select an ordered state, and for pairs of an up and a down electron no order remains when a weak pair field at all sites is switched off. Hard-core bosons are included.
- Theorem 3, on-site attraction U: no pair order for T >= 160 t^2/U (cubic), 58 t^2/U (square), for every U and every density; 104 and 38 at half filling.
- Proposition 4, weak coupling of either sign: no pair order for T >= 4.5 t (U/t)^(1/4) (cubic), 2.7 t (U/t)^(1/3) (square). A table with better numbers at moderate temperature is computed in double precision; it is not a proof, and no theorem uses it.
- Together: the transition temperature lies below an envelope that vanishes at weak and at strong attraction.

**What it does not mean.** The ceiling is not an estimate of a transition temperature. For t = 0.4 eV, 2.34 t is about 10 900 kelvin. No known material is restricted, and nothing is said against superconductivity at room temperature. No order is proved anywhere. Hopping that is changed by phonons, pair hopping and exchange terms are not covered.

**Earlier work.** Explicit ceilings: D. Ueltschi 1999 (5700 t, on-site interactions), D. Rens 2026 (1024 t; 27900 t^2/U and 6000 t^2/U, with phonons); form and exponents at weak coupling: Y. Kashima 2010. Decay at every positive temperature in one and two dimensions, with a power law in two: T. Koma and H. Tasaki 1992. See Section 1.5 of the paper.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing is verified in a proof assistant. The programs check finite statements; that these imply the theorems is shown on paper only.

## How to run the programs

    python3 -m pip install -r programs/requirements.txt
    programs/verify.sh python3 [OUTFOLDER]     # about five minutes, one thread, below 300 MB; needs a C compiler

| file in `programs` | content |
|---|---|
| `kappa_cells.py` | part of the proof: the number for one site (Lemma 9), rigorous rounding; `--control` must fail |
| `strong_ball.py` | part of the proof: the constants of Theorem 3, ball arithmetic; `--control` must fail |
| `weak_table.py` | the numerical table (1.4): double precision with error terms, not interval arithmetic, not part of a proof; `--control` must fail |
| `kappa_polygon.c`, `strong_check.py`, `weak_check.py` | second programs, own methods, floating point |
| `kappa_value.py` | the value of the constant and the end of the method |
| `test_exact.py` | comparison with exact diagonalization of five sites; test of Lemma 11 |
| `figure.py` | draws the figure |

License: CC BY 4.0, see `LICENSE`.
