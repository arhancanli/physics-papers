# Two holes bind and four holes form two separate pairs in an antiferromagnet with strong Ising exchange and a 1/r repulsion between the holes

Paper: `separate-hole-pairs.pdf` (source `separate-hole-pairs.tex`), 30 December 2026.

**The question.** Two holes in an antiferromagnet can bind, but at strong exchange holes do not stop at pairs: without a further force they clump. Real holes are charged. Is there a repulsion that keeps two holes together and keeps the pairs apart?

**The result.** For the t-J_z model on the square lattice (only the z parts of neighbouring spins are coupled) with a repulsion V/r between the holes, J_z >= 9t, 0.36 <= V/J_z <= 0.46, every even side L >= 1840 of the torus and all spin states:
- two holes bind, with an energy of at least 0.41 t;
- the energy of four holes is that of two pairs up to C/L; in the ground state the probability that the holes form two pairs at least R apart tends to 1 as L grows, for every R. So there is no bound cluster of four;
- three holes together with one distant hole cost at least 0.39 t more than two pairs.

**What it does not say.**
- It is far from the copper oxides: there J/t is about 0.3 to 0.4, a factor 22 to 30 below the range of the theorem, the exchange is isotropic (Heisenberg, not Ising), and the density of holes is finite.
- For J_z/t between 1 and 3 the window is a numerical result, not proved. At J_z/t = 0.4 no window is shown, not even numerically.
- The pair is not a d-wave pair, and it hardly moves. No superconductivity is shown; a crystal of pairs is more plausible in this model.
- The theorem is about up to four holes, not about a density of holes.

**Earlier work.** The window was found numerically for static holes by T. Barnes and M. D. Kovarik (Phys. Rev. B 42, 6159, 1990). That holes clump without the repulsion was proposed by V. J. Emery, S. A. Kivelson and H. Q. Lin (1990). For the isotropic exchange it was proved in December 2026: at strong exchange by Q. Qian, by JD AI Research Labs and by D. Goel, at weak exchange by D. Goel, who also proved for the Hubbard model that a weak repulsion makes droplets (dates and ranges in Section 1.3 of the paper). We found no earlier proof that holes bind in pairs and that the pairs do not cluster (searches of 30 December 2026).

**How it is proved.** (1) By hand: the hops are bounded by costs at their two ends; the fermionic signs of a pair are kept in a small matrix at each site. This leaves a function B of the configuration that is a sum over clusters. (2) By computer: B >= 0 for all clusters of up to four holes with all spins around them. Three separately written programs, each of which decides the theorem alone. (3) By hand, with a few numbers from a program: cuts on many length scales compare four holes with two exact pairs; the repulsion pays for the cuts.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. The programs use double precision, not interval arithmetic (Section 6 of the paper). Nothing is verified in a proof assistant.

## How to run the programs (this does not verify the parts proved by hand)

    sh programs/verify.sh python3 c++ OUTFOLDER      # about 3 to 8 minutes, one thread, below 200 MB; numpy and scipy are needed for one test

The last line must be `RESULT ALL PASSED`. Four controls inside the script must be refused: star energies too large and lambda too small (in the programs and in the conditions), trial states without signs, minima divided by ten.

| file in `programs` | content |
|---|---|
| `minima_a.cpp`, `minima_b.cpp`, `minima_c.cpp` | three programs for the minima of B (Section 4.1); A and B give lower bounds, C exact minima |
| `make_points.py`, `points_solve.py`, `points.txt` | the corner points J, V, lambda, u_s, u_t; the last two lines are the slopes for J to infinity |
| `trial_make.py`, `trial_states.txt` | trial states with two holes, integer coefficients and exact sums |
| `conditions.py` | sums of the trial states by a second method, Table 1, conditions (C1), (C3), (C4) |
| `test_operator.py`, `test_bound.py` | tests that are not part of the proof |
| `energies.cpp` | numerical energies of Section 7, not part of the proof |
| `verify.sh` | runs everything, with controls |
| `logs` | outputs of a complete run; `energies.log` (Table 2) and `section7_other.log` belong to Section 7 |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.

Change of 30 December 2026: one missing line `#include <string>` added in `programs/minima_a.cpp`, which some compilers need; paper, theorems, tables and results unchanged.
