# Two-sided linear bounds for the shift of the critical density in the classical field theory of the Bose gas

Paper: `bose-gas-critical-shift.pdf` (source `bose-gas-critical-shift.tex`), 31 December 2026.

**The question.** Does a weak repulsion between the particles raise or lower the temperature at which a gas of bosons condenses, and by how much? From 1957 on calculations disagreed, about the sign (up or down) and about the size (proportional to the scattering length a, or to its square root). Later work computes the coefficient c in Delta T_c / T_c = c a n^(1/3) in an effective model: a classical field theory with a complex field and a quartic interaction of strength u. Simulations of this model gave c = 1.32(2).

**The result.** For this classical field theory on the cubic lattice, in the limit u -> 0, which is also its continuum limit: the critical density lies below its value at u = 0 by at least D_1 u and at most D_2 u per real component, with D_1 = 1.83e-5 and D_2 = 5.721e-3. In the units of the Bose gas every limit point of c for u -> 0 satisfies

    0.04 < c < 12.7 .

So in the classical field theory the shift of the critical temperature is positive and lies between two linear functions of the coupling. The same is proved for a field with one component, with other constants.

**What it does not say.**
- It is not a theorem about the quantum gas. The step from the quantum gas to the classical field is a physical argument.
- It is not proved that c exists as a limit, nor that c is the same for other lattices.
- The window is wide: the two constants differ by a factor of about 313.
- "Critical" means the end of the regime of finite susceptibility. That long-range order begins exactly there is not proved.

**What is new and what is not.** The tools are known: the infrared bound of Froehlich, Simon and Spencer, and the inequalities for Feynman diagrams of Brydges, Froehlich, Sokal (1983) and Bovier, Felder (1984), which go back to the random walk representation of Symanzik and of Brydges, Froehlich, Spencer. New are a cut-off in the inequality of third order, a sharper form of the infrared bound, and their use at the critical point. We found no earlier bounds of this kind; where we searched is written in Section 4 of the paper. HAL, OpenAlex, zbMATH and MathSciNet were not searched.

**How it is proved.** The shift comes from momenta of order u, where perturbation theory of second and third order can be turned into inequalities. For much smaller momenta perturbation theory fails; there only signs are used. All diagrams have positive transforms, so the unknown propagator can be replaced by a free one.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing is verified in a proof assistant.

## How to run the programs (this verifies the constants, not the proofs, which are done by hand)

    bash programs/verify.sh python3 OUTFOLDER

Less than a minute, one thread, about 150 MB; numpy and python-flint are needed. The last line must be `RESULT ALL PASSED`.

| file in `programs` | content |
|---|---|
| `momentum.py` | certifies D_1 and D_2 in ball arithmetic; third-order terms as integrals over momenta, second order in closed form and on cells |
| `position.py` | certifies D_1 and D_2 in ball arithmetic a second time, written separately, in position space; no integral over momenta |
| `inequalities.py` | numerical tests (floating point) of the correlation inequalities on small rings, with false versions that must be violated |
| `verify.sh` | runs everything and checks the controls |
| `logs` | outputs of a complete run (31 December 2026) |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
