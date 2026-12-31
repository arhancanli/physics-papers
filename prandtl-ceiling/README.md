# The Prandtl number of a dilute monatomic gas is at most 2/3

Paper: `prandtl-ceiling.pdf` (source `prandtl-ceiling.tex`), 1 January 2027.

**The question.** Collisions between atoms limit both the heat conductivity and the viscosity of a gas. The Prandtl number Pr = c_p eta / lambda compares the two. For dilute monatomic gases textbook theory gives about 2/3, and exactly 2/3 for Maxwell molecules. Can it be larger for some force between the atoms?

**The answer: no.** For one species of structureless atoms and every law of elastic collisions the linearised Boltzmann equation gives

    lambda >= (15/4) (k/m) eta,   that is   Pr <= 2/3   (in d dimensions Pr <= 1 - 1/d).

For gases with an angular cut-off, equality holds exactly when the viscosity cross section is inversely proportional to the relative speed.

**How to use it.** For a pure noble gas at low density compute r = lambda M / (31.179 J/(mol K) x eta). If it is below 1 by more than the error, then the two numbers, their stated errors and the hypotheses (pure, dilute, atoms in the ground state) cannot all be right. No interatomic potential is needed. A viscosity gives a lower limit for the conductivity.

**What it does not say.**
- Mixtures: the statement is false there. The paper has an exact model with Pr = 17605/21507 = 0.819.
- Molecules, excited or oriented atoms, dense, degenerate or relativistic gases, electrons: not covered.

**Measured values.** Compatible with the bound within their error of 0.5 per cent: eight measured pairs of neon, argon, krypton and xenon near room temperature (the scale of the viscosity is the computed viscosity of helium), and the measured conductivity of helium with its computed viscosity. Not compatible: two published zero-density conductivities of argon, at 320 and 340 K, lie 0.8 and 1.0 per cent below the floor, 1.3 and 1.7 times the stated error, which is two standard deviations. The paper discusses them in Section 7.

**Earlier work.** The value 2/3 in lowest order and small deviations in higher orders are textbook knowledge; Kihara's second approximation already has Pr <= 2/3 for every potential. The standard books were not checked for an older statement of the exact inequality, because we found no open copy; HAL and OpenAlex were not searched.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. The finite algebra of the proof is verified in Lean 4 (`lean/PrandtlBound.lean`); the Boltzmann equation, the steps with integrals and the theorem as a whole are not. Section 6 of the paper lists both parts.

## How to run the programs (this does not verify the proof, which is in the paper)

    bash programs/verify.sh python3 OUTFOLDER

About 10 seconds (measured: 6 seconds), one thread, below 100 MB; numpy and scipy are needed. The last line must be `RESULT ALL PASSED`.

| file | content |
|---|---|
| `programs/lemma_exact.py` | the central identity in rational arithmetic, 72 cases, one control that must fail |
| `programs/prandtl_check.py` | direct integration of the collision form; 3000 random cross sections in 2, 3, 4 and 7 dimensions, hard spheres, equality, mixtures; 17 tests, 5 of them controls that must fail |
| `programs/measured_pairs.py` | the thirteen pairs of Section 7 with their errors; with a file name as argument it draws the figure (needs matplotlib) |
| `programs/verify.sh` | runs everything and counts the tests and the controls |
| `programs/logs` | output of a complete run (1 January 2027), the source of the numbers in the paper |
| `lean/PrandtlBound.lean` | Lean 4 with Mathlib, no `sorry`; prints the axioms used |
| `figures/pr.pdf` | the figure |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
