# Certified constants in Maxwell's law for the viscosity of a dilute hard-sphere gas

Paper: `maxwell-gas-viscosity.pdf` (source `maxwell-gas-viscosity.tex`), 31 December 2026.

**The question.** Thinning a gas does not make it less viscous: half as many particles each carry their momentum twice as far. Maxwell derived this in 1860 and found it very startling. How large is the viscosity of a dilute gas of hard spheres exactly, and what do the theorems that start from Newton's laws say about its independence of the density?

**The answer.**
- *Two constants (new are the proven bounds, not the digits; a thesis of 2008 printed more digits, and they lie inside the bounds):* for spheres of diameter a, mass m, temperature T the viscosity is c (m k T)^(1/2)/a^2 with 0.17913617700414 < c < 0.17913617700417, and the heat conductivity is kappa k (k T/m)^(1/2)/a^2 with 0.67783290402185 < kappa < 0.67783290402293. The upper bounds rest on a short explicit bound for the spectral gap of the linearised collision operator in two sectors.
- *Densities (a corollary of work of others):* in a periodic box whose side is a fixed, large number of mean free paths, shear waves decay at the rate given by this one viscosity for all densities below a threshold, which depends on that number and on the error allowed. The hard analysis is by Bodineau, Gallagher, Saint-Raymond and Simonella (gas in equilibrium, published in a journal) and by Deng, Hani and Ma (a flow that is put in, a preprint). For the gas in equilibrium their theorem is needed for a fixed collision rate other than the printed one (a box of another side); the paper names this as a hypothesis.

**What it does not say.** Nothing about dense gases or liquids, about real molecules, which are not hard spheres, or about walls. The thresholds are not explicit and cover no laboratory gas with numbers. There is no comparison with measurements.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. Nothing is verified in a proof assistant.

## How to run the programs

    bash programs/verify.sh python3 OUTFOLDER

One thread, below 280 MB, a few minutes; numpy and python-flint are needed. The last line must be `RESULT ALL PASSED`.

| file in `programs` | content |
|---|---|
| `bounds_exact.py` | part of the proof of Theorem 1: both bounds in rational arithmetic |
| `bounds_arb.py` | the same bounds built another way, in ball arithmetic |
| `third.py` | a control: matrix from a generating function, residual by Parseval's identity |
| `compare.py` | tests the numbers of the paper against the logs and the published digits against the bounds; two controls that must be refused |
| `verify.sh` | runs everything, with four damaged inputs that must be refused |
| `logs` | outputs of a complete run (31 December 2026), the source of the numbers in the paper |

Theorems 2 and 3 are proved in the paper, not by the programs.

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
