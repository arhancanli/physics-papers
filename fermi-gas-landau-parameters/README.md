# Heat, compressibility and spin susceptibility of a dilute Fermi gas: Landau's parameters to first order from the many-body Schrödinger equation

Paper: `fermi-gas-landau-parameters.pdf` (source `fermi-gas-landau-parameters.tex`), 31 December 2026.

**The question.** The electrons in a metal hardly store heat (Sommerfeld 1928). Why does this survive the repulsion between them? Landau explained it in 1956. Can one derive it from the Schrödinger equation of all particles, at least for a dilute gas?

**Whose work this rests on.** All the hard analysis is due to others: the energy of the ground state, proved by Lieb, Seiringer and Solovej (Phys. Rev. A 71, 053605, 2005), and the free energy at positive temperature, proved by Seiringer (Commun. Math. Phys. 261, 729, 2006). For the second order at T = 0 we use the theorem of Giacomelli, Hainzl, Nam and Seiringer (arXiv 2505.22340). This paper is a corollary of their theorems: it adds the conclusion, with error terms, in a few elementary steps.

**The result**, for spin-1/2 fermions with a repulsion of finite range (hard spheres included), Fermi momentum k_F, scattering length a, in the thermodynamic limit, as k_F a -> 0:
- *Compressibility.* The gas becomes harder to squeeze: F0s = +(2/pi) k_F a.
- *Spin susceptibility.* It becomes easier to magnetise: F0a = -(2/pi) k_F a.
- *Heat.* It does not change at first order: m*/m = 1 + o(k_F a). This holds also where the interaction energy is much larger than all the heat in the gas.
- *Entropy.* It is that of the free gas, linear in T, in a window of temperatures that opens as the gas becomes dilute.
- *Second order.* For square-integrable potentials the compressibility and the susceptibility at T = 0 are obtained also to second order.

**What it does not say.**
- These are not electrons in a metal: the gas is dilute and the repulsion has a finite range.
- The gas becomes dilute before it becomes cold. Nothing is proved about T -> 0 at one given density.
- The three quantities are means over intervals (finite differences), not derivatives at a point. No quasi-particles are proved.
- No numbers at real densities: the exponents are tiny (1/26, 1/66, 1/80) and the constants unknown.
- The heat is not treated to second order (Galitskii's effective mass); that is open problem PC-90719 of the Physics Commons collection.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. Nothing is verified in a proof assistant. The places where we searched for earlier work are in Section 1.7; HAL was not searched.

## How to run the programs (this does not verify the proofs, which are in the paper)

    bash programs/verify.sh python3 OUTFOLDER

A few seconds, one thread, below 280 MB; numpy and scipy are needed. The last line must be `RESULT ALL PASSED`. All numbers are floating point.

| file in `programs` | content |
|---|---|
| `landau.py` | the two second differences at first and second order, the free gas at T > 0, the coefficient at fixed chemical potential; four controls that must fail |
| `steps.py` | the lemma on random concave functions and on the extremal example, the exponents as fractions; three controls that must fail |
| `verify.sh` | runs everything and counts the controls |
| `logs` | outputs of a complete run (31 December 2026) |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
