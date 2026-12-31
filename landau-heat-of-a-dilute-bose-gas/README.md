# Sound waves and the heat of a dilute Bose gas: Landau's T^3 law from the many-body Schrödinger equation

Paper: `landau-heat-of-a-dilute-bose-gas.pdf` (source `landau-heat-of-a-dilute-bose-gas.tex`), 31 December 2026.

**The question.** How much heat does a quantum fluid take up when it is warmed a little above absolute zero? As much as a gas of sound waves, said Landau in 1941 about superfluid helium. Does this follow from the Schrödinger equation of all particles?

**Whose work this rests on.** All the hard analysis is due to others: the formula for the free energy of a dilute Bose gas at low temperature, proved by Haberberger, Hainzl, Nam, Seiringer and Triay (arXiv 2304.02405), by Fournais, Junge, Girardot, Morin, Olivieri and Triay (arXiv 2408.14222) and by Haberberger, Hainzl, Schlein and Triay (arXiv 2405.03378); for hard cores at T = 0 also by Basti, Brooks, Cenatiempo, Olgiati and Schlein (arXiv 2609.25314). Theorem 1 of this paper (entropy) is a direct consequence of these results. Added here are the conclusions that physics has long drawn from the formula, now as theorems with error terms. This uses only that the free energy is concave in the temperature and convex in the density.

**The result**, for a dilute gas of bosons that repel each other (density rho, scattering length a, units hbar = 2m = k_B = 1), in the thermodynamic limit, at temperatures T of the order of rho a and below, as rho a^3 -> 0:
- *Entropy.* It is that of an ideal gas of Bogoliubov excitations. At T = rho a it is 1.609 per cent of the entropy of the ideal Bose gas.
- *Landau's law.* For small T/(rho a) the entropy per volume is (2 pi^2/45) T^3/c^3 with the sound speed c = 4 sqrt(pi rho a), and the heat taken up between two temperatures follows the corresponding T^4 law.
- *Two sound speeds are one.* The speed read off from the heat is the speed read off from the compressibility.
- *Fixed chemical potential.* The thermal part of the pressure does not depend on the interaction, to leading order.
- *Hard spheres.* Only one half: the entropy is at most 64/27 times Landau's value, up to an error term.

**What it does not say.**
- The gas becomes dilute before it becomes cold. Nothing is proved about T -> 0 at one given density, except an upper bound.
- No accuracy in numbers at a given density. The constants are not explicit, and the exponents are tiny.
- Nothing about liquid helium, which is dense.
- No specific heat at a single temperature, only means over intervals.
- Nothing about the normal density or about superfluidity itself (flow without friction).

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. Nothing is verified in a proof assistant. The places where we searched for earlier work are in Section 1.6; HAL was not searched.

## How to run the programs (this does not verify the proofs, which are in the paper)

    bash programs/verify.sh python3 OUTFOLDER

About a minute, one thread, below 280 MB; numpy and scipy are needed. The last line must be `RESULT ALL PASSED`. All numbers are floating point.

| file in `programs` | content |
|---|---|
| `entropy.py` | Table 1 and Figure 1 in three ways, the bounds of Lemma 3.2; four controls that must fail |
| `steps.py` | Lemma 3.1 on random concave functions and on the extremal example, the supremum of Theorem 5, the scaling of Corollary 6, the two sound speeds; five controls that must fail |
| `verify.sh` | runs everything and counts the controls |
| `logs` | outputs of a complete run (31 December 2026), the source of the numbers in the paper |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
