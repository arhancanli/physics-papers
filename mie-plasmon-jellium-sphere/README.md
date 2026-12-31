# The plasmon of a jellium sphere: for many electrons the exact ground state absorbs light at the plasma frequency divided by the square root of three

Paper: `mie-plasmon-jellium-sphere.pdf` (source `mie-plasmon-jellium-sphere.tex`), 31 December 2026.

**The question.** Why does a small metal ball swallow light of one colour? Mie explained it in 1908 with Maxwell's equations: all electrons swing together, at the plasma frequency w_p divided by the square root of 3. Does this follow from the Schrödinger equation of all the electrons, which repel each other and spill over the edge of the ball?

**The result**, for the jellium model: N electrons with their full Coulomb repulsion in a ball of uniform positive charge N, true ground state, every N, every density:
- *One frequency.* Averaged over the three axes, at most the fraction 3 n/eta^2 of the dipole oscillator strength lies at frequencies nu with |3 nu^2/w_p^2 - 1| >= eta. Here n is the fraction of the electrons outside the ball, and n <= C N^(-2/9) with an explicit C.
- *Shape.* The same for ellipsoids, with three frequencies. A rod has one low and one high frequency.
- *Polarisability.* For every N it is at least that of a perfect conductor of the same shape (for a non-degenerate ground state).
- *Strong pulses.* The mean displacement of the electrons is that of a driven oscillator, up to an error of order N^(-1/9) at each fixed time.

**What it does not say.**
- Not the red of gold: there are no ions and no d electrons. Jellium with the density of gold absorbs in the ultraviolet.
- Nothing about the width or the shape of the line, or about the true size of its shift.
- The bound is weak. It says something only from about N = 10^8 electrons (one fixed axis in a degenerate ground state: 2.4 * 10^9; light along a 4:1:1 rod: 3 * 10^15). At the density of sodium a ball with 10^8 electrons has a radius of 97 nm and the light a wavelength of 355 nm, so our assumption of a uniform light field (no retardation) is already poor there. The statement on pulses is one about the limit: in the example of the paper it is useful only from about N = 10^14.

**Whose work this rests on.** The mean of nu^2 is known (Bertsch and Ekardt 1985; Bertsch, Guet and Hagino 2003). The polarisability R^3/(1-n) is a known estimate from sum rules (see Raduta, Budaca and Raduta 2009); here it is a lower bound for the exact ground state. In a purely harmonic well the electrons move as one (Kohn; Brey, Johnson and Halperin; Dobson). For the bulk there are stronger recent results: Misaki (26 December 2026, charged bosons) and Matuzas (28 December 2026, electrons), both at high density, and conditional results of Cintio and Morchio (2008). New here, as far as our searches go, are the finite ball and ellipsoid with explicit bounds, and the pulses. Details are in Section 2 of the paper; HAL and OpenAlex were not searched.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. Nothing is verified in a proof assistant.

## How to run the programs (this does not verify the proofs, which are in the paper)

    bash programs/verify.sh python3 OUTFOLDER

About a minute, one thread, below 280 MB; numpy and scipy are needed. The last line must be `RESULT ALL PASSED`. All numbers are floating point.

| file in `programs` | content |
|---|---|
| `steps.py` | constants, the numbers of Section 2, Lemmas 3.1 to 3.3 at many configurations; three controls that must fail |
| `sums.py` | the three sum rules of Theorem 1 for one electron in the ball and for two electrons that repel each other on a line; three controls that must fail |
| `pulse.py` | Theorem 2 for two electrons on a line, kicked and driven; two controls that must fail |
| `common.py` | memory limit, tests and controls |
| `verify.sh` | runs everything and counts the controls |
| `logs` | outputs of a complete run (31 December 2026), the source of the numbers in the paper |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
