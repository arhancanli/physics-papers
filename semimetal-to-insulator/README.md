# Repulsion turns the semimetal of the honeycomb Hubbard model into an insulator: zero conductivity at strong coupling

Paper: `semimetal-to-insulator.pdf` (source `semimetal-to-insulator.tex`), 30 December 2026.

**The question.** Can the repulsion between electrons alone turn a conductor into an insulator? Mott argued in 1949 that it can. We look at one model with one parameter: electrons on the honeycomb lattice (the lattice of graphene), one electron per site on average, hopping t between neighbours, repulsion U between two electrons on the same site.

**The result.** The conductivity at zero temperature, defined by the Kubo formula for the infinite system (limits in the order volume, temperature, frequency), is
- exactly (pi/2) e^2/h for small U. This is a theorem of Giuliani, Mastropietro and Porta (2011/12), quoted here;
- exactly 0 for U > 6 (1 + sqrt 2) t = 14.49 t. This is proved here, for the same lattice, the same current, the same formula and the same order of limits.

For large U, at zero temperature and in linear response, no light is absorbed below the frequency 2 D(U), where D(U)^2 = (U/2 - 3t)^2 - 18 t^2: 3.0 t at U = 15 t, 11.1 t at U = 20 t. At positive temperature the weight at low frequency is exponentially small in the inverse temperature.

**What it does not say.**
- The conductor is a semimetal, as in graphene, not a metal with a Fermi line.
- Nothing is shown about the transition: not where it is, not how many there are. Simulations see one near U = 3.8 t, so the proved threshold is about four times too large.
- Strong attraction is not covered; the method gives nothing there.
- At positive temperature the direct conductivity itself is not bounded, only the weight in a window of frequencies.
- Near the threshold the bounds are poor: at U = 15 t they are useful only for lattices of several hundred cells across. The infinite system is not affected by this.

**What is new and what is not.** The gap for added charge at large U, on every graph and with the threshold used here, is due to T. Grover (12 December 2026), who also shows that the ground-state energy hardly reacts to a twist of the boundary, in substance Kohn's criterion for an insulator. The selection rule that the current changes the pseudospin by one is known (Kaneko, Shirakawa, Sorella, Yunoki 2018). New is a bound on the current correlations at large U that is uniform in the volume and, at low temperature, in the temperature, and with it the exact zero of the conductivity of the infinite system. The method is Grover's, applied to two open curves. We found no earlier proof of this; where we searched is written in Section 1.5 of the paper. HAL and OpenAlex were not searched.

**How it is proved.** A pseudospin rotation turns the correlation of two currents into the correlation of two operators that add and remove a pair of electrons. The two added electrons are followed through space and imaginary time as two curves; everything else sums up to a partition function that cancels. The curves pay U/2 per unit of time, so the correlations decay exponentially, whatever the spins do. The part of the Kubo formula that is a response to a constant vector potential is moved by gauge invariance to two distant cuts of the torus, where it is exponentially small.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing is verified in a proof assistant.

## How to run the programs (this does not verify the proofs, which are done by hand)

    bash programs/verify.sh python3 OUTFOLDER

A few minutes, one thread, about 300 MB; numpy, scipy and python-flint are needed. The last line must be `RESULT ALL PASSED`.

| file in `programs` | content |
|---|---|
| `constants.py` | the numbers of Table 1 (ball arithmetic) |
| `spectra.py` | exact diagonalisation up to 10 sites: where absorption begins, five controls outside the theorem that must fall below the gap, correlations at positive temperature, normalisation with free electrons |
| `curves.py` | the proof of Lemma 3.1 step by step (written separately): all histories on three small graphs in exact integers, random tests of the inequalities, doped controls |
| `response.py` | the two cuts of Section 4 and the bounds of Sections 4 and 5 on the honeycomb torus with 8 sites and on the ring of 6 sites |
| `verify.sh` | runs everything and checks the controls |
| `logs` | outputs of a complete run (30 December 2026) |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
