# An inequality for the mean conductance of coherent magnetic multilayers with equal or random spacers

Paper: `mean-conductance-multilayers.pdf` (source `mean-conductance-multilayers.tex`), version 2, 30 December 2026. Version 2 adds a proof in Lean 4 of a part of the results (folder `lean`, Section 7 of the paper); theorems, proofs, programs and numbers are those of version 1.

**The question.** A stack of thin magnetic layers separated by a normal metal usually conducts better when all layers are magnetised in the same direction than when the directions alternate (giant magnetoresistance). The usual argument adds resistances for each spin. Electrons that stay coherent through the whole stack do not add resistances. Does the order survive?

**The results**, for the mean Landauer conductance, layers of the same make, collinear magnetisations, no spin flips:
- Equal spacers, one common phase averaged, layers with mirror symmetry: closed formulas for the parallel and the alternating state for every number N >= 2 of layers. Parallel is strictly better if a and b differ; for large N the difference per channel tends to |a - b|, where a, b are the moduli of the reflection amplitude of a layer for the two spins.
- Independent random spacer phases, or complete mixing of M channels without time reversal: for even N the parallel state is the best of all collinear states, and the antiparallel conductance is at most twice the geometric mean of the two spin conductances of the parallel state.
- Three dimensions, no roughness, thick enough spacers: the order holds for the given stack without an average over phases (the sum over the transverse momenta replaces it), for equal spacers and layers with mirror symmetry (every N >= 2) and for generic thicknesses (N = 3 and even N).
- Three fixed layers with mirror symmetry, common phase averaged: the order holds for every deviation of the two spacer thicknesses. For four and more layers this is proved only for very small or (even N) nearly uniform deviations.

**Where the order is reversed.** One fixed phase; thin spacers; tuned unequal spacers (N = 5, 6, 8); odd N with random layers; three layers with two mixed channels; magnets with opposite spin asymmetry.

**What it does not say.**
- Nothing about the conductance of one sample with one channel, and nothing about current in the plane of the layers.
- Partial mixing by rough interfaces, spin flips, real band structure and inelastic scattering are not covered. There is no explicit value for "thick enough".
- After the average over the phase, two fixed layers are exactly the resistor model; coherence matters from three layers on.
- The estimates for Co/Cu and Fe/Cr have the size of the measured values (about 100 per cent), but the resistor model comes close too. This is no evidence that the films are coherent.

**Earlier work.** The positive weights behind the second result are those of K. Frahm (Phys. Rev. Lett. 74, 4706, 1995). Closed averages for N equal joints are announced in the abstract of R. S. Langley (J. Acoust. Soc. Am. 100, 304, 1996; formulas not read); the formula for like layers is therefore counted as known. The exponential growth with random thicknesses was found by J. Mathon (1996, 1997). Read in the relevant parts were Frahm, Wang and Wolfs (arXiv:2610.27532) and the review of Bass; all other works, among them Bauer (1992) and Mathon (1996, 1997), are cited from abstracts, excerpts or secondary sources. We found no earlier comparison of this kind (searches of 30 December 2026).

**Checked in Lean 4** (folder `lean`, with a README of its own):
- Theorem 1 completely: both closed formulas, the formula for the difference, the strict inequality, the limits for many layers.
- Theorem 2 for one channel, with fixed or with independent random layers, and Proposition 5 (three layers).
- Theorem 3, (a) and (b): three dimensions, thick spacers, no average.

**Not checked in Lean:** Theorem 2 and Proposition 4 for two or more channels; Propositions 6 and 7; the examples of Section 5 with reversed order (the Lean folder has two simpler ones); all numbers for real materials.

**Status.** The proofs, the programs, the Lean files and the text were made by AI systems; no human specialist has checked them.

## How to run the programs (this does not verify the parts proved by hand)

    sh programs/verify.sh python3 OUTFOLDER      # about 3 minutes, below 600 MB; mpmath, numpy and scipy are needed

The last line must be `RESULT ALL PASSED`. Four controls inside the script must be refused: a wrong sign in the formula for alternating layers, a box that is too large in the certificate for three layers, equal spacers in the example with tuned spacers, a wrong weight in the expansion.

| file in `programs` | content |
|---|---|
| `exact.py` | rational arithmetic: closed forms, gap, certificate for three layers, examples (3) and (4) with reversed order |
| `expansion.py` | expansion for random phases with 25 digits; two further examples |
| `simulate.py` | tests by simulation: random matrices, three-dimensional stacks without an average, fluctuating thicknesses |
| `materials.py` | estimates for Co/Cu and Fe/Cr (Table 1, Figure 1) and the example after Proposition 7 |
| `verify.sh` | runs everything, with controls |
| `logs` | outputs of a complete run |

The Lean files are independent of these programs; `lean/README.md` says how to compile them.

Licence: CC BY 4.0 (see `LICENSE`) for everything except `lean`; the Lean files: Apache 2.0 (see `lean/LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
