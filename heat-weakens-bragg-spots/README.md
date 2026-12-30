# Heat weakens Bragg spots but does not broaden them: a proof for convex anharmonic quantum lattices

Paper: `heat-weakens-bragg-spots.pdf` (source `heat-weakens-bragg-spots.tex`), 30 December 2026.

**The statement is Debye's.** In 1913 Debye concluded, for harmonic forces, that the heat motion of the atoms lowers the intensity of X-ray interference spots but does not affect their sharpness; Moseley and Darwin had said it in words in July 1913. This paper gives a proof for a class of anharmonic quantum crystals, as a statement on the scattering function. No electromagnetic field and no coupling constant enter, and the size of the crystal is arbitrary.

**Model.** N = L^3 labelled atoms attached to the sites of a cubic lattice; neighbours are coupled by potentials V of the difference of their displacements, with V'' >= s_- > 0.

**Results.**
1. Periodic block: the intensity near a reflection is |c|^2 times the intensity of the motionless block, plus at most (A/(16L) + O(L^-2)) N^2, for all temperatures up to any given T_1 and with an explicit constant A. The diffuse light per atom is at most A/e(kappa), which is of order 1/kappa^2 near the spot. Quartic potentials are allowed.
2. c is not zero if |Q| sigma(T) < pi/2, sigma being a harmonic bound for the displacement. Beyond this a reflection may be absent (c = 0), but it is not broadened. That |c| decreases when the temperature rises is not proved.
3. Block in a rigid frame: the same with an error C L^(-1/2); c has a limit for L -> infinity. Here V must be even with s_- <= V'' <= s_+, which excludes cubic and quartic potentials.
4. One and two dimensions at positive temperature: the intensity is o(N^2). In two dimensions this does not mean broad spots.
5. Appendix: the spots from non-relativistic quantum electrodynamics with an ultraviolet cutoff, in the joint limit alpha -> 0, N -> infinity, N <= alpha^(-gamma), gamma < 3/8.

**Limits.**
- The model is a crystal by construction and cannot melt. Why crystals exist is not touched.
- Only waves that are scattered once are counted. Thick crystals (absorption, extinction), mosaic structure and strain, which determine the spots of real crystals, are not treated.
- The constant A is far too large; the rate L^(-1/2) is not sharp.
- The appendix is a limit theorem. Its constants are not computed, and at alpha = 1/137 it says nothing, not even for a single atom.

**Earlier work.** Debye 1913, Waller 1923, Ott 1935 and others for harmonic forces; Mermin 1968 for two dimensions; Brascamp, Lieb and Lebowitz 1975 and Bricmont, Fontaine, Lebowitz and Spencer 1981 for classical anharmonic lattices with one component: bounded displacements in three dimensions, and bounds for their correlations from both sides. For one component in classical mechanics and s_- <= V'' <= s_+ the shape of the spot follows from known bounds of Naddaf and Spencer 1997 and Delmotte and Deuschel 2005. Details, with a note on what was read of each source, are in Section 1.6 of the paper.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing here is verified in a proof assistant. The appendix uses lemmas of the companion paper [compton-effect](https://github.com/arhancanli/physics-papers/tree/main/compton-effect).

Other companion papers: [recoil-free-line](https://github.com/arhancanli/physics-papers/tree/main/recoil-free-line), [crystal-order-with-defects](https://github.com/arhancanli/physics-papers/tree/main/crystal-order-with-defects).

## How to run the programs (this does not verify the proofs)

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # compares the stored logs with the numbers in the paper (seconds)
    sh programs/verify.sh python3          # runs everything again (about fifteen minutes, up to 150 MB)

The last line must be `RESULT ALL PASSED`. Three controls must fail inside the script: the closed inequality with a factor 1/2, outputs in which the hot and the cold crystal are exchanged, and a table in which chain and cube are exchanged. If one of them passes, the script reports an error. The programs refuse to start on a busy computer (load of 48 or more, or less than 40 per cent free memory on macOS); see `guard.py`. `run_all.sh` then waits and starts the program again.

| file | content |
|---|---|
| `programs/a1_monte_carlo.py` | hybrid Monte Carlo of the periodic anharmonic quantum block: height, width, diffuse foot, closed inequality |
| `programs/a2_ring.py` | ring of three atoms, exact diagonalisation: closed inequality, lower bounds |
| `programs/a3_harmonic.py` | harmonic blocks in three, two and one dimensions, exact sums |
| `programs/a4_clamped.py` | block in a rigid frame: spread of the mean amplitude; two shifted blocks with the same noise |
| `programs/a5_single_atom.py` | one atom in the frame: its mean amplitude can be negative |
| `programs/b1_field.py` | lemmas of the appendix, one with a control that must grow; the bound at alpha = 1/137 |
| `programs/figure.py` | draws `figure.pdf` from the logs |
| `programs/run_all.sh`, `check.py`, `verify.sh` | all runs, comparison with the paper, controls |
| `programs/logs` | stored outputs |

The programs a1 and a2 share no code. All numbers are ordinary floating point numbers. They are tests; the proofs do not use them.

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
