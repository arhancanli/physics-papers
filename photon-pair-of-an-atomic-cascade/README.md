# The photon pair of an atomic cascade, derived from an atom with Coulomb forces and the quantised field

Paper: `photon-pair-of-an-atomic-cascade.pdf` (source `photon-pair-of-an-atomic-cascade.tex`), 30 December 2026.

An excited atom that returns to its ground state in two steps emits two photons, and their polarisations are entangled. With such pairs Bell's inequality was tested in 1972 and in 1981/82. The paper derives the polarisation state of the pair from the Hamiltonian of electrons and quantised light, for weak coupling.

**This is a limit theorem.** The fine-structure constant alpha tends to zero, the constants in the error bounds are not computed, and nothing is proved at alpha = 1/137.

**Put in by hand:** the excited state at the start (with unpolarised spins in the hydrogen model with spin); in the hydrogen model with spin also the spin-orbit term (size alpha^2, smooth at the nucleus) and the hyperfine term (size alpha^3). The nucleus is fixed, photons are cut off at atomic energies.

**A violation of a Bell inequality** is meant for detected pairs, under the assumption of fair sampling. The detection loophole stays open: the partner of a detected photon is caught with a probability of at most 1/2 in this geometry. Nothing is said about space-like separation.

**Results** (in the limit alpha to 0; chi is the half opening angle of two opposite cones).
1. Hydrogen model with electron spin, 3s to 2p to 1s, small cones: the largest CHSH value is 2 sqrt(34)/5 = 2.332 for the pairs through 2p_3/2 and 2 sqrt(58)/7 = 2.176 for both fine-structure lines and all delays. With the spin of the proton: 2.318 and 2.098. Through 2p_1/2 there is no violation (2, with proton spin 1.740). Both photons need phase plates (circular or elliptical analysers), also the one with 121.6 nm; with linear polarisers there is no violation if all delays are counted together.
2. Levels with angular momenta 0, 1, 0: the visibility is the function F_1(chi) of Horne (1970) and Freedman (1972), and the CHSH value 2 sqrt2 F_1(chi) is above 2 for chi < 72.1 degrees, with an ideal lens before the polariser. All hypotheses are proved for hydrogen without spin; for calcium and helium the scheme of the levels is assumed.
3. The delay between the photons is exponential with the width of the middle level.
4. For every level of every atom below the ionisation threshold the state is, up to C alpha^(3/2) (1 + alpha^3 t) in norm and for t up to alpha^(-3-1/n), an explicit cascade in which the atom only emits.

**What is old.** The formulas for the polarisation are standard algebra of angular momentum. The evolution in 4 was written by Spohn (2004) without proof or error bound; for model atoms with finitely many levels the limit without error bound follows from a theorem of Derezinski and De Roeck (2008). The remark on local models without fair sampling is a theorem of Massar and Pironio (2003). Fry (1973) gave a general formula for two linear polarisers, with tables for many angular momenta and nuclear spins; the correlation of the linear polarisations through one fine-structure line should be a case of it. Radtke, Surzhykov and Fritzsche (2008) computed entanglement and Bell correlations for the two-photon transitions 2s to 1s and 3d to 1s of hydrogen; we could read only their abstracts. New, as far as our limited search up to 26 and 30 December 2026 shows, is the derivation from the atom itself with an error bound, and the statement for the hydrogen cascade.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing here is verified in a proof assistant. Section 1.8 of the paper says what was read of each source.

Companion papers: [antibunching-from-the-quantised-field](https://github.com/arhancanli/physics-papers/tree/main/antibunching-from-the-quantised-field), [zeeman-and-hanle-light](https://github.com/arhancanli/physics-papers/tree/main/zeeman-and-hanle-light).

## How to run the programs (this does not verify the proofs)

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # compares the stored logs with the numbers in the paper (seconds)
    sh programs/verify.sh python3          # runs everything again (about two minutes, up to 100 MB)

The last line must be `RESULT ALL PASSED`. Three controls must fail inside the script: the CHSH values computed without the circular correlation, outputs in which the lines 2p_3/2 and 2p_1/2 are exchanged, and the model atom without the splitting or the shifts of its levels. If one of them passes, the script reports an error. The programs refuse to start on a busy computer (load of 48 or more, or less than 40 per cent free memory on macOS); see `guard.py`. `run_all.sh` then waits and starts the program again.

| file | content |
|---|---|
| `programs/a1_angles.py` | visibility against the opening angle: sums over both cones, closed form, identity with F_1, polariser without lens |
| `programs/a2_spin.py` | hydrogen with electron and proton spin: 12 x 12 matrices, largest CHSH values, limits, beats, efficiency of the partner |
| `programs/a3_atom.py` | model atom with field modes: Schroedinger equation against the cascade that only emits, order of the error |
| `programs/a4_pair.py` | function of the pair, colour windows, filter for one fine-structure line on either photon |
| `programs/figure.py` | draws `figure.pdf` (formulas) |
| `programs/run_all.sh`, `check.py`, `verify.sh` | all runs, comparison with the paper, controls |
| `programs/logs` | stored outputs |

All numbers are ordinary floating point numbers. They are tests; the proofs do not use them.

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
