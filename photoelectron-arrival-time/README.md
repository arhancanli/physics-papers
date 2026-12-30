# The mean arrival time of a photoelectron: a proof of the Eisenbud-Wigner-Smith formula with the Coulomb logarithm, with explicit error bounds for one weak pulse on hydrogen

Paper: `photoelectron-arrival-time.pdf` (source `photoelectron-arrival-time.tex`), 30 December 2026.

A weak light pulse takes an electron out of an atom. A formula known in physics gives the mean time at which the electron crosses a distant sphere of radius R: the time of the pulse, plus R/k - (Q/k^3)(ln 2kR - 1), plus the energy derivative of the phase of the ionisation amplitude (the Eisenbud-Wigner-Smith delay), a few attoseconds. The paper proves this formula, with error bounds, in the situations listed under Results.

**This cannot be measured in practice.** The results are theorems on the Schroedinger equation with a classical pulse in the dipole approximation, and the arrival is defined by the probability outside the sphere, not by the clicks of a detector. At 10 cm the flight lasts 26 ns, and the energy distribution of the electrons would have to be known to about 4 parts in 10^11 for one attosecond. Relativity alone, which is left out, changes the flight time by far more than the delay.

**The formula is not new.** It is in Pazourek, Nagele and Burgdoerfer (Rev. Mod. Phys. 2015) and Serov, Derbov and Sergeeva (2013), for the Coulomb phase already in Clark (1979). The reading as half of a scattering process is in the review of 2015 as well, the origin of the phase in Elghazawy and Greene (2023). New, as far as an incomplete search up to 30 December 2026 shows, is the proof with error bounds.

**Results.**
1. Hydrogen, one pulse of 250 attoseconds at 54.4 eV, electrons that pass an energy filter from 24.5 to 57.1 eV, full equation, radius 1 cm to 1 m: the mean arrival time and the formula, averaged with the true energy distribution of the same electrons, differ by at most 0.0002 J + 0.015 J^2 (R/1 m) + 0.0001 attoseconds, J = intensity / (10^8 W/cm^2) up to 10. At 10^8 W/cm^2 this is below 0.002 at 10 cm and below 0.016 at 1 m; the phase term is 2.27 attoseconds at 40.8 eV. At 10^9 W/cm^2 and 1 m the bound (1.5) says nothing useful.
2. Hydrogen-like atoms, pulses of any shape with a spectrum above the threshold, first order in the light: the formula with the first correction in 1/R.
3. Atoms with N electrons, first order in the light, as long as only the lowest level of the ion can be reached (helium: photon energies 24.59 to 65.40 eV) and no bound state with the symmetry of the ionised wave lies at these energies (an assumption, also for helium). If the level of the ion is of S type, the phase term is half of the delay in the scattering of the electron on the ion. In results 2 and 3 the constants in the error terms are not computed.
4. The order of the limits: raw differences of mean arrival times give differences of delays only for pulses that are narrow in energy, but not too narrow for the distance.

**Not covered.** Streaking and RABBITT, which use a second light field, and so the experiments of attosecond physics; the shells 2s and 2p of neon; slow electrons and about 40 per cent of the one-photon electrons, which the energy filter of result 1 removes; strong pulses; relativity, the motion of the nucleus, the quantised light field.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing here is verified in a proof assistant. Section 1.8 of the paper says what was read of each source.

## How to run the programs (this does not verify the proofs)

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # compares the stored logs with the numbers in the paper (seconds)
    sh programs/verify.sh python3          # runs everything again (three to six minutes, up to 250 MB)

The last line must be `RESULT ALL PASSED`. Four controls must fail inside the script: the phase term left out, the Coulomb logarithm left out, a smaller constant in the main inequality, and the wrong sign of one term in the identity (4.4). If one of them passes, the script reports an error. The programs refuse to start on a busy computer (load of 48 or more, or less than 40 per cent free memory on macOS); see `guard.py`. `run_all.sh` then waits and starts the program again.

| file | content |
|---|---|
| `programs/a3_constants.py` | **part of the proof of Theorem 1**: all constants and tails in ball arithmetic (python-flint), and the final inequality for all intensities and radii |
| `programs/a4_constants_second.py` | the same constants, coded a second time with ordinary quadrature |
| `programs/a1_formulas.py` | table of delays, closed formulas, numbers of the introduction |
| `programs/a2_packet.py` | wave packets of one electron in time against the formula |
| `programs/a5_identity.py` | the identity (4.4) |
| `programs/a6_full_equation.py` | the full equation for the pulse of Theorem 1, without perturbation theory |
| `programs/a7_two_electrons.py` | half scattering with two correlated electrons, in a model with s waves |
| `programs/figure.py` | draws `figure.pdf` |
| `programs/run_all.sh`, `check.py`, `verify.sh`, `guard.py` | all runs, comparison with the paper, controls |
| `programs/logs` | stored outputs |

Only `a3_constants.py` is used in a proof. The other programs are tests in floating point arithmetic, and passing them does not verify the proofs.

Companion paper: [photoelectric-n-electrons](https://github.com/arhancanli/physics-papers/tree/main/photoelectric-n-electrons) (probability of ionisation in the quantised field).

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
