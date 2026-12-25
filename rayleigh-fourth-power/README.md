# Rayleigh's fourth-power law for atoms and molecules with a non-degenerate ground state, weakly coupled to the quantised radiation field

Paper: `rayleigh-fourth-power.pdf` (source `rayleigh-fourth-power.tex`), 25 December 2026.

**Result.** For atoms and molecules with N electrons (Coulomb forces, fixed nuclei) coupled to the quantised radiation field (Pauli-Fierz Hamiltonian, fixed ultraviolet cutoff, no infrared cutoff):
1. If the ground state of the electrons (at fixed total spin and spin component) is not degenerate and the coupling is weak enough, light of long wavelength is scattered with the cross-section (8 pi/3) (omega/c)^4 (static polarisability)^2, up to a relative error O(alpha) + O(omega^2) that is uniform in both variables.
2. At every coupling, for every ground state below the ionisation threshold, degenerate or not, and also with the magnetic coupling of the spin, the frequency-independent Thomson scattering of free electrons is cancelled: the cross-section tends to zero with the frequency.
3. Under the assumption of 1, for fixed photon energies below ionisation and off resonance and in leading order as alpha tends to 0, the formula of Kramers and Heisenberg holds, with the shifted (Raman) lines, up to times alpha^(-b), b < 3/2.

**Limits.**
- The size of the admissible coupling in 1 and 3 is not computed. The value alpha = 1/137 is covered by 2 only.
- That the ground state is not degenerate is a theorem for one electron and for two electrons with total spin zero, and an assumption in all other cases.
- It is not proved that the cross-section divided by omega^4 has a limit as omega tends to 0 at fixed alpha.
- The magnetic coupling of the spin is left out in 1 and 3. For atoms with a magnetic moment the law ends at very low frequency (by an estimate, below about 100 GHz at most).
- One atom or molecule, not air. The colour of the sky also needs many molecules with fluctuating density, the spectrum of the Sun and the eye.
- The Nobel Prize of 1904 was awarded for the densities of gases and the discovery of argon, not for this law.

**Earlier work.** For an electron bound by a harmonic force the model is exactly solvable (Arai 1983) and the law can be read off at every coupling (Sonoda 2022). For a free electron see Arai 1983. The expansion of scattering amplitudes in powers of alpha for fixed photon packets is due to Bach, Froehlich and Pizzo (2007), the representation of the one-photon scattering matrix by the resolvent to Hasler (2021), the method of the infrared cutoff proportional to the energy to Froehlich, Griesemer and Sigal (2008). Asymptotic completeness below ionisation was announced on 18 December 2026 by Fuda and Sasaki. Details are in Section 1.4 of the paper.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing here is verified in a proof assistant.

## How to run the programs (this does not verify the proofs)

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # compares the stored logs with the numbers in the paper (seconds)
    sh programs/verify.sh python3          # runs everything again (about two minutes, at most 400 MB)

The last line must be `RESULT ALL PASSED`. Two controls must fail inside the script: the comparison with the exponent 2 instead of 4, and outputs in which the good and the bad infrared coupling are exchanged. If one of them passes, the script reports an error. The programs refuse to start on a busy computer (load of 48 or more, or less than 40 per cent free memory on macOS); see `guard.py`.

| file | content |
|---|---|
| `programs/a1_atom.py` | one-dimensional atom with two electrons, levels and dipole matrix for a2 |
| `programs/a2_dressed.py` | gap and response bound with a decreasing infrared cutoff, dressed polarisability |
| `programs/a3_raman.py` | motion of a photon packet in time: elastic and shifted line (model I) |
| `programs/b1_scales.py` | response bound over 16 scales, with a control; constants of the kernel |
| `programs/b2_oscillator.py` | oscillator, exact cross-section at every coupling, compared with normal modes |
| `programs/b3_anharmonic.py` | anharmonic atom in a quantised field: exponent and dressed polarisability |
| `programs/b4_sum_rule.py` | cancellation of the Thomson term for two electrons; hydrogen; colours |
| `programs/b5_molecule.py` | molecule with one vibration: positions and strengths of the lines (model II) |
| `programs/figure.py` | draws `figure.pdf` |
| `programs/run_all.sh`, `check.py`, `verify.sh` | all runs, comparison with the paper, controls |
| `programs/logs` | stored outputs |

The programs b1 to b5 were written separately from a1 to a3. All numbers are ordinary floating point numbers for model atoms. They are tests; the proofs do not use them.

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
