# The Compton effect for atoms with N electrons in non-relativistic quantum electrodynamics, in the limit of a small fine-structure constant

Paper: `compton-effect.pdf` (source `compton-effect.tex`), 30 December 2026.

**Result.** One atom with one fixed nucleus and N electrons (Coulomb forces, spin), coupled to the quantised radiation field (Pauli-Fierz Hamiltonian), is hit by one photon whose wavelength is comparable with the size of the atom. As the fine-structure constant alpha tends to zero, in an explicit window of time and with error bounds:
1. The scattered light is produced by the term of the Hamiltonian that is quadratic in the vector potential; everything else, absorption included, has an amplitude smaller by almost alpha^(1/4).
2. The double differential cross-section is r_0^2 |P(n')e|^2 S(Q,E), S being the dynamic structure factor of the atom. The unshifted line, the Raman lines and the shifted line occur side by side.
3. For large momentum transfer the shifted line has the shape of the Compton profile, with an error of order 1/|Q| and an explicit constant. In the joint limit alpha -> 0, wavelength lambda -> 0 with lambda >= const alpha^gamma a_0 and gamma < 1/9 (a_0 the Bohr radius), the shift is Compton's (h/mc)(1 - cos theta).
4. If, moreover, the duration 1/eps of the light pulse and the time t of observation, in atomic units of time, are small compared with a_0/lambda (1/eps + t = o(K) in the notation of the paper): among the events with a photon scattered by an angle theta >= theta_0 the probability that one electron carries the momentum lost by the light, up to the momentum that it had in the atom, tends to one.
5. For a free electron, dressed by its field and with an infrared cutoff: the amplitude with both delta functions of energy and momentum, with an error bound.

**Limits.**
- All statements concern the limit alpha -> 0 for a fixed atom. The value alpha = 1/137 is not covered; the constants are not computed.
- Absorption is an error term only in that limit. At alpha = 1/137 and 17.4 keV, the X-rays used by Compton, it is 0.1 per cent of the Thomson cross-section for hydrogen, but for carbon it is larger than the scattering (2.9 times Thomson by the leading formula, 1.8 times by the full formula for the innermost shell).
- The electrons are not relativistic: no Klein-Nishina formula (6 to 12 per cent at 17.4 keV between 90 and 180 degrees), no photon energies near mc^2.
- One atom, not graphite or another solid; no molecules.
- Finite times, and a beam whose energy width does not shrink too fast.
- The shift of the wavelength and the cross-section can also be obtained with a classical light wave (Schroedinger 1927, Klein and Nishina 1929). What goes beyond this is statement 4, the correlation of one scattered quantum with one recoil electron. The field is quantised in the Hamiltonian from the beginning; nothing here proves that light is quantised.

**Earlier work.** The formulas are those of Compton, Debye, Wentzel, Waller, Hartree, DuMond, Bethe, Bloch, Platzman, Tzoar and Eisenberger. For the free electron Chen, Froehlich and Pizzo (arXiv:0709.2493, p. 27) remark that their scattering matrix, without infrared cutoff, yields the leading amplitudes of Compton scattering rigorously; asymptotic completeness with an infrared cutoff is due to Froehlich, Griesemer and Schlein (2004). Details are in Section 1.4 of the paper.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing here is verified in a proof assistant.

Companion papers with the same Hamiltonian and long waves: [photoelectric-n-electrons](https://github.com/arhancanli/physics-papers/tree/main/photoelectric-n-electrons), [rayleigh-fourth-power](https://github.com/arhancanli/physics-papers/tree/main/rayleigh-fourth-power).

## How to run the programs (this does not verify the proofs)

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # compares the stored logs with the numbers in the paper (seconds)
    sh programs/verify.sh python3          # runs everything again (about five minutes, up to 160 MB)

The last line must be `RESULT ALL PASSED`. Two controls must fail inside the script: the comparison with twice the recoil energy, and outputs in which the runs with and without the term p.A are exchanged. If one of them passes, the script reports an error. The programs refuse to start on a busy computer (load of 48 or more, or less than 40 per cent free memory on macOS); see `guard.py`. `run_all.sh` then waits and starts the program again. A program stops itself if it needs more than 300 MB.

| file | content |
|---|---|
| `programs/a1_one_electron.py` | one electron in one dimension with a quantised field: exact motion against the vertex state |
| `programs/a2_hydrogen_sum.py` | hydrogen, closed formula: total weight, mean energy, distance to the Compton profile |
| `programs/a3_partial_waves.py` | hydrogen by partial waves; decrease of the photoelectric term; kinematics of a free electron |
| `programs/a4_vertex_state.py` | size of absorption; norm of the vertex state for growing photon energy |
| `programs/b1_hydrogen_profile.py` | hydrogen: distance of the distribution functions, position of the maximum, formula without spectral data |
| `programs/b2_two_electrons.py` | two electrons in one dimension: profile, exact motion with the quantised field, recoil electron |
| `programs/b3_fast_electron.py` | bound for the force on a fast electron (Section 10) |
| `programs/figure.py` | draws `figure.pdf` |
| `programs/run_all.sh`, `check.py`, `verify.sh` | all runs, comparison with the paper, controls |
| `programs/logs` | stored outputs |

The programs b1 to b3 were written separately from a1 to a4. All numbers are ordinary floating point numbers for models. They are tests; the proofs do not use them.

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
