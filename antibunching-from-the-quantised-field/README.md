# Antibunching and the Mollow spectrum of a laser-driven atom from the quantised field, in the limit of small coupling

Paper: `antibunching-from-the-quantised-field.pdf` (source `antibunching-from-the-quantised-field.tex`), 30 December 2026.

An atom that is driven by a laser must be excited again before it can send out the next photon. So its photons avoid each other in time, which no classical light wave does, and its spectrum has three lines (Mollow 1969). This paper derives both from non-relativistic quantum electrodynamics for an atom with Coulomb forces and continuous spectrum, with bounds for the error.

**Limits first.**
- These are limit theorems for alpha -> 0. The constants are not computed. At alpha = 1/137 the theorems say nothing.
- The laser is a coherent pulse of fixed polarisation with a strength of the order of the line width, tuned to the first excited level within a few line widths. A second laser photon must not lead to a further level or to a threshold (this excludes the harmonic oscillator). Times are of order alpha^(-3), the order of the life time.
- The electrons have no spin-orbit and no magnetic interaction, the nucleus is fixed, photons are cut off at atomic energies.
- In this model hydrogen satisfies all assumptions. Helium in its ground state does not. The sodium transition of the experiment of 1977 is not covered, because electron spin and nuclear spin are missing.
- The detector does not look into the directions of the laser and is blind to soft photons (colour filter).

**Results.**
1. Theorem 1: the wave function of atom and field, up to an error C alpha^(3/4) in norm.
2. Theorem 2: let p_n be the probability of n counts in a window of length delta alpha^(-3) during which the upper level is occupied with a probability of at least rho_* > 0. Then 2 p_2 p_0 / p_1^2 <= C (delta^2 + alpha^(3/2)/delta^2) for C alpha^(3/2) <= delta <= delta_0; C depends on rho_*. This is small for alpha^(3/4) << delta << 1. Every mixture of coherent states has at least 1 (criterion of Klyshko).
3. Theorem 3, for the dipole coupling only: the mean of n(n-1) divided by the square of the mean of n, where n is the number of counts, with an error relative to the signal. It is small for all windows that contain many optical periods and are short against the life time.
4. Corollary 4: the dependence on the delay between two counts; for a laser exactly at resonance and late times it is the known formula of Carmichael and Walls.
5. Theorem 5: the spectrum, for a count that is truncated at log(1/alpha) photons, up to C alpha^(3/4) log(1/alpha); for long resonant pulses it is Mollow's.

**What was known.** The formulas are from 1969 to 1977. For model atoms with finitely many levels the limit without error bounds follows from the extended weak coupling limit of Derezinski and De Roeck (2008) and from Derezinski, De Roeck and Maes (2008). New, as far as our search of 26 and 30 December 2026 shows, are the atom with its continuum, the error bounds, and windows that shrink with the coupling. Section 1.8 of the paper says what was read of each source.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing here is verified in a proof assistant.

## How to run the programs (this does not verify the proofs)

Quick check for readers: compares the stored logs with the numbers in the paper (a few seconds, no packages needed).

    sh programs/verify.sh python3 logs

Full run: runs all programs again (about two minutes on a free computer, up to 100 MB of memory; the folder itself has 0.5 MB). The programs start Python with `-I`, which does not see packages that were installed for one user only; therefore the virtual environment.

    python3 -m venv env && . env/bin/activate
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3

The last line must be `RESULT ALL PASSED`. Five controls must fail inside the script: a harmonic oscillator in place of the atom (in three programs), for which there is no antibunching; the mirrored spectrum; the spectrum for a wrong Rabi frequency. If one of them passes, the script reports an error. The programs refuse to start on a busy computer (load of 48 or more, or less than 40 per cent free memory on macOS); see `guard.py`. `run_all.sh` then waits and starts the program again.

| file | content |
|---|---|
| `programs/windows.py` | counts in short windows, first program: three levels, no rotating-wave approximation; control: oscillator |
| `programs/windows_second.py` | the same question, written separately by another AI system: two levels, 160 modes; control: oscillator |
| `programs/spectrum.py` | spectrum for a detuned laser, sign of the frequency; level shift in two gauges |
| `programs/spectrum_second.py` | Mollow's three lines, up to three photons, written separately |
| `programs/formulas.py` | the limit formulas against the matrix of the Bloch equation; oscillator |
| `programs/figure.py` | draws `figure.pdf` from the logs |
| `programs/run_all.sh`, `check.py`, `verify.sh` | all runs, comparison with the paper, controls |
| `programs/logs` | stored outputs |

The two spectrum programs use a field with constant coupling; they test the formulas, not the approximation. All numbers are ordinary floating point numbers. The proofs do not use them.

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
