# One atom and one photon in a closed perfect cavity: the Jaynes-Cummings model from the quantised field, in the limit of small coupling

Paper: `jaynes-cummings-from-the-quantised-field.pdf` (source `jaynes-cummings-from-the-quantised-field.tex`), 30 December 2026.

An excited atom between mirrors can give its photon to the cavity and take it back, again and again. The model of Jaynes and Cummings (1963) describes this with two levels of the atom, one mode of the light and only the resonant terms. This paper derives the model, with bounds for the error, from the quantum mechanics of electrons with Coulomb forces and of light.

**Limits first.**
- These are limit theorems for a small fine-structure constant alpha -> 0 at a cavity of fixed size, measured in wavelengths of the atom. The constants are not computed. At alpha = 1/137 the theorems say nothing.
- The cavity is closed and perfect, the nucleus is fixed, and the electrons are kept in a ball away from the walls. All levels of the atom and all modes of the cavity are present, but the modes are damped by a fixed cutoff at a few Rydberg.
- No existing experiment is covered, in particular not the experiments of Paris with Rydberg atoms. Leaking mirrors, and with them Purcell's rate of enhanced emission, are not treated.
- "For all times" holds with the exact splitting of two eigenvalues of the full model as the frequency. This number is not computed; a formula with matrix elements of the atom gives it up to a relative error C alpha^3.

**Results** (g = alpha^(3/2), g v = coupling of the atom to the resonant mode).
1. Theorem 1, one excitation near resonance: the atom gives the photon to the cavity and takes it back, without damping (a Rabi oscillation). With the exact splitting the error in the probability is C alpha^3 for all times. If the mode has exactly the frequency of the atom, the value 2 g v of Jaynes and Cummings itself is good, but only for much fewer than alpha^(-3) periods, and with the usual dipole approximation of the coupling only for much fewer than alpha^(-2) periods. The resonance is shifted by an amount of order alpha^3, given by a formula that contains the Lamb-type shift by the modes of the cavity, the image forces of the walls and the light shift.
2. Theorem 2, at a distance delta from every resonance: an atom that starts excited in the empty cavity is found excited, without photon, at all times, up to a probability C alpha^3/delta^2.
3. Theorem 3, many photons, finite times: the error of the state is C (g sqrt(n) + g^2 n t) if a second photon neither ionises the excited atom nor meets another level. Hydrogen is not of this kind: there the second photon ionises, and the error is larger.
4. Corollaries: the law of the square roots, and collapse and revival for coherent light with m photons on average. At the first revival the probability reaches the height 0.2754 above 1/2, up to an error that vanishes if alpha -> 0 and 1 << m << 1/alpha; for hydrogen 1 << m << (alpha log(1/alpha))^(-1/2). At alpha = 1/137 the window for hydrogen is empty.

**What was known.** Physical derivations of the model without error bounds: Vukics, Griesser and Domokos (2014); heuristic steps from the Pauli-Fierz Hamiltonian to the Rabi model: Boscain, Mason, Panati and Sigalotti (2015). A bound of the same form as in Theorem 3, for the step from the Rabi model of a given two-level atom to the Jaynes-Cummings model: Burgarth, Facchi, Hillier and Ligabo (2024). Bounds uniform in time for finite-dimensional systems: Burgarth et al. (2021). The tools of the paper are standard. The statement, a bound that starts from the Coulomb atom with all these modes, appears to be new, as far as our search of 26 and 30 December 2026 shows. Section 1.9 of the paper says what was read of each source.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing here is verified in a proof assistant.

## How to run the programs (this does not verify the proofs)

Quick check for readers: compares the stored logs with the numbers in the paper (a few seconds, no packages needed).

    sh programs/verify.sh python3 logs

Full run: runs all programs again (20 seconds to two minutes, less than 200 MB of memory). The programs start Python with `-I`, which does not see packages that were installed for one user only; therefore the virtual environment.

    python3 -m venv env && . env/bin/activate
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3

The last line must be `RESULT ALL PASSED`. Five controls must fail inside the script: the frequency 2 g v in place of the exact splitting at late times; the resonance without the shift (in two programs); an oscillator with equidistant levels in place of the atom; a continuous photon number, for which there is no revival. If one of them passes, the script reports an error. The programs refuse to start on a busy computer (load of 48 or more, or less than 40 per cent free memory on macOS); see `guard.py`. `run_all.sh` then waits and starts the program again.

| file | content |
|---|---|
| `programs/toy.py` | first program: atom with 7 levels, 3 modes, no rotating-wave approximation: long times, place of the resonance, many photons; control: oscillator |
| `programs/toy_second.py` | second program, written separately: degenerate upper level with a dark state, random couplings without parity; detunings between the two theorems |
| `programs/formulas.py` | the revival formula against the sum over photon numbers; height and place of the first revival; numbers for hydrogen |
| `programs/revival.py` | collapse and revival in the first model, curves of the figure |
| `programs/figure.py` | draws `figure.pdf` from the logs |
| `programs/run_all.sh`, `check.py`, `verify.sh` | all runs, comparison with the paper, controls |
| `programs/logs` | stored outputs |

The models have finitely many levels and no continuous spectrum; the case in which a second photon ionises is not tested. All numbers are ordinary floating point numbers. The proofs do not use them.

Companion papers: [antibunching-from-the-quantised-field](https://github.com/arhancanli/physics-papers/tree/main/antibunching-from-the-quantised-field) (an atom driven by a laser), [zeeman-and-hanle-light](https://github.com/arhancanli/physics-papers/tree/main/zeeman-and-hanle-light) (the light of an excited atom in free space).

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
