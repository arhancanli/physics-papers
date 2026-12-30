# A focused laser beam holds a hydrogen atom for one second: a proof with explicit constants in the classical field

Paper: `atom-held-by-a-laser-beam.pdf` (source `atom-held-by-a-laser-beam.tex`), 30 December 2026.

An optical tweezer holds a neutral atom in the focus of a laser beam, because the light lowers the energy of the atom by (1/2) alpha <E^2>. For the hydrogen atom the paper derives this from the Schroedinger equation of an electron and a proton that both move, with the full Coulomb force, in a classical light field that solves Maxwell's equations exactly. Every constant is explicit and no parameter tends to zero.

**Results.**
1. In every field that is a superposition of propagating plane waves of one frequency, with finite total amplitude and with no resonance up to N photons, the centre of mass moves in the potential -(1/2) alpha <E^2> plus a small time-independent correction, with an explicit error that grows linearly in time.
2. For a continuous beam of 1 W at 1064 nm with nominal waist 1 micrometre (depth 0.599 mK), an atom that starts in its ground state in the focus, at rest and cold (a Gaussian wave packet with an energy of 37.5 microkelvin), is, at each time up to one second, in an explicit region around the focus (1.29 micrometres from the axis in the focal plane, 11.9 micrometres along the beam) with probability at least 0.990. The probability that the classical field has excited or ionised it is at most 1.1e-7.
3. The average over the light period must be carried to the eighth order in the field. With the usual second order the error bound reaches 0.01 after a quarter of a nanosecond, with the eighth after about two minutes.

**This is a statement about the classical field.** In the quantised field the same atom scatters a photon within one second with a probability of about 1.4 per cent (an estimate, not part of the theorem). This is more than the bound for being outside the region.

**Not covered.** The quantised field; the hyperfine coupling (68 mK, more than 100 times the depth; it is expected to be harmless, but the proof with it is not written); gravity; noise of the laser, collisions, cooling and loading; atoms other than hydrogen; infinite times. Hydrogen has not been held in an optical trap in an experiment so far, as far as we know. Section 1.6 of the paper gives the list.

**What is old.** The potential has been known since the 1960s (Askar'yan, Letokhov, Ashkin, Gordon and Ashkin), and high-order averaging is a known method. Section 1.5 names the rigorous works that come closest. We found no earlier theorem of this form; one large index (OpenAlex) could be asked only a few questions.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing here is verified in a proof assistant.

## How to run the programs (this does not verify the proofs)

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # compares the stored logs with the numbers in the paper (seconds)
    sh programs/verify.sh python3          # runs everything again (about one and a half minutes, up to 160 MB, needs a C++17 compiler)

The last line must be `RESULT ALL PASSED`. Four controls must fail inside the script: the depth from the paraxial formula, the period of the comparison potential in place of the true one, the evolution compared with the wrong sign of the potential, and outputs with missing lines. If one of them passes, or stops before the end, the script reports an error. The programs refuse to start on a busy computer (load of 48 or more, or less than 40 per cent free memory on macOS); see `guard.py`. `run_all.sh` then waits and starts the program again.

| file | content |
|---|---|
| `programs/bound.py` | constants of Theorem 1 in interval arithmetic; time against the order of averaging |
| `programs/beam.py` | the beam, the trap and all numbers of Theorem 2 in interval arithmetic |
| `programs/table.py` | table of laser powers |
| `programs/second.cpp` | second program, other methods, long double; it shares the physical input constants with the first |
| `programs/algebra.py`, `toy.py` | tests of the transformed Hamiltonian and of the recursion |
| `programs/atomtest.py`, `remainder.py` | tests on the hydrogen atom with fixed nucleus |
| `programs/beamtest.py` | tests of the beam |
| `programs/figure.py` | draws `figure.pdf` |
| `programs/run_all.sh`, `check.py`, `verify.sh` | all runs, comparison with the paper, controls |
| `programs/logs` | stored outputs |

The theorems use the numbers of `bound.py` and `beam.py`. All other programs are tests in ordinary floating point numbers; the proofs do not use them.

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
