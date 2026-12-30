# Ideal optical molasses of weak light in two and three dimensions has no stationary state: the Doppler temperature is metastable

Arhan Canli

| file | content |
|---|---|
| `doppler-metastable.pdf`, `doppler-metastable.tex` | the paper and its source |
| `programs/` | programs, reference logs, `verify.sh` |
| `SEARCH.md` | where earlier work was looked for, and what is still to be read |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

This folder: https://github.com/arhancanli/physics-papers/tree/main/doppler-metastable

## What the paper proves

An atom in optical molasses (laser beams along two or three axes, tuned below resonance) cools to the Doppler temperature. The model is ideal: uniform weak beams, one atom, no trap. The paper asks whether this is a stationary state.

1. Weak-light momentum process with recoil, two or three axes: no stationary law, at any detuning and any recoil. The share of time at bounded momentum tends to zero.
2. Full quantum master equation: the same if the light is weaker than some Omega_0 > 0, for a two-level atom in standing waves that are in phase, and for a real transition J = 0 to 1 with crossed linear polarisations at all phases.
3. Three axes, red detuning in a fixed ratio to the line width Gamma, small recoil parameter eps: the momentum process has the Doppler temperature up to a relative error of order eps, between a relaxation time and exp(c/eps); the leading correction is computed; the mean time until a momentum exceeds a fixed multiple of M Gamma is at most exp(C/eps).
4. One axis: thresholds for a stationary law and for a finite energy (known since 1989, short proof).

## Limits

- One atom, uniform beams, no trap, no gravity, no stray magnetic field, no ground-state structure. Circular polarisation is not covered.
- Omega_0 is far too small or not computed: no experiment is covered by the theorems.
- The two-level atom with three axes is a model; the real atom is the transition J = 0 to 1.
- Lifetimes of real atoms (at detuning -Gamma/2: sodium 10^73 years, cadmium at 326 nm some milliseconds) are estimates from simulations and large deviations, not theorems. Lifetime means: mean time until some |v_i| exceeds (|delta| + 2.5 Gamma)/k, at 0.05 of the saturation intensity per beam.
- The proofs and programs were made by AI systems. No human specialist has checked them.

## How to run the programs (this does not verify the proofs)

A C compiler and Python 3.9 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS            # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3          # about three minutes; the last test is a control that must fail

The proofs are in the text and have to be read.
