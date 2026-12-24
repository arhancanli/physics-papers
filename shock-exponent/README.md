# Acceleration of light-speed test particles at a plane shock with prescribed elastic scattering: the stationary spectrum is unique and tends to a power law at every shock speed, and for slow shocks its exponent is 3r/(r-1) minus an explicit second-order term, up to an error of third order

Author: Arhan Canli. Version 1, December 2026.

| file | content |
|---|---|
| `shock-exponent.pdf`, `shock-exponent.tex` | the paper and its source |
| `programs/exact.py` | exact rational arithmetic; part of the proof of Theorem 2.3 |
| `programs/program_one.py`, `programs/program_two.py` | two separately written test programs with different methods |
| `programs/walk.c` | test program 3: single particles with random numbers |
| `programs/check_paper.py`, `programs/verify.sh` | comparison of the results with each other and with the paper, with a control |
| `programs/logs/` | reference outputs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers

## In plain words

Cosmic rays were discovered by Hess in 1912 (Nobel Prize in Physics 1936). The standard idea for their acceleration goes back to Fermi (1949) and to four papers of 1977 and 1978: a particle that is scattered back and forth across a shock wave gains energy at each crossing. The diffusion approximation then gives a spectrum p^(-s) with s = 3r/(r-1), where r = u1/u2 is the ratio of the flow speeds before and behind the shock. The paper takes the kinetic equation of single particles instead of this approximation, and asks whether the power law is exact and how good the formula is.

## What the paper proves

The model: test particles with the speed of light (c = 1), a plane shock without thickness, flow speeds u1 > u2 > 0 in the frame of the shock, elastic random scattering by centres at rest in the flow. The scattering kernels are bounded, have a lower bound kappa > 0, and are the same at all momenta and positions. The mean free path may depend on both, if the optical depth on each side of the shock is infinite.

1. For all 0 < u2 < u1 < 1 there is exactly one stationary solution with injection at the shock. If the kernels are of bounded variation, it tends to a power law at high momentum. The exponent does not depend on the mean free path.
2. Isotropic scattering, u1 <= 0.01: s = 3r/(r-1) - (3/5) u1 u2 (u1+u2)/(u1-u2), with an error of at most 61 u1^3 u2/(u1-u2). There is no term of first order.
3. For slow shocks the second-order term is the same for every rotation-invariant kernel in this class; the error bound depends on kappa only. For symmetric kernels without this invariance the deviation from 3r/(r-1) is at most of order u1.
4. For constant scattering rates the power law reaches at the time t up to about p0 exp(t/t_acc). The time t_acc agrees with the formula of the diffusion approximation up to a relative error of order u1^2.

## What was known

- The formula 3r/(r-1) (1977-78). That the spectrum is a power law at every shock speed, and equations for its exponent: Vietri 2003, Blasi and Vietri 2005, Kato and Takahara 2003.
- The second-order term is contained in an approximate equation of Kirk and Schneider (1987), their equation (30), if one expands it. We looked for the expansion itself in the papers listed in Section 1.5 and did not find it. The paper adds the proof and the error bounds.
- Keshet, Arad and Lyubarsky (2020) derived 3r/(r-1) up to O(u1) for isotropic scattering and call this a rigorous proof; the terms of order u1 and u1^2 are not computed there.
- The approximate formula of Keshet and Waxman (2005), which is meant for all speeds, has a different second-order term. The tables in Section 8 compare it with numerical values.

## Limits

- The scattering is prescribed. The waves that cause it, the reaction of the particles on the flow and the way particles enter the process are not treated. This is not an explanation of the origin of cosmic rays.
- The correction is tiny (2.5e-5 for u1 = 0.01, r = 4) and makes the spectrum flatter. It does not explain spectra that are steeper than the formula says.
- Angular diffusion (many small deflections) is not covered by the proofs. There the same second-order term is seen in floating-point numbers only.
- All particles have the speed of light. No oblique shocks, no ordered magnetic field, no escape of particles at a finite distance before the shock.
- The statement on time needs scattering rates that do not depend on the momentum.
- `exact.py` is part of the proof of Theorem 2.3. The other programs work in floating point; they are tests and prove nothing.
- No human specialist has reviewed the proofs. The standard review (Drury 1983) could not be obtained.

## How to verify

    shasum -a 256 -c SHA256SUMS            # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # a second: reference logs against the paper
    sh programs/verify.sh python3          # about a minute, below 200 MB: runs everything again; last line: ALL VERIFIED

The two reference cases of the walk were made with `walk 0.3 4 12000000 1` and `walk 0.3 3 6000000 2`; `verify.sh` uses fewer particles and other random numbers.
The paper was compiled with tectonic (`tectonic shock-exponent.tex`).

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
