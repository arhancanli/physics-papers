# Exact nonlinear plane waves of the streaming instability: in the inviscid two-fluid model without self-gravity every drift equilibrium is unstable, and in dust-rich mixtures some arbitrarily small waves reach infinite dust density in finite time

Author: Arhan Canli. Version 1, December 2026.

Scope: exact plane waves only, a one-dimensional reduction of the equations, in a model without viscosity, diffusion and gravity of the dust. The infinite density is a caustic: dust streams begin to cross. In the computed profile the dense sheets carry no mass. Nothing is said about the formation of planetesimals. All proofs were made by AI systems, and no human specialist has checked them.

| file | content |
|---|---|
| `dust-caustics.pdf`, `dust-caustics.tex` | the paper and its source |
| `programs/program_one.py` | certificate for the test case linA, ball arithmetic (python-flint) |
| `programs/program_two.py` | the same certificate, written separately, integer arithmetic of Python only |
| `programs/numbers.py` | floating-point numbers and curves of the figures; not part of any proof |
| `programs/check_paper.py`, `programs/fragments.txt`, `programs/verify.sh` | comparison of the logs with the paper, repetition of the runs, controls |
| `programs/logs/` | reference outputs, and the outputs of two controls that must fail |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers

## In plain words

Gas and dust that orbit a young star rub against each other. In the simplest steady state the dust drifts slowly inwards and the gas outwards. Since 2005 it is known that this state is unstable: small waves of dust density grow (the streaming instability, Youdin and Goodman). The paper treats the standard equations for this situation, without the approximation of small waves, but only for waves in one direction (plane waves).

## What the paper proves

eps is the ratio of the mean densities of dust and gas, tau the stopping time of a grain times the orbital frequency.

1. For all eps, tau > 0 the steady state is unstable, also for the full nonlinear equations, in a periodic box that is fitted to a suitable wave. An exact solution leaves it exponentially.
2. For every tau there is eps_0(tau), not explicit, such that for all eps >= eps_0(tau) there are, arbitrarily close to the steady state, solutions whose dust density becomes infinite in finite time.
3. The same for the published test case linA (eps = 3, tau = 0.1). This part is computer-assisted: the density becomes infinite when the wave would have the relative amplitude r* in [1.0490, 1.0492] if its linear growth had continued.

## Limits

- Only exact plane waves are treated. This is a one-dimensional reduction of the full equations. Nothing is claimed for every, or for typical, small disturbances.
- The singularity is a caustic: dust streams begin to cross. In the computed profile the infinitely dense sheets carry no mass.
- Near the wave general two-dimensional data look ill-posed, with growth rates like |k|^(1/4). This is a formal computation.
- Dust-poor mixtures such as the test case linB (eps = 0.2, tau = 0.1) are not covered. In floating point the density there rises to 4.5 times the mean and is still increasing at the end of the run; whether it becomes infinite is open.
- No gravity of the dust, no viscosity, no diffusion, one grain size. Nothing is said about the formation of planetesimals.
- Points 1 and 2 are proved on paper. Point 3 uses the estimates of Section 6 of the paper and a computation with error bounds. Program two evaluates two coverings in ordinary double precision with an allowance; the theorem rests on program one.
- All proofs and checks were made by AI systems, and no human specialist has checked them. The search for earlier work was limited.

## How to run the programs (this does not verify the proofs)

    shasum -a 256 -c SHA256SUMS            # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # a second: reference logs against the paper
    sh programs/verify.sh python3          # about 4 minutes: floating-point runs, a short certificate, two controls
    sh programs/verify.sh python3 full     # about 12 minutes more: both programs of the certificate as in the paper

The last line must be `ALL RUNS AND COMPARISONS PASSED`. The reference logs of the two programs of the certificate come from two separate runs; the mode `full` has not been run in one piece. The paper was compiled with tectonic (`tectonic dust-caustics.tex`).

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
