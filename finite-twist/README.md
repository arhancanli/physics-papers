# The free energy cost of a finite twist for hard-core bosons at half filling

Arhan Canli

| file | content |
|---|---|
| `finite-twist.pdf`, `finite-twist.tex` | the paper and its source |
| `programs/` | the programs, with a README of their own, and reference logs in `programs/logs/` |
| `lean/` | the Lean 4 files of the statement below |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers

Version 2 of 23 December 2026. Version 1 is of the same day and had the title "The energy of a finite twist for hard-core bosons at half filling".

## Changes in version 2

- Positive temperature in three dimensions with explicit constants, for all T <= 1.61 (hopping 1), about 80 per cent of the critical temperature 2.017 known from Monte Carlo computations. The constant is small near the end of this range. Also for exactly L^3/2 particles.
- Winding numbers: an explicit lower bound for the superfluid fraction. That it is positive was known (I. D'Ambrosio).
- Three dimensions, T = 0: 0.145 in the place of 0.136.
- A staggered potential and nearest-neighbour repulsion, at T = 0.
- A remark on a finite version of the proof, and a Lean 4 proof of a weaker statement (see below).
- The theorems of version 1 remain valid. Its Theorem 2.5 is now Theorem 2.8, its Corollary 2.6 is contained in Theorem 2.7, its Sections 9 and 10 are now Sections 10 and 11.

## What the paper proves

Hard-core bosons with nearest-neighbour hopping 1 on the periodic square or cubic lattice of even side L, half filling; this is the spin-1/2 quantum XY model. E(phi) and F(phi) are the ground state energy and the free energy with boundary twist phi, |phi| <= pi.

1. T = 0, d = 2 and 3: every limit point of [E(phi) - E(0)] / (phi^2 L^(d-2)) lies in [0.036, 0.307] for d = 2 and in [0.145, 0.289] for d = 3.
2. T > 0, d = 3: every limit point of [F(phi) - F(0)] / (phi^2 L) lies in [c(T), 0.289]:

   | T | 0.1 | 0.2 | 0.3 | 0.5 | 0.7 | 1 | 1.2 | 1.3 | 1.4 | 1.45 | 1.5 | 1.55 | 1.6 | 1.61 |
   |---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
   | c(T) at least | 0.139 | 0.131 | 0.124 | 0.116 | 0.105 | 0.080 | 0.058 | 0.045 | 0.032 | 0.025 | 0.017 | 0.009 | 0.002 | 0.001 |

   The same number is the lower bound for the condensate density that the method of infrared bounds gives: in this proof order and stiffness stop at the same temperature.
3. Winding numbers, d = 3: the superfluid fraction F''(0)/L is at least 0.62 c(T) in the limit.
4. External gauge fields: weak fields for d = 2 and 3 at T = 0; all fields for d = 3 at T = 0 and at low T, without explicit constants.
5. T = 0: every spin S >= 1 (lower and upper constant agree to leading order for large S); 0.0565 for d = 2; a weak staggered potential; nearest-neighbour repulsion.

## What is proved in Lean 4

For hard-core bosons with nearest-neighbour hopping 1 on the cubic lattice with even period L >= 10^10, at zero temperature and without chemical potential (spin-1/2 quantum XY model), twisting the boundary condition by an angle phi, |phi| <= pi, raises the ground state energy (all particle numbers together) by at least phi^2 L/500 - 5/2.

The machine-checked statement covers d = 3 and T = 0. The results in two dimensions, at positive temperature and the constant 0.145 are proved on paper only.

## Limits

- Half filling only.
- The numbers are for large L. The size from which they hold is not computed.
- Nothing for T between 1.61 and the critical temperature in d = 3, and nothing for T > 0 in d = 2.
- The existence of a limit (a superfluid density in the strict sense) is not proved.
- Lowest energies and free energies only: nothing about flow, persistent currents or a critical velocity.
- For infinitesimal twists a positive stiffness of this model follows from earlier work; see Section 2.6 of the paper, also for work of other authors on two dimensions at T > 0.
- No specialist from outside has reviewed this work.

## How to verify

Python 3.9 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS                       # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3 paper           # reference logs against the paper
    sh programs/verify_all.sh python3                 # everything; about fifteen minutes

The programs prove only the numbers in Propositions 2.1 and 2.5, in Theorem 2.7 and in Section 11. The rest of the proof is in the text and has to be read.

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
