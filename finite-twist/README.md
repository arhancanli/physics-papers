# The free energy cost of a finite twist for hard-core bosons at half filling

Arhan Canli

| file | content |
|---|---|
| `finite-twist.pdf`, `finite-twist.tex` | the paper and its source |
| `programs/` | the programs, with a README of their own, and reference logs in `programs/logs/` |
| `lean/` | the Lean 4 files of the statements below, with a README of their own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers

Version 3 of 23 December 2026. Versions 1 and 2 are of 23 December 2026; version 1 had the title "The energy of a finite twist for hard-core bosons at half filling".

## Changes in version 3 (23 December 2026)

- New Theorem 2.4 with a second, shorter proof (Section 8): at T = 0 a bound for every even L, not only for large L. Two programs, `every_size_1.py` and `every_size_2.c`.
- New Lean 4 proofs: d = 2, and d = 3 with better numbers (see below).
- The statement "the size is not computed" now concerns only the constants 0.036 and 0.145, those of Section 12 and T > 0.
- All theorems of version 2 remain valid, with the same constants. Theorems 2.4, 2.6, 2.7, 2.8 and Proposition 2.5 of version 2 are now Theorems 2.5, 2.7, 2.8, 2.9 and Proposition 2.6; its Sections 8 to 11 are now Sections 9 to 12.

## Changes in version 2 (23 December 2026; numbers as in version 3)

- Positive temperature in three dimensions with explicit constants, for all T <= 1.61 (hopping 1), about 80 per cent of the critical temperature 2.017 known from Monte Carlo computations. The constant is small near the end of this range. Also for exactly L^3/2 particles.
- Winding numbers: an explicit lower bound for the superfluid fraction. That it is positive was known (I. D'Ambrosio).
- Three dimensions, T = 0: 0.145 in the place of 0.136.
- A staggered potential and nearest-neighbour repulsion, at T = 0.
- A remark on a finite version of the proof, and a Lean 4 proof of a weaker statement (d = 3).
- The theorems of version 1 remain valid. Its Theorem 2.5 is now Theorem 2.9, its Corollary 2.6 is contained in Theorem 2.8, its Sections 9 and 10 are now Sections 11 and 12.

## What the paper proves

Hard-core bosons with nearest-neighbour hopping 1 on the periodic square or cubic lattice of even side L, half filling; this is the spin-1/2 quantum XY model. E(phi) and F(phi) are the ground state energy and the free energy with boundary twist phi, |phi| <= pi.

1. T = 0, d = 2 and 3: every limit point of [E(phi) - E(0)] / (phi^2 L^(d-2)) lies in [0.036, 0.307] for d = 2 and in [0.145, 0.289] for d = 3.
2. T = 0, every even L >= 2: E(phi) >= E(0) + phi^2 L/10 - 4|phi|/L for d = 3 and E(phi) >= E(0) + 0.018 phi^2 - 2.2|phi|/L for d = 2. At phi = pi these bounds are positive from L = 4 and from L = 40 on; where they are negative, only E(phi) >= E(0) is known from them.
3. T > 0, d = 3: every limit point of [F(phi) - F(0)] / (phi^2 L) lies in [c(T), 0.289]:

   | T | 0.1 | 0.2 | 0.3 | 0.5 | 0.7 | 1 | 1.2 | 1.3 | 1.4 | 1.45 | 1.5 | 1.55 | 1.6 | 1.61 |
   |---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
   | c(T) at least | 0.139 | 0.131 | 0.124 | 0.116 | 0.105 | 0.080 | 0.058 | 0.045 | 0.032 | 0.025 | 0.017 | 0.009 | 0.002 | 0.001 |

   The same number is the lower bound for the condensate density that the method of infrared bounds gives: in this proof order and stiffness stop at the same temperature.
4. Winding numbers, d = 3: the superfluid fraction F''(0)/L is at least 0.62 c(T) in the limit.
5. External gauge fields: weak fields for d = 2 and 3 at T = 0; all fields for d = 3 at T = 0 and at low T, without explicit constants.
6. T = 0: every spin S >= 1 (lower and upper constant agree to leading order for large S); 0.0565 for d = 2; a weak staggered potential; nearest-neighbour repulsion.

## What is proved in Lean 4

For hard-core bosons with nearest-neighbour hopping 1 on the square lattice with even period L >= 10^8, at zero temperature and without chemical potential (spin-1/2 quantum XY model), twisting the boundary condition by an angle phi, |phi| <= pi, raises the ground state energy by at least phi^2/5000 - 1/(40 L). On the cubic lattice with even L >= 10^6 it raises the ground state energy by at least phi^2 L/400 - 7/20.

The ground state energy is the lowest energy of all particle numbers together. The constants are far from the truth: the paper proves 0.036 (d = 2) and 0.145 (d = 3) for large L, on paper; the expected values are 0.27 and about 0.26. These two constants, the bounds for every even L (Theorem 2.4) and all results at positive temperature are proved on paper only.

## Limits

- Half filling only.
- The constants 0.036 and 0.145, those of Section 12 and c(T) are for large L. The size from which they hold is not computed. At T = 0 the smaller constants of Theorem 2.4 hold for every even L.
- Nothing for T between 1.61 and the critical temperature in d = 3, and nothing for T > 0 in d = 2.
- The existence of a limit (a superfluid density in the strict sense) is not proved.
- Lowest energies and free energies only: nothing about flow, persistent currents or a critical velocity.
- For infinitesimal twists a positive stiffness of this model follows from earlier work; see Section 2.6 of the paper, also for work of other authors on two dimensions at T > 0.
- No specialist from outside has reviewed this work.

## How to verify

Python 3.9 or newer and a C compiler (`cc`, or set `CC`). In this folder:

    shasum -a 256 -c SHA256SUMS                       # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3 paper           # reference logs against the paper
    sh programs/verify_all.sh python3                 # everything; about twenty minutes

The programs prove only the numbers in Propositions 2.1 and 2.6, in Theorems 2.4 (Section 8.4) and 2.8, in the last paragraph of Section 10.7 and in Section 12. The rest of the proof is in the text and has to be read.

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
