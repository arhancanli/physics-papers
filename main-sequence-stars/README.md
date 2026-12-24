# Model stars of all masses from 0.70 to 1.40 solar masses and the birth of a convective core: a computer-assisted proof

The proofs were made by AI systems; no human specialist has checked them.

## What is proved

The model is a textbook model of a star that burns hydrogen: hydrostatic balance, gas and radiation pressure, burning by the pp chain and the
CNO cycle, transport of energy by radiation with a printed opacity law, convection by Schwarzschild's criterion, a grey photosphere, the same
composition everywhere (X = 0.70, Z = 0.02).

- For every mass M from 0.70 to 1.40 solar masses the model has a star. These stars form one continuously
  differentiable curve, and each is the only one in an explicit neighbourhood (Theorem 2.2).
- Along the curve the slope k = d ln L / d ln M lies between 4.978 and 5.442; radius, central temperature and surface temperature grow with M.
- A convective core appears at exactly one mass, M* = 1.31839636 (Theorem 2.3).
- Its radius grows like (M - M*)^(1/2). The luminosity and the radius of the star notice it only in the order (M - M*)^(7/2), with
  coefficients that are not zero: 1.44879600... for ln L and -0.08959525... for ln R (Theorem 2.4).

| M | L (solar) | R (solar) | central temperature (K) | k | radius of the convective core (solar radii) |
|---|---|---|---|---|---|
| 0.70 | 0.06117820 | 0.91748000 | 9487691.78 | 5.432 | none |
| 1.00 | 0.42380035 | 1.09717433 | 12718051.01 | 5.400 | none |
| 1.31839636 | 1.84211390 | 1.16974639 | 16165863.34 | 5.143 | 0 |
| 1.40 | 2.49695122 | 1.18538063 | 17011891.04 | 4.981 | 0.0721 |

## What is not proved

- Nothing about real stars. Compared with a fit to published models of stars that have just begun to burn hydrogen, the model is too faint by a
  factor from 2.1 (at 0.70) to 1.4 (at 1.40), its slope k is too steep (5.0 to 5.4 against 4.4 to 4.9), its radius grows too slowly with the
  mass, and its convective core appears at 1.318 where published models have it near 1.1 to 1.2.
- "The only one in a neighbourhood" is not "only one star for each mass". That sentence (the so-called Vogt-Russell theorem) is false in general.
- Nothing about stability or about evolution in time.

## Which program covers what

| program | method | covers |
|---|---|---|
| A (`programs/A`, C++) | polynomials in place and mass with error bounds | every mass from 0.70 to 1.40; the only program that covers the whole interval |
| B (`programs/B`, C++) | validated integrator with interval arithmetic | 85 single masses; all masses in [0.998, 1.002] and in [1.3183, 1.3225] (through the onset) |
| C (`programs/C`, Python with python-flint) | Taylor series of order 150 with 560 bits | M = 0.75, 1, 1.35 and the star at the onset; the coefficients of the order 7/2 |

The programs share the formulas of Section 2 of the paper and no code. On the masses that B and C do not cover the theorem rests on program A alone.

## Files

| file | content |
|---|---|
| `main-sequence-stars.pdf`, `.tex`, `fig-*.pdf` | the paper, its source and its figures |
| `programs/A` | `curve.cpp`, `tm.h`; `sequence.sh` (all cells), `check_cells.py` (cover, links, bounds; exact rational numbers), `controls.sh` (inputs that must be refused) |
| `programs/B` | `star.cpp`, `pieces.cpp`; `singles.sh`, `pieces.sh`, `check_pieces.py`, start values in `points.txt` |
| `programs/C` | `run_star.py`, `run_onset.py` with `ball.py`, `ball7.py`; `expansion.py` (high-precision test of the orders, no proof); start values in `masses.txt` |
| `programs/checks` | `compare.py` (do the three programs find the same stars?), `coefficient.py` (floating-point check of the coefficients), `figures.py` (figures and printed tables) |
| `logs` | reference logs of all runs; `logs/A_box8`, `logs/A_box6`: the polynomials of all cells |
| `verify.sh` | repeats the runs |
| `LICENSE`, `SHA256SUMS` | licence (CC BY 4.0) and checksums |

## How to run the programs (this does not verify the proofs)

    PY=python3 sh verify.sh              # everything, about 50 minutes, one or two threads, less than 60 MB
    PY=python3 sh verify.sh build A8     # single steps

Needed: a C++17 compiler (tested with clang on macOS); Python 3 with python-flint 0.9 for program C, with numpy and scipy for `coefficient.py`,
and with matplotlib for the figures. Each step prints a line that ends with `RESULT True` (or a named RESULT line); the last line is
`RESULT True verify`. New logs are written to `out/`; compare them with `logs/`. A successful run shows that the programs certify again what the
paper quotes from them. It does not check the mathematics of the paper, which has to be read.

In the set of cells with the large box (`A_box6`) the last cell, [1.3963, 1.40], is not certified, and its chain ends with `RESULT False curve`.
This is expected and stated in the paper; there the set with the small box (`A_box8`) is used.
