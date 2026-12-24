# Stationary spherical accretion below a standing shock: one critical polytropic constant without heating, and exactly one fold of the solution curve with neutrino heating and cooling at four accretion rates

Arhan Canli. Version 1, December 2026.

| file | content |
|---|---|
| `accretion-fold.pdf`, `accretion-fold.tex` | the paper and its source |
| `figures/` | the figure of the paper |
| `data/` | the cells of the solution curves proved by program A (text) |
| `programs/` | program A (`a/`), program B (`b/`), floating-point tables and figure (`float/`), `verify.sh`, `compare.py` |
| `logs/` | reference outputs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers

## What the paper proves

Gas falls freely onto a spherical shock and settles subsonically onto a compact core whose surface density is given.

1. **Without heating** (by hand). For every barotropic gas the Bernoulli constant G of the states behind a shock at radius r satisfies G' = (v-u)(v-4u)/(2r), v the free-fall speed, u the speed behind the
   shock. For P = K rho^Gamma, 1 <= Gamma < 5/3, and a core density more than four times that of the falling gas there, there is exactly one critical K_c: no stationary solution above it, one at it, two just below it.
2. **With heating 1.2e-18 L/r^2 and cooling 8.19e-43 T^6** (computer-assisted). Core of 1.4 solar masses, density 3e10 g/cm^3 at 30 km; gas of radiation, pairs and nucleons. At the accretion rates
   0.3, 1, 1.5 and 2 solar masses per second the curve of solutions (shock radius against luminosity), followed from L = 0 over its top and down the outer side to 0.9 of the critical luminosity, has exactly one fold.
   Above the critical luminosity there is no solution, whatever the shock radius; below it
   there is exactly one inside the fold radius, and close below it exactly one more outside.

| rate (solar masses/s) | critical luminosity, 1e52 erg/s, program A | program B | fold radius, km (B) |
|---|---|---|---|
| 0.3 | [6.2453, 6.2461] | [6.230, 6.261] | [143.6, 144.6] |
| 1 | [28.8780, 28.8881] | [28.792, 28.967] | [61.2, 61.7] |
| 1.5 | [53.8512, 53.8701] | [53.684, 54.029] | [49.5, 49.9] |
| 2 | [86.2695, 86.3028] | [86.039, 86.505] | [43.2, 43.7] |

## What is known

Critical luminosity: Burrows and Goshy 1993 (numerical). Two branches: Yamasaki and Yamada 2005 (numerical). Laws, surface condition, the ratio 3/16 for an isothermal gas and an analytic toy model:
Pejcha and Thompson 2012. Analytic approximation: Keshet and Balberg 2012; Gabay, Balberg and Keshet 2015. Ratio 3 Gamma/16: Raives et al. 2018. Compression 4 for every adiabatic index and the equation for the critical
state in terms of the density at the core: Thompson, Coughlin and Raives, arXiv:2612.28961 (17 December 2026). What the paper adds: the identity, the number of solutions, the certificates.
In time-dependent computations (Fernandez 2012) the threshold for an explosion is in general different from the limit of the stationary flows, which is the subject here.

## Limits

- That no stationary flow exists does not mean that there is an explosion. Nothing is proved about whether a star explodes, about stability, or about flows that change with time.
- Without heating: K below the value K_0 of the paper is not counted; an outer solution can survive there.
- With heating: below 0.9 of the critical luminosity nothing is said about solutions outside the fold radius; further solutions and folds there are not excluded. At the rate 0.3 program A covers only the part above 0.97. Only the four rates (program B: four short intervals of rates).
- L is the number in the printed heating law. Whether it means the total or the luminosity of one kind of neutrino is discussed in the paper, not decided.
- The numbers belong to a small core and high rates. The critical luminosity grows with the rate with exponents 1.3 to 1.6, not 0.72 as in the published fit; the paper shows what part of this comes from the assumed speed of
  the falling gas.
- Stationary, spherical, Newtonian, simple gas law, no degenerate electrons, no dissociation, no transport of neutrinos.
- Programs A and B share no code, but they have the same author and use the same equations. Program B relies on the logarithm of the system library to two units in the last place.
- The proofs, the programs and the text were made by AI systems; no human specialist has checked them.
- The RESULT lines of the logs are rounded to the nearest last digit; the intervals in the paper and in the table above are rounded outwards.

## How to verify

A C++17 compiler; Python 3.9 or newer with NumPy and SciPy for the tests. In this folder:

    sh programs/verify.sh quick out     # rates 1, 1.5, 2, controls, raw values: about 10 minutes; last line: ALL VERIFIED (quick)
    sh programs/verify.sh full out      # also rate 0.3 and the tables: about an hour; last line: ALL VERIFIED (full)

Any problem ends with a line `FAILED: ...` and exit code 1. Single parts: `sh programs/verify.sh a2 out`.

| part | meaning |
|---|---|
| `a0.3`, `a1`, `a1.5`, `a2` | program A: the complete proof at one rate |
| `b0.3`, `b1`, `b1.5`, `b2` | program B: the complete proof for a short interval of rates |
| `c_nofold`, `c_convex`, `c_lower`, `c_gap` | controls: wrong claims, must be refused |
| `s0.3`, `s1`, `s1.5`, `s2` | raw values from separately written equations against the enclosures of program A; with a wrong cooling constant violations must appear |
| `barotropic`, `exponent` | floating-point tables, not part of a proof |

`python3 programs/float/figure.py data figures` draws the figure (needs matplotlib).

Lines of `data/cells_*.txt`: shock radii q1 q2 (units of 30 km), kind (L: the luminosity increases, R: decreases, F: critical points are strict maxima), interval of the luminosity (1e52 erg/s), and the band outside of
which barriers exclude all solutions.

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
