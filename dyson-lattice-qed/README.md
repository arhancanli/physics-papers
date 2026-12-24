# Divergence of the expansion in e^2 for lattice electrodynamics with a true Coulomb force and small hopping

Arhan Canli

| file | content |
|---|---|
| `dyson-lattice-qed.pdf`, `dyson-lattice-qed.tex` | the paper (version 1, 24 December 2026) and its source |
| `programs/` | four small numerical tests; reference logs in `programs/logs/` |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The proofs were made by AI systems; no human specialist has checked them.

## What the paper proves

Two models of electrodynamics on the lattice Z^4 are studied at a fixed cutoff and with fixed bare parameters. The photon is massless, so that
charges at rest feel the true Coulomb force (potential 1/r). The charged particles are hard-core bosons in one model and Dirac electrons (eight species, a lattice
effect) in the other. They hop in time with a fixed strength kappa_t, which sets the mass M = log(1/kappa_t), and in space with a small strength
kappa. Let c_n be the coefficient of e^(2n) in the vacuum energy density of the infinite lattice.

1. Theorem 2.1 (bosons, the same hopping in all three spatial directions): all c_n exist for small kappa. For all small kappa outside a set that
   is very thin at 0 the series in e^2 has radius of convergence zero. The length of the exceptional set below rho goes to 0 faster than every power of rho.
   For every given s < 1/10 the c_n are also not bounded by K^n (n!)^s, outside a set of the same kind that depends on s.
2. Theorem 2.2 (Dirac electrons): along almost every direction of the three spatial hoppings the radius is zero, again outside a set that is very thin at 0.
3. Theorem 2.3 (no exceptional set): at infinitely many orders kappa^(2d) the coefficient is a function of e^2 whose series has radius exactly
   1/R_d, with a singular point at e^2 = -1/R_d, and R_d grows at least like d^(1/2). At the order kappa^2 the radius is exactly 12 log(1/kappa_t).
   The double series in e^2 and kappa converges at no point where both are different from zero.
   For the Dirac electrons this theorem concerns hopping in one spatial direction only.

The mechanism is the one described by Dyson in 1952: at negative e^2 like charges attract, and large lumps of charges have less energy than the vacuum.

## What is not shown

- Anything about the renormalised series of quantum electrodynamics, the continuum limit, or physical numbers. The cutoff and the bare hoppings are fixed.
- Divergence in a finite box: there the series has a positive radius. The effect belongs to the infinite system.
- Divergence for a named value of kappa. The exceptional set and the size of "small" are not explicit, and nothing is claimed away from kappa = 0.
- The Dirac model with three equal spatial hoppings.
- That the series is asymptotic to the energy as e^2 goes to 0 from above.
- Lorentz invariance: at small kappa the electrons are slow and heavy.

## How to run the programs (this does not verify the proofs)

The proofs use no computer. The programs test single steps in floating point.

| program | what it does |
|---|---|
| `signs.py` | lists all electron loops on small grids: every loop has weight + (Lemma 4.2); a wrong rule gives negative loops |
| `lump.py` | Coulomb energy of the lumps, by two methods (Table 1, Figure 1), and the lower bound (4.7) |
| `second_order.py` | order kappa^2 with the full photon propagator: the radius is 12 log(1/kappa_t) |
| `orders.py` | higher orders on a chain, with instantaneous photons: growth rate and sign (Table 2) |
| `verify_all.sh` | runs all four (a few seconds) and writes `programs/logs/` |

    shasum -a 256 -c SHA256SUMS               # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh                 # PY=/path/to/python3 selects the interpreter

Expected last line: `ALL TESTS PASSED (numerical tests, not a proof)`. Running the tests rewrites the logs; small differences in the last digits change the checksums of the logs.
The paper compiles with `tectonic dyson-lattice-qed.tex` or any recent LaTeX.
