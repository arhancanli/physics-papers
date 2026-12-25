# Parity is not spontaneously broken in lattice QCD with massive staggered quarks

Arhan Canli

| file | content |
|---|---|
| `parity-staggered-lattice-qcd.pdf`, `parity-staggered-lattice-qcd.tex`, `figure1.pdf` | the paper (version 1, 25 December 2026), its source and its figure |
| `programs/` | tests of finite identities on random SU(3) fields, two toys with one quark, a test of an inequality, the figure |
| `logs/` | reference output of the programs |
| `verify.sh` | runs the programs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Home of this folder: https://github.com/arhancanli/physics-papers/tree/main/parity-staggered-lattice-qcd

The proofs were made by AI systems; no human specialist has checked them.

## The question

The equations of the strong nuclear force treat left and right alike, if one parameter, the angle theta, is zero. Could the state of lowest
energy still choose between left and right by itself? Vafa and Witten argued in 1984 that it cannot. Their argument has been questioned and
defended in print.

## What the paper proves

In SU(3) lattice gauge theory with Wilson's action and massive staggered quarks, at every coupling and theta = 0, no translation invariant
equilibrium state distinguishes left from right: every local observable that changes sign under parity has mean zero. The lattice spacing is
fixed; the continuum limit is not treated.

1. Every equilibrium state that is periodic in space and time is invariant under the reflection about the middle of every step of every axis.
   Observables built from quarks are included, for example the taste singlet pseudoscalar density.
2. The pressure has no cusp in a real source that is odd under parity. For the density F F-dual this is an imaginary angle theta.
3. On finite tori the mean of an odd one-step observable tends to zero in mean square, with constants that do not depend on the number of
   quark fields or on their masses, zero included.

## What is not shown

- Nothing about the continuum limit.
- Each staggered field stands for four quark species. Roots of the determinant, which simulations with staggered quarks use for the quarks of
  nature, are not covered.
- Quark masses are positive in all statements on infinite volume. Wilson's quarks, a chemical potential, theta different from 0 and positive
  temperature are not covered.
- States that are not periodic may violate the symmetry locally, but not on average over large boxes.
- It is not explained why theta is so small in nature. Nothing is said about confinement.
- The time reflection of the paper is CT and not T. Charge conjugation, T and CP separately are not covered.

## How to run the programs (this does not verify the proofs)

The proofs do not use a computer. The programs use floating point arithmetic.

| program | what it does |
|---|---|
| `su3_identities.py` | random SU(3) fields on a 4 x 4 x 2 x 2 torus: determinant formula, complex conjugation, reflection, moving of the determinant, covariance, odd densities |
| `transfer_toy.py` | gluon group Z_3, two sites, one quark: sum over all fields against the transfer matrix; the bound for odd insertions; an even insertion for comparison |
| `one_step_toy.py` | the same toy with four time steps: the identity behind the second step of the proof |
| `real_theta.py` | the inequality of Proposition 1.4 on random distributions |
| `figure.py` | Figure 1 |

    shasum -a 256 -c SHA256SUMS               # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh verify.sh                              # about ten seconds; PY=... selects the interpreter

The programs overwrite `logs/`; rounding errors in the last digits may differ from the reference logs. Used here: Python 3.12, numpy 2,
matplotlib 3.
