# Parity in lattice QCD at every temperature: staggered, heavy Wilson and twisted-mass quarks

Arhan Canli

| file | content |
|---|---|
| `parity-lattice-qcd-every-temperature.pdf`, `parity-lattice-qcd-every-temperature.tex`, `figure1.pdf` | the paper (version 1, 25 December 2026), its source and its figure |
| `programs/` | tests of finite identities on random gluon fields, two toys with exact sums, the figure |
| `logs/` | reference output of the programs |
| `verify.sh` | runs the programs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Home of this folder: https://github.com/arhancanli/physics-papers/tree/main/parity-lattice-qcd-every-temperature

The proofs were made by AI systems; no human specialist has checked them.

## The question

The equations of the strong nuclear force treat left and right alike, if one parameter, the angle theta, is zero. Could hot matter made of
gluons and quarks still choose between left and right by itself? Vafa and Witten argued in 1984 that parity is not broken in this way. Cohen
pointed out in 2001 that at positive temperature the argument leaves many observables open.

## What is not shown

- Nothing about the continuum limit. The lattice spacing is fixed.
- Only equilibrium. Regions of broken parity that are metastable or fluctuate, as they are discussed for collisions of heavy ions, are not
  excluded, and neither is the chiral magnetic effect out of equilibrium.
- A real chemical potential, for baryon number or for isospin, is open.
- Staggered quarks have positive masses and stand for four species each. Wilson quarks without a twisted mass are covered only for hopping
  parameters below 1/8 in modulus. Clover terms, roots of determinants, smeared links and larger loops are not covered.
- Whether the Aoki phase has further vacua at zero source is not decided.
- It is not explained why theta is so small in nature.

## What the paper proves

At fixed lattice spacing, at every coupling and every temperature 1/N_t (temperature zero included; for staggered quarks at temperature zero,
with SU(3) and Wilson's action, this is the result of the companion paper
https://github.com/arhancanli/physics-papers/tree/main/parity-staggered-lattice-qcd
and not new here):

1. No spatially periodic equilibrium state distinguishes mirror images in gluonic observables: every such state is invariant under the
   reflections about the middle of a step of each space axis. If several such states coexist, each of them is symmetric. This holds for massive
   staggered quarks (N_t even), heavy Wilson quarks, and twisted-mass doublets with every bare mass, for SU(N), U(1) and other groups, for
   gluon weights per plaquette with positive character coefficients, and with an imaginary chemical potential.
2. For two flavours of Wilson quarks the spectral density of the Hermitian Wilson operator is symmetric in infinite volume, and the mean
   square of the flavour singlet pseudoscalar density has no negative limit. This excludes one of two scenarios that Azcoiti, Di Carlo and
   Vaquero derived for the Aoki phase in 2009, the one that their own simulations already made less likely. Their other scenario is not decided.

## How to run the programs (this does not verify the proofs)

The proofs do not use a computer. The programs use floating point arithmetic.

| program | what it does |
|---|---|
| `lattice.py` | common parts: random fields, quark operators, reflections |
| `identities.py` | random fields: determinant formula, complex conjugation, reflection, covariance, for all three kinds of quarks; one control that must fail |
| `transfer_toy.py` | gluon groups Z_2 and Z_3: sum over all fields against the transfer operator; the norm quotient, also for a real isospin chemical potential, where it is larger than 1 |
| `operators.py` | which observables are odd and which are even under the reflection of a space axis |
| `step_two.py` | the formulas behind the second step of the proof; the number of solutions of the slice equation in a box |
| `singlet.py` | a finite model with exact sums: the bound for the singlet density, the inequality between the two sources, the symmetry at bare mass -4 |
| `figure.py` | Figure 1 |

    shasum -a 256 -c SHA256SUMS               # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh verify.sh                              # about one minute; PY=... selects the interpreter

The programs overwrite `logs/`; rounding errors in the last digits may differ from the reference logs. Used here: Python 3.12, numpy 2,
matplotlib 3.
