# Tunnelling out of the hydrogen ground state in a slowly varying electric field: matching upper and lower bounds for the exponent

Arhan Canli

| file | content |
|---|---|
| `tunnelling-hydrogen-slow-field.pdf`, `tunnelling-hydrogen-slow-field.tex` | the paper (version 1, 25 December 2026) and its source |
| `programs/` | certificates for the computer-assisted inequalities, and floating-point tests; logs in `programs/logs/` |
| `verify.sh` | runs the certificates and a check of single formulas, and three controls that must fail |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Home of this folder: https://github.com/arhancanli/physics-papers/tree/main/tunnelling-hydrogen-slow-field

The proofs, the programs and the text were made by AI systems; no human specialist has checked them.

## The question

An electric field tilts the potential in which the electron of a hydrogen atom is bound, and the electron can tunnel out. In a constant field F
(atomic units) the rate is exp(-2/(3F)), up to a prefactor. In 1964 Keldysh computed how this exponent changes when the field oscillates,
F cos(omega t): 2/3 becomes (2/3) g(gamma) with an explicit function g of gamma = omega/F. What can be proved from the Schroedinger equation
of hydrogen?

## What the paper proves

One sentence: for the true three-dimensional hydrogen atom in a weak, slow field pulse (analytic in time, one highest peak F), the probability of leaving the
ground state is exp(-(2/3+o(1))/F), from above and from below, as F -> 0, omega/F -> 0 and F log(1/omega) -> 0; whether the electron ends up
free or in a very high level, and the lifetime over many cycles, are not settled.

"Loss" is the probability to have left the ground state (for an oscillating field: a dressed ground state, defined in the paper).

1. omega/F -> 0 and F log(1/omega) -> 0: the loss in one pulse, and the loss in one half cycle of F cos(omega t), is exp(-(2/3+o(1))/F),
   with matching bounds. After a pulse the levels 2 to n0 are exponentially less likely than the loss (Theorems 1.1 to 1.3).
2. Fixed gamma <= 9/4: the loss in one half cycle is at most exp(-((2/3) g(gamma) - o(1))/F), Keldysh's exponent (Theorem 1.4).
3. Fixed gamma <= 1.9: the loss in one half cycle is at least exp(-(2 Xi(gamma) + o(1))/F). The exponent 2 Xi is explicit, larger than
   (2/3) g(gamma) by at most gamma^6/10 (about 1.5 per cent at gamma = 1), and smaller than 2/3 (Theorem 1.5).

## What is not shown

- Loss is not ionisation. Excited levels count as loss. For one admissible pulse a floating-point computation finds about 19 per cent of the
  loss in the levels 4 to 14.
- No half-life and no lifetime: after n half cycles the upper bound contains a factor n^2, and there is no upper bound for the lifetime.
- At fixed gamma the lower exponent is not Keldysh's. The limits 9/4 and 1.9 belong to the method.
- No prefactors. It is not computed how small F has to be, so nothing is said about a given field in a laboratory.
- The field is uniform in space (dipole approximation) and classical, the nucleus is fixed, there is one electron without spin.

Closest other work: the exponent is due to Keldysh (1964) and Perelomov, Popov and Terent'ev (1966). For a one-dimensional zero-range atom the
exact exponent of the half-life, for every gamma, was announced by Bai on 24 December 2026, before this paper, at
https://github.com/OpenRSI-Foundation/physics-commons/issues/6851 (announcement read, proof not read). For hydrogen that question is stated at
https://github.com/OpenRSI-Foundation/physics-commons/issues/5761; this paper does not answer it.

## What is computer-assisted

Theorems 1.1 to 1.3 use no computer. Theorem 1.4 uses condition (A) of Section 6, one inequality between elementary functions on a rectangle.
Theorem 1.5 uses in addition the inequalities (C1) to (C4) of Section 9.

| program | what it does |
|---|---|
| `certify_small_gamma.py` | (C1) to (C4) for gamma <= 2/5, exact rational arithmetic |
| `certify_arb.py` | (A), and (C1) to (C4) for 2/5 <= gamma <= 19/10, ball arithmetic with closed formulas |
| `certify_riemann.c` | the same inequalities, written separately: one-sided Riemann sums with directed rounding, no closed formulas |
| `table_points.py` | the numbers of Table 1, ball arithmetic |
| `check_formulas.py` | floating-point check of single formulas (weighted identity of Section 2, weights, condition (B2) by brute force) |
| `figure.py` | coordinates of Figure 1 |
| `tests.sh` with `hydrogen3d.c`, `train1d.c`, `halfcycle1d.c`, `twolevel1d.c` | floating-point tests of Section 10, no part of a proof |

## How to run the programs

    shasum -a 256 -c SHA256SUMS               # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh verify.sh                              # about one minute, below 300 MB; ends with ALL CHECKS PASSED
    sh programs/tests.sh                      # a few minutes, below 30 MB; writes programs/logs/tests_*.log

What a successful run of `verify.sh` proves, if the programs, the compiler and the library python-flint work as specified:

- condition (A) of Section 6 on the whole rectangle (Gamma from 0 to 2.3, x from 0 to 1);
- the inequalities (C1) to (C4) of Section 9 for the pair of Proposition 9.2, for every gamma from 2/5 to 19/10; for gamma up to 2/5 the signs of
  the two polynomials to which Section 9 reduces (C1) and (C2);
- the twelve values of 2 Xi in Table 1.

What it does not prove: the theorems. Their proofs are on paper, no program checks them, and nothing is formalised in a proof assistant.
`check_formulas.py` and `programs/tests.sh` use floating point without error bounds and prove nothing. Three further runs contain a deliberate
mistake and must fail; `verify.sh` reports this as "fails, as it must".

`verify.sh` overwrites the logs with identical content. Used here: Python 3.12,
python-flint 0.9.0, numpy 2.5, Apple clang. `certify_riemann.c` needs a compiler that respects the rounding mode (option -frounding-math).
