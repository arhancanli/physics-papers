# The gap 1/3 in the plane, checked in Lean 4

This folder contains the complete formal proof of a weaker form of the planar theorem of the paper "A uniform spectral gap for
lowest-Landau-level bosons with contact interaction, on tori and in the plane".

A state of N bosons is a symmetric polynomial psi in z_1, ..., z_N. The inner product is <z^a, z^b> = a_1! ... a_N! if a = b, and 0 otherwise.
The Hamiltonian is H = sum_(i<j) P_ij, where P_ij replaces z_i and z_j by (z_i + z_j)/2. This is the projector on relative angular
momentum 0 of the particles i and j, so the unit of energy is the energy of one pair in contact.

    For every N and every psi:  |H psi|^2 >= (1/3) <psi, H psi>.

Hence H has no eigenvalue strictly between 0 and 1/3, for any number of particles.

**Unit of length.** z = (x + iy)/(sqrt(2) l) with the magnetic length l. In this unit the inner product is the integral of
conj(f) g exp(-|z|^2) d^2z/pi over the plane for every particle, as in the paper.

**Not checked in Lean:**

* the constants 0.4725 (plane) and 0.4716 (tori) of the paper, and its certificates;
* any statement on tori or on the sphere;
* the last step from polynomials to the whole N-particle Hilbert space. It is short: H is bounded for fixed N, and the polynomials are
  dense. It is written out at the end of Appendix B of the paper.

An earlier Lean formalisation of a uniform gap for the same interaction on the square torus is due to spqlife,
https://doi.org/10.5281/zenodo.25147274 (13 December 2026). We have not checked it.

## Where to begin

Read `VZero/Plain.lean`. It states the theorem with polynomials of Mathlib only, without any definition of this project:

* `Plain.bare`: the inequality;
* `Plain.bare_eigenvalue`: an eigenvalue E, which may be complex, is 0 or real and at least 1/3.

`VZero/Final.lean` has the same theorem as `VZero.gap_third : VZero.Gap (1/3)`. The definitions `Fock`, `ip`, `Pr`, `Ham`, `Boson` and `Gap` are in
`VZero/Fock.lean` and `VZero/Pair.lean`; together they are about 20 lines.

`VZero/Sanity.lean` proves that the definitions mean what the words say. It imports the definitions only, not the theorem:

* `inner_monomial`: the inner product of two monomials;
* `Pr_eq_self_iff`, `Pr_rel`, `Pr_eq_zero_iff`: P_ij is the projector on relative angular momentum 0;
* `lau_boson`, `lau_ne_zero`, `lau_zero`: the Laughlin state is a non-zero state of N bosons with H psi = 0, for every N;
* `not_gap_one`, `not_gap_three`: `Gap c` is false for c > 1 (two particles) and for c > 3/4 (three particles).

What follows `:= by` is proof and need not be read. Lean checks that the proofs prove the statements. That the statements say what the words
above say has to be checked by a reader.

## How to compile

Lean 4.35.0 and Mathlib v4.35.0, commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (fixed in `lean-toolchain` and `lake-manifest.json`).

With [elan](https://github.com/leanprover/elan) installed, in a new terminal and in this folder:

    lake exe cache get        # downloads the compiled Mathlib, several GB
    sh build.sh               # compiles the files, compares the output with axioms.txt, runs the control; last line: DONE

If you already have a Lean project with exactly this Mathlib, `sh build.sh PATH_TO_THE_PROJECT` uses it and writes nothing there. `lake build`
also compiles the files, without the comparison and the control.

Measured on a laptop (Apple M5 Pro) in a clean copy of this folder: 19 minutes for the 30 files, one after the other, with two threads, a memory limit of 4000 MB
and other programs running. The compiler prints warnings about style and about old names of lemmas in Mathlib; they do not matter.

## Axioms

`Check.lean` prints the definitions, the statements and the axioms; `axioms.txt` is its output. For the theorem it says

    'VZero.gap_third' depends on axioms: [propext, Classical.choice, Quot.sound]

These are the three standard axioms of Lean and Mathlib; no other axiom occurs in the list. There is no `sorry` and no `native_decide`: the
finite part, inequalities between matrices of integers, is evaluated by the kernel (`decide +kernel`).

## Control

`Control.lean` repeats two conditions on the data word for word, and three with one number changed: the price A lowered to 70 per cent, the constant 2/5
in place of 1/3, the price B lowered to 70 per cent in the form of degree 6. `build.sh` checks that the compiler accepts the two and refuses the three.

## Second check

    sh recheck.sh             # after build.sh; with PATH_TO_THE_PROJECT as above

replays all declarations of these files with `leanchecker`, a program that comes with Lean. It accepted all 30 files, in 22 minutes on the same laptop.

## A second program for the finite data

    python3 -I -B check_data.py VZero/Data.lean

reads the numbers in `VZero/Data.lean` as text and checks, in exact fractions and with code of its own, that the squares are squares, the conditions on the
three-body coefficients, the forms at all total degrees n <= 47, and the constant. It evaluates the estimate for n >= 48 at 46 values of n only. It is not part of
the proof. Lean checks the same data independently of it. It uses one formula that it does not derive: the coefficient of a four-body term, `tc` in
`VZero/Cross.lean`. This formula is proved there (`gram_F`). With the prices A and B at 70 per cent the program refuses the data.

## Files

The steps are those of Appendix B of the paper.

| file in `VZero/` | content | step |
|---|---|---|
| `Fock`, `Sub`, `Mode` | the space of polynomials; derivatives, substitutions; one direction and its projector | setting |
| `Pair`, `Three` | the Hamiltonian, the reduction to one pair; one common particle | 1 |
| `Square`, `Cross` | the squares in normal order | 2 |
| `Gauss`, `Price`, `Average` | Gaussian integrals; density at one and at two points; the two prices | 3 |
| `Cert`, `Defs`, `Four`, `Form`, `Tail` | positive matrices of integers; the four-body form at each total degree | 4 |
| `Data`, `Blocks`, `Degrees1` to `Degrees9` | the numbers, written by a program, and their conditions, checked by the kernel | 2, 4, 5 |
| `Main`, `Final` | the sum of all parts; the theorem | 5 |
| `Sanity`, `Plain` | for the reader: what the definitions mean; the theorem with notions of Mathlib only | |

The numbers were found by a semidefinite program in floating point and then rounded. How they were found plays no role in the proof.
`logs/` holds the output of a clean build, of `leanchecker` and of `check_data.py`.

## Licence

Copyright (c) 2026 Arhan Canli. The files in this folder are released under the Apache License 2.0, the licence of Mathlib; see `LICENSE`.
