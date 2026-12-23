# Condensation of hard-core bosons at every density, checked in Lean 4

This folder contains the formal proof described in Section 11 of the paper. The Hamiltonian on the periodic lattice (Z/L)^3 with V = L^3 sites is

    H = - sum over pairs {x,y} of nearest neighbours of (a*_x a_y + a*_y a_x)

for bosons with hard cores: at most one boson at each site. This is the spin-1/2 XY magnet at fixed magnetisation. The density is rho = N/V.

* If L^2 rho (1 - rho) >= 10^10, then in every ground state of N bosons the largest eigenvalue of the one-particle density matrix <a*_x a_y>, divided by V,
  is at least rho (1 - rho)/100.
* If 2 * 10^10 L <= N <= L^3/2, it is at least rho/200: at least one particle in 200 belongs to the condensate, also if the density tends to zero as L grows.

The first hypothesis implies L >= 200000. This number is an artefact of the proof: it comes from crude boundary terms in the count of momenta.

## What is not here

The constant 0.09 of the paper, positive temperature, a prescribed field, chemical potential or mean density, two dimensions, higher spins, electron pairs, the superfluid
stiffness. The formal proof does not check Theorems 2.1 and 2.2 of the paper.

## Credit

The two-copy fold, the opposite phases, the uniform twist, which bounds a weighted sum over all modes, and the inequality <n_x n_y> >= rho^2 - <a*_x a_y>^2 are due to K. Misaki
(Ground-state Bose-Einstein condensation and optical Drude weight at all densities in the square-lattice hard-core Bose gas, hexagonmath.org 2612.04243). The fold for bosons with
on-site repulsion, which is the road taken here (soft cores first, then the limit of infinite repulsion), is due to I. D'Ambrosio (Bose-Einstein condensation implies static
superfluidity in the Bose-Hubbard model, doi:10.5281/zenodo.25542902).

A Lean 4 formalization of condensation at all densities in two dimensions was published before this one: K. Misaki, version 1.0.0, 19 December 2026,
doi:10.5281/zenodo.25408317. Its files are neither used nor checked here.

`HardCore/Textbook.lean` and `Control.lean` were written by an AI system that had not taken part in the proof, while it checked the proof.

## Where to begin

Read `HardCore/Textbook.lean` up to the heading "2. The operators": matrices over the occupation numbers, H as a sum over the edges of the cubic lattice, ground states as
normalised eigenvectors with the lowest eigenvalue for N particles, the largest eigenvalue of the one-particle density matrix. Then compare the statements in `axioms.txt`:

* `Textbook.condensation`, `Textbook.dilute`: the two statements above;
* `Textbook.thermodynamic`: if L tends to infinity and N/L^3 to rho with 0 < rho < 1, then for every c < rho (1 - rho)/100 the condensate has at least the density c in all large boxes;
* `Textbook.not_empty`: the hypothesis holds for L = 200000 at half filling, and a ground state exists;
* `Textbook.three_false`, `Textbook.no_hopping_false`: the statement is false with the constant 3, and without hopping.

`HardCore/Statement.lean` says the same in a shorter form, with states as functions on the finite sets of occupied sites and `cond` = V^-2 sum_(x,y) <a*_x a_y>
(`HardCore.condensation`, `HardCore.dilute`, `HardCore.everyDensity`). `Textbook.ground_iff` and `Textbook.cond_largest` prove that both forms agree; for these ground
states V times `cond` is the largest eigenvalue of the one-particle density matrix.

What follows `:= by` is proof and need not be read. Lean checks that the proofs prove the statements. That the statements say what the words above say has to be checked by a reader.

## How to compile

Lean 4.35.0 and Mathlib v4.35.0, commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (fixed in `lean-toolchain` and `lake-manifest.json`).
With [elan](https://github.com/leanprover/elan) installed, in a new terminal and in this folder:

    lake exe cache get        # downloads the compiled Mathlib, several GB
    sh build.sh               # compiles the files, compares the output with axioms.txt, runs the control; last line: DONE

If you already have a Lean project with exactly this Mathlib, `sh build.sh PATH_TO_THE_PROJECT` uses it and writes nothing there. Measured on a laptop: 25 minutes for the 26 files, the comparison and the control, one after the
other, with two threads and other programs running; at most 6.2 GB of memory.
The compiler prints warnings about style; they do not matter.

## Axioms

`Check.lean` prints the definitions, the statements and the axioms; `axioms.txt` is its output. All theorems named above depend on `propext`, `Classical.choice` and
`Quot.sound` only, the three standard axioms of Lean and Mathlib. There is no `sorry` and no `native_decide`. The two finite sums (`cert_low` and `cert_high` in
`HardCore/Blocks.lean`, 110592 integers each) are evaluated by the kernel of Lean itself; no compiled code is trusted.

## Control

`Control.lean` gives four theorems with their proofs directly to the kernel: `condensation` and `cert_low` unchanged, `condensation` with 3 instead of 1/100, and `cert_low` with a
bound that is smaller by one. The kernel has to accept the first two and to refuse the other two; `build.sh` checks this.

## Second check

    sh recheck.sh             # after build.sh; with PATH_TO_THE_PROJECT as above; last line: DONE

replays all declarations of these files with `leanchecker`, one module per run, and checks the main theorems with everything they depend on, Mathlib included, with
`nanoda`, a proof checker written in Rust independently of Lean's kernel. Both programs come with the Lean toolchain. For these files `leanchecker` accepted
all 26 modules, and `nanoda` reports: `Checked 63344 declarations with no typechecker errors`. Both together took 23 minutes on the same laptop; at most 7.4 GB of memory.
Mathlib itself is not replayed with `leanchecker`; `nanoda` checks the part of it that the theorems use.

## Files

| file in `HardCore/` | content | section of the paper |
|---|---|---|
| `Statement` | definitions and statement, Mathlib only | 11.1 |
| `Exchange`, `Correlation` | soft cores: sign of the ground state of two copies in the folded basis; the inequality for <n_x n_y> | 3 |
| `Space`, `Limit`, `Unique`, `Facts` | hard-core states; the limit U -> infinity; uniqueness and symmetry of the ground state; the second-order inequality for hard cores | 11.3, step 1 |
| `Comm`, `Modes`, `Twist` | commutators, chemical potential, energy of the state with equal amplitudes; momentum modes and sum rules; the uniform twist and the sum of the cubes | 11.3, steps 1 and 2 |
| `Lattice`, `Blocks`, `Sums` | the two lattice sums | 11.3, step 4 |
| `Final`, `Main` | the inequalities in the density; exchange of particles and holes; the theorems for `Statement` | 11.3, steps 3 and 5 |
| `Sanity`, `Textbook` | tests of the definitions; the theorems with the usual definitions | 11.1, 11.2 |

The nine files in `BoseHubbard/` (Fock space, positivity, the Bose-Hubbard model on a graph, folding, convexity, second order, the torus) are unchanged copies from the formal proof
`bose-hubbard-two-phases/lean` of the same author.

`logs/` contains the output of `build.sh`, of the control and of `recheck.sh` for the files in this folder.

## Licence

Copyright (c) 2026 Arhan Canli. The files in this folder are released under the Apache License 2.0, the licence of Mathlib; see `LICENSE`.
