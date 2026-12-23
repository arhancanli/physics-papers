# The energy of a fixed twist of hard-core bosons, checked in Lean 4

This folder contains the formal proof described in Remark 5.2 of the paper. The Hamiltonian on the periodic cubic lattice (Z/L)^3 is

    H = - sum over pairs {x,y} of nearest neighbours of (a*_x a_y + a*_y a_x)

for bosons with hard cores: at most one boson at each site, no chemical potential. This is the spin-1/2 quantum XY magnet, H = -2 sum over {x,y} of (S1_x S1_y + S2_x S2_y).
E(phi) is the ground state energy, that is the lowest eigenvalue for all particle numbers together, when the boundary condition in one direction is twisted by the angle phi: a boson
that crosses one chosen plane gets the phase phi. The theorem:

    E(phi) >= E(0) + phi^2 L/500 - 5/2     for every even L >= 10^10 and every phi with |phi| <= pi, at temperature T = 0.

In words: twisting the boundary condition by an angle phi raises the ground state energy by at least phi^2 L/500 - 5/2. So a fixed twist costs an energy that grows in proportion to L,
with a constant that does not depend on the size. The twist may sit at one plane or be spread evenly over all planes; the lowest energy is the same.

This is the energy criterion for superfluidity of Lieb, Seiringer and Yngvason in its weak form: the right order phi^2 L from below, uniformly in the size; the limit and the exact
square law are not proved. Nothing is said about flow or a critical velocity.

* For phi^2 L <= 1250 the bound is empty (E(phi) >= E(0) is then better). So it gives nothing about the second derivative of E at phi = 0 for a given L.
* L >= 10^10 is an artefact of the proof: it comes from the estimate of one lattice sum.
* The constant is far from the truth: the paper proves 0.145 for large L, and the expected value is about 0.26.

## What is not here

The constant 0.145 of the paper; positive temperature; two dimensions; the energy for exactly half of the sites filled (the theorem is about the lowest energy of all particle numbers
together); the upper constant 0.289; the bounds for external gauge fields other than a twist; higher spins, staggered potentials, repulsion between neighbours; winding numbers.
The machine-checked statement covers d = 3 and T = 0. The results in two dimensions, at positive temperature and the constant 0.145 are proved on paper only.

The formal proof does not check the paper's own proof. It takes a shorter way, with a smaller constant:

1. Gaussian domination with a gauge field at T = 0, by reflections, with the matrix |Psi| of a state Psi (matrix between the two halves of the lattice). No traces, no Trotter formula.
2. Finite measurements: at every site, independently, one of the spin components 1 and 2 is measured weakly, each with probability 1/2, with two outcomes. The outcomes estimate the
   modes of the spin field. All means are finite sums and exact. This gives inequality (5.5) of the paper for every state, every gauge field and all real t_j.
3. For the twist the modes are plane waves, and what remains is the sum of 1/l_q over the momenta q. It is bounded by 0.27 L^3 and a term for the lowest momentum.

The comparison with the isotropic magnet (Section 4 of the paper), the Gaussian pointers (Proposition 5.1) and the proof of order (Section 6) are not used.

## The paper and Lean

| sentence in the paper | theorem in Lean | not in Lean |
|---|---|---|
| Abstract and Remark 5.2: L even, L >= 10^10, T = 0, \|phi\| <= pi: the twist raises the ground state energy by at least phi^2 L/500 - 5/2 | `Textbook.plane_twist` (twist at one plane), `Textbook.uniform_twist` and `XYT.twist_cost` (spread evenly) | |
| The twist may sit at one plane or be spread evenly | `Textbook.plane_eq_uniform`, for every even L and every real phi | |
| H = -2 sum (S1 S1 + S2 S2) over the pairs of neighbours; a_x = S^-_x | `Textbook.graph` (L >= 3), `Textbook.S_eq`, `Textbook.H_eq`, `Textbook.spin_half` | |
| Proposition 3.1, T = 0: H_A(h) >= E(0) | `XYT.gaussian_domination`, every dimension, L even | the trace inequality at positive temperature |
| E(0) <= E(A); the gradient energy of the means of S^- is a lower bound of the energy | `XYT.diamagnetic`, `XYT.energy_bound` | |
| (5.5) in Remark 5.2 | `XYT.Modes.master` | |
| Corollary 2.3: for d = 3 every limit point of [E(phi) - E(0)]/(phi^2 L) lies in [0.145, 0.289] | with weaker numbers `Textbook.per_length`: for every eps > 0 and all large even L, phi^2/500 - eps <= [E(phi) - E(0)]/L <= phi^2/2 | 0.145 and 0.289; d = 2 |
| Theorems 2.2 and 2.4 to 2.8, Propositions 2.1, 2.5 and 5.1, Sections 4 and 6 to 11 | | all of it |

## Credit

Reflection positivity and Gaussian domination: J. Froehlich, B. Simon and T. Spencer, Commun. Math. Phys. 50, 79 (1976); for quantum spins F. J. Dyson, E. H. Lieb and B. Simon,
J. Stat. Phys. 18, 335 (1978). The matrix |Psi| of a ground state: E. H. Lieb, Phys. Rev. Lett. 62, 1201 (1989). The criterion: E. H. Lieb, R. Seiringer and J. Yngvason, Phys. Rev. B 66,
134529 (2002). For infinitesimal twists a related result is due to I. D'Ambrosio, Bose-Einstein condensation implies static superfluidity in the Bose-Hubbard model, doi:10.5281/zenodo.25542902.

`XYTwist/Textbook.lean` and `Control.lean` were written by an AI system that had not taken part in the proof, while it checked the proof.

## Where to begin

Read `XYTwist/Textbook.lean` up to the heading "2. The operators" (Mathlib only): the matrices of one spin 1/2, the matrix of a spin at a site, H with an angle on every bond, the lowest
eigenvalue as the infimum of the set of real eigenvalues, the twist at one plane. Then compare the statements in `axioms.txt`:

* `Textbook.plane_twist`: the theorem above;
* `Textbook.low_eigen`: the infimum is an eigenvalue, and no normalised state has a smaller mean energy;
* `Textbook.not_empty`: at L = 10^10 and phi = pi the lower bound exceeds 10^8;
* `Textbook.too_large`, `Textbook.wrong_sign`, `Textbook.no_hopping`: with a constant above 1/2 in the place of 1/500 the statement is false, also with E(0) and E(phi) exchanged, and
  without hopping.

`XYT.twist_cost` says the same in the notation of the proof: `S x` is the matrix of a_x in the basis of the occupation numbers, `H A` the Hamiltonian with the gauge field A, and
`IsLowest K e` means that e is the smallest real eigenvalue of K.

What follows `:= by` is proof and need not be read. Lean checks that the proofs prove the statements. That the statements say what the words above say has to be checked by a reader.

## How to compile

Lean 4.35.0 and Mathlib v4.35.0, commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (fixed in `lean-toolchain` and `lake-manifest.json`).
With [elan](https://github.com/leanprover/elan) installed, in a new terminal and in this folder:

    lake exe cache get        # downloads the compiled Mathlib, several GB
    sh build.sh               # compiles the files, compares the output with axioms.txt, runs the control; last line: DONE

If you already have a Lean project with exactly this Mathlib, `sh build.sh PATH_TO_THE_PROJECT` uses it and writes nothing there. Measured on a laptop: 14 minutes for the 25 files, the comparison and the control,
one after the other, with two threads and other programs running; at most 6.3 GB of memory.
The compiler prints warnings about style; they do not matter.

## Axioms

`Check.lean` prints the definitions, the statements and the axioms; `axioms.txt` is its output. The theorems named above depend on `propext`, `Classical.choice` and `Quot.sound` only,
the three standard axioms of Lean and Mathlib. There is no `sorry` and no `native_decide`. One finite sum over closed walks on the lattice, `wgo_le` in `LatticeSum/PT2Walk.lean` (this statement needs no axiom at all),
and some small numbers are evaluated by the kernel of Lean itself; no compiled code is trusted.

## Control

`Control.lean` gives theorems with their proofs directly to the kernel: `twist_cost` unchanged and with 3 instead of 1/500; `wgo_le` unchanged, with the exact value of the sum as the
bound, and with that value minus one. The kernel has to refuse `twist_cost` with 3 and the bound that is too small by one, and to accept the other three; `build.sh` checks this.

## Second check

    sh recheck.sh             # after build.sh; with PATH_TO_THE_PROJECT as above; last line: DONE

replays all declarations of these files with `leanchecker`, one module per run, and checks the main theorems with everything they depend on, Mathlib included, with
`nanoda`, a proof checker written in Rust independently of Lean's kernel. Both programs come with the Lean toolchain. Status: compiled; second pass with leanchecker running.
Mathlib itself is not replayed with `leanchecker`; `nanoda` checks the part of it that the theorems use.

## Files

| file in `XYTwist/` | content | section of the paper |
|---|---|---|
| `Def` | the matrices of a spin at a site; the reflection inequality for matrices | 3, other proof |
| `Fold`, `Cut` | a state as a matrix between two halves; the lowest energy is smallest without field | 3, other proof |
| `Torus` | Gaussian domination on (Z/L)^d, L even | 3 |
| `Measure`, `Master` | the weak measurement at every site; inequality (5.5) | Remark 5.2 |
| `Final` | sum rules; E(A) - E(0) from the sum of 1/l_j | Remark 5.2 |
| `Plane`, `Twist`, `Line` | plane waves; the twist; the lattice sum of the twist; `twist_cost` | Remark 5.2 |
| `Textbook` | the theorem with the usual definitions; both forms of the twist; upper bound; false variants | 2.1, 2.2 |

The folder `LatticeSum/` proves one inequality about numbers, `Potts.LS.green_le_sharp`: for even L >= 10^10 the sum over all momenta q except 0 of 1/eps_q is at most 0.25287 L^3, where
eps_q = 2 sum_j (1 - cos(2 pi q_j/L)). It is `PT2Number.lean` with the 13 files it imports. They come from the formal proof `potts3d-jump/lean` of the same author (paper "Jumps of the
magnetisation and the energy in the three-dimensional Potts model with at least six states", version 2) and are unchanged; so they also contain definitions and theorems about the Potts
model, which are not used here.

`logs/` contains the output of `build.sh` and of the control for the files in this folder.

## Licence

Copyright (c) 2026 Arhan Canli. The files in this folder are released under the Apache License 2.0, the licence of Mathlib; see `LICENSE`.
