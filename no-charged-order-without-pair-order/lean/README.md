# No charge-4e, triplet or d-wave order without on-site pair order: proofs in Lean 4

This folder contains formal proofs of the theorems of the paper for the attractive Hubbard model with equal spin populations.
**Read `NoChargedOrder/Main.lean` first.** It contains the statements; its header lists the few definitions that a reader has to check.

## The model and the states

Lambda is any finite set of sites. A configuration is a pair of subsets (sites with an up electron, sites with a down electron); operators are complex matrices between configurations.
c_(x,up) and c_(x,down) are written down as matrices with the signs of the electrons; the canonical anticommutation relations are proved (`car`). With b_x = c_(x,down) c_(x,up)

    H = sum_(x,y) ( A_xy c*_(x,up) c_(y,up) + conj(A_xy) c*_(x,down) c_(y,down) ) - sum_x U_x n_(x,up) n_(x,down) - sum_(x != y) J_xy b*_x b_y

with a Hermitian matrix A (hopping on any graph, chemical potential, disorder), U_x >= 0 and J_xy = J_yx >= 0. For real A and J = 0 this is the usual attractive Hubbard model; for complex A the two spins feel opposite
fluxes, a flux that acts alike on both spins is not covered. <X> = Tr(rho X)/Tr(rho) on the whole Fock space, G(y,x) = <b*_y b_x>, and rho is one of the states (`IsState`)

* (a) exp(-beta H) for any 0 < beta < infinity,
* (b) the limit T -> infinity of the normalised state exp(-TH) (B*)^m |0>, B = sum_x b_x, 1 <= m <= number of sites. `ground_state` proves that the limit exists, is an eigenvector of H with m up and m down electrons, and that
  no eigenvector with these numbers has a lower energy. If this lowest level is degenerate, the theorems are about this ground state and not about the others.

## The paper and Lean

| paper | theorem in `Main.lean` | not in Lean |
|---|---|---|
| G real, symmetric, 0 <= G <= 1 | `pair_correlation` | |
| (1.2), one electron; (1.3), a pair of any shape; (1.4), a quartet | `hubbard_one_electron`, `hubbard_electron_pair`, `hubbard_quartet` | |
| Theorem 2.1, groups of k pairs, with k! and the product with r; zeros | `hubbard_groups`, `hubbard_groups_ground` (state (b), r includes m), `hubbard_groups_zeros` | the remark on real or complex weights |
| Theorem 2.2, products of annihilation operators, permanents, p^p/p! | `hubbard_products`, `hubbard_pairs`; Gurvits' inequality is proved in `Gurvits.lean` | that the correlation is zero for different numbers |
| Theorem 2.3, every local operator | `hubbard_local_operators` with the explicit constant `Cst r`, `hubbard_monomials` with (K^K K'^K')^(1/2) | |
| Corollary 2.4, no charged order without on-site pair order | `hubbard_order_finite`, `no_charged_order`; examples `no_quartet_order`, `no_triplet_order`, `no_shaped_pair_order` (d-wave included) | the comparison of this order with the largest eigenvalue |
| (2.2), form factor | `hubbard_form_factor` | |
| Corollary 2.5, decay | `hubbard_decay` | that the factor two for single electrons cannot be lowered |
| Lemma 4.1 (iii), ground state | `ground_state` | uniqueness for real hopping on a connected graph (the paper cites Lieb); counterexamples in degenerate levels |
| Corollary 2.6, repulsive model at half filling | | all of it |
| Remarks on imaginary time and on fixed numbers at positive temperature, Table 1, figure | | all of it |

"No order" means: for a sequence of such systems with number of sites V -> infinity, each with its own A, U, J and its own state, if V^(-2) sum_(x,y) G(y,x) -> 0 then V^(-2) sum_(x,y) |<O*_y O_x>| -> 0. O_x is an operator of norm at
most one on a region with at most r sites, no site lies in more than r regions, and all O_x remove p up and q down electrons, (p,q) not (0,0). It is **not** proved that pairs order, and so not that the model is a superconductor.

## The proof

1. `Car`, `Flow`: fermion operators; exponentials of quadratic operators act on them by a linear map M. If 1 + M is onto, the trace is not zero (without a determinant). `Stable`, `Gate`: polynomials without zeros in a half plane; the step of Lieb and
   Sokal; a quantitative form of Hurwitz' theorem; real negative zeros give the bound with the binomial coefficients.
2. `Fock`, `Mirror`: the matrices; positivity under the exchange of the spins and Schwarz's inequality. `Trotter`, `Model`, `Gen`: the Hamiltonian, exp(-beta H) as a limit of products, the generating function.
3. `State`, `Words`, `Groups`, `Mono`, `Local`, `Order`, `Examples`: from here on only five properties of a state are used (`PairState`); (1.2) to (1.4), Theorems 2.1 and 2.3, Corollary 2.4.
4. `Extract`, `Ground`, `GroundState`: state (b) has these properties. `Gurvits`, `Pure`: Theorem 2.2. `Extra`, `Main`: the rest and the statements for both states.

## Axioms and checks

`NoChargedOrder/Axioms.lean` prints the definitions, the main statements and the axioms; `axioms.txt` is its output. All theorems named above depend on `propext`, `Classical.choice` and `Quot.sound` only, the three standard axioms. There is no `sorry`
and no `native_decide`.

* `Instances.lean` applies every theorem to a concrete system: two sites, hopping -1, site energies -1, U = 4, J = 1/2, beta = 1, and the ground state with m = 1. It gives a sequence of systems that satisfies all hypotheses of `no_charged_order`, so these are not
  contradictory. For one site with A = 0 and beta = 1 it computes G = e^U/(3 + e^U) and <n_up> = (1 + e^U)/(3 + e^U) from the definitions and proves that (1.2) holds there if and only if U >= 0: the sign of the attraction is the right one. It also goes through
  all constants of the package: its 854 theorems use no axiom apart from the three (two auxiliary functions made by the compiler are marked unsafe; no theorem uses them).
* `NoChargedOrder/Check.lean` proves that two wrong variants are false: (1.4) with 1/2 in the place of 2, and (1.2) without the square.
* An AI system that had not written these files compared the definitions and the statements with the paper, typed the definitions into a program, and compared them with other matrices for the electrons on two and three sites. The same flux for both spins, U < 0,
  J < 0 and the bound of Theorem 2.1 without k! violated the inequalities on two to four sites, as they should. No human specialist has read the statements or the proofs.
* On 31 December 2026 the 25 files of `NoChargedOrder/` were rebuilt from an empty folder on a second computer (Linux). The build finished without an error and printed the same axioms. `leanchecker`, a program that comes with Lean and replays
  all declarations, accepted all 25 files. `nanoda`, a proof checker written in Rust independently of the kernel of Lean, checked 70,177 declarations without a type error (its only message is that it does not print the axioms).
  `Instances.lean` was compiled on the Mac only.

## How to compile

Lean 4.35.0 and Mathlib v4.35.0, commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (fixed in `lean-toolchain` and `lake-manifest.json`). With [elan](https://github.com/leanprover/elan) installed, in this folder:

    lake exe cache get                                                   # downloads the compiled Mathlib, several GB
    lake build                                                           # 25 files; at most 7.5 GB of memory for one file
    lake env lean NoChargedOrder/Axioms.lean | diff - axioms.txt          # no output
    lake env lean Instances.lean

The compiler prints warnings about style; they do not matter.

## Licence

Copyright (c) 2026 Arhan Canli. The files in this folder are released under the Apache License 2.0, the licence of Mathlib; see `LICENSE`.
