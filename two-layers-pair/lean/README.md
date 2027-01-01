# Pairing of holes in two layers coupled by exchange only: Theorem 1 in Lean 4

Theorem 1 of the paper is proved in Lean 4 with Mathlib for the layers described here. The definitions are in `BPModel.lean` (electron operators of one layer: `BPFock.lean`), the statements in `BPMain.lean` and `BPSpin.lean`. `axioms.txt` shows all definitions and statements on a few pages.

## The model

Lambda is any finite set of sites (its linear order only fixes signs). One layer has as basis the pairs of subsets of Lambda (sites with an up electron, sites with a down electron), two layers the pairs of such pairs. All operators are complex matrices. c_(x,l,s) removes the electron with spin s on site x of layer l, with the usual signs; `cc_car` proves the anticommutation relations for all electrons of both layers. n_x and S_x are formed from these operators.

    h = sum_(x,y) A_xy sum_s c*_(x,s) c_(y,s) + sum_x U_x n_(x,up) n_(x,down) + sum_(x,y) ( K_xy S_x.S_y + V_xy n_x n_y )
    H = h(layer 1) + h(layer 2) + sum_x ( J_x S_x1.S_x2 + W_x n_x1 n_x2 )

A, K, V are real and symmetric and U is real, all of any sign; they may depend on the site, but are the same in both layers. Sums over (x,y) run over all ordered pairs, so a bond counts twice, and A_xx is a site energy. J_x >= 0, W_x <= 0 (`Params.Good`). No electron moves between the layers.

E(N1,N2) (`energy`) is the infimum of <psi, H psi> over all normalised psi with N1 electrons in layer 1 and N2 in layer 2. E_tJ(N1,N2) (`energyTJ`) is the infimum over those psi that in addition vanish under n_(x,up) n_(x,down) for every site of both layers. V is the number of sites. Theorems on energies assume N1, N2 <= 2V (t-J: <= V); otherwise there is no such state.

## The theorems

| theorem | statement |
|---|---|
| `Ham_isHermitian`, `Ham_number` | H is Hermitian and commutes with the number of electrons of each layer |
| `energy_attained`, `energyTJ_attained` | the infimum is a minimum |
| `energy_eigenvalue` | E(N1,N2) is the lowest eigenvalue of H with an eigenvector with N1 and N2 electrons |
| `state_bound` | all J_x > 0, all W_x < 0, every normalised psi with N1 and N2 electrons: E(N1,N1) + E(N2,N2) + (N1-N2)^2 / sum_x 1/abs(W_x) + sum_a <S^a>^2 / sum_x 1/J_x <= 2 <psi, H psi>, where S^a, a = 1, 2, 3, is the total spin of both layers |
| `state_boundTJ` | the same with E_tJ, for psi without doubly occupied sites |
| `state_bound_spin` | as `state_bound`, for W_x <= 0 and without the term with (N1-N2)^2 |
| `pairing`, `pairingTJ` | E(N1,N1) + E(N2,N2) <= 2 E(N1,N2), for J_x >= 0, W_x <= 0 |
| `pairing_gap`, `pairingTJ_gap` | the same with (N1-N2)^2 / sum_x 1/abs(W_x) added on the left, if all W_x < 0 |
| `pair_binding_nonneg`, `pair_binding_pos` | 2 E(N,N+1) - E(N,N) - E(N+1,N+1) is >= 0; it is > 0 if all W_x < 0 and there is a site |
| `tJ_binding` | two t-J layers on any finite graph, hopping t and exchange J' inside the layers of any sign, J (S_1.S_2 - n_1 n_2 / 4) on every rung, J > 0: the binding is at least J/(4V) |
| `spin_gap` | as `state_bound_spin`, for psi with S^z = m: the term is m^2 / sum_x 1/J_x |
| `ground_state_spin` | all J_x > 0: <S^a> = 0 in every ground state with N1 = N2 |
| `pairing_abstract`, `lowest_state` | the inequality for matrices, without electrons |

## Differences from the paper

* In the paper h is any selfadjoint operator that commutes with the number of electrons and with time reversal. In Lean h has the form above. Spin-orbit terms, complex hopping, and forces between three or more electrons are not included. `pairing_abstract` needs no condition on h, and `lowest_state` only the symmetry under time reversal, but their use for electrons with a general h is not written out.
* In the paper a fraction counts as 0 if one of its J_x or W_x is 0. In Lean these cases are separate theorems: `state_bound_spin`, `pairing_gap`, `pairing`. For t-J layers the spin term is proved only if all W_x < 0.
* In the paper the t-J Hamiltonian acts on the space without doubly occupied sites. In Lean E_tJ is the minimum of <psi, H psi> over the vectors of this space; that it is an eigenvalue of the restricted operator is not stated.
* In the paper the tensor product of the layers is used without signs, with a short reason. In Lean the signs are written down and the tensor form is derived (`Ham_eq`).
* <psi, H psi> is defined as a real part; H is Hermitian, so nothing is lost.

**Not in Lean:** that no ground state has an odd number of electrons; total spin 0 of the ground states (only that its expectation is 0); the version with energies per rung; every temperature (d); uniqueness (Lemma 1); Theorems 2 to 5, Table 1 and the programs. So there is no formal proof of a binding that stays positive when the number of sites grows. Order of the pairs and a critical temperature are not proved in the paper either.

## The proof

`BPTrace`: for a matrix M with absolute values L = (MM*)^(1/2), R = (M*M)^(1/2), the trace inequality with its remainder. `BPAbstract`: the inequality for matrices. `BPMirror`: vectors of two equal systems as matrices. `BPFock`: one layer, taken from the paper `no-charged-order-without-pair-order`. `BPModel`: two layers, H, sectors, energies. `BPReversal`: time reversal. `BPSectors`, `BPMain`, `BPEigen`, `BPSpin`: the theorems.

## Axioms and checks

* `Axioms.lean` prints the definitions, the statements and the axioms and goes through all constants of the ten files; `axioms.txt` is its output. The theorems depend on `propext`, `Classical.choice` and `Quot.sound` only, the three standard axioms. There is no `sorry` and no `native_decide`.
* On 1 January 2027 the ten files were compiled from an empty folder with `build.sh` (Mac, arm64). `leanchecker`, a program that comes with Lean and replays all declarations in its kernel, accepted all ten files.
* The hypotheses can be met: `tJ_good` gives systems with J > 0 that satisfy them, and `energy_attained`, `energyTJ_attained` give states in every sector.
* The files were written by AI systems. Another AI system, which had not written them, compared the definitions and statements with the paper. No human specialist has read them.

## How to compile

Lean 4.35.0 and Mathlib v4.35.0, commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (fixed in `lean-toolchain` and `lake-manifest.json`). With [elan](https://github.com/leanprover/elan) installed, in this folder:

    lake exe cache get        # downloads the compiled Mathlib, several GB
    sh build.sh               # about two minutes; the last line must begin with RESULT OK

## Licence

Copyright (c) 2026, 2027 Arhan Canli. The files in this folder are released under the Apache License 2.0, the licence of Mathlib; see `LICENSE`.
