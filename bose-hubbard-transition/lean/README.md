# Bose-Einstein condensation in the Bose-Hubbard model, checked in Lean 4

This folder contains a complete formal proof of one case of Theorem 1.1 of the paper "Condensate and insulator in the Bose-Hubbard
model at the same integer density" (version 2, Section 11).

For L >= 30000 and 0 < U <= 5.5, every ground state of the Bose-Hubbard Hamiltonian

    H = - sum_x sum_(j=1,2,3) (a_x^* a_(x+e_j) + a_(x+e_j)^* a_x) + (U/2) sum_x a_x^* a_x^* a_x a_x

with exactly L^3 bosons on the torus (Z/L)^3 has more than 30 per cent of its particles in the state of momentum zero (more than 35 per
cent for U <= 4). This statement, with its complete proof, has been checked in Lean 4 with Mathlib; it uses only the three standard
axioms. The larger constants of Table 1, other densities, d = 2, the bound on the charge gap, positive temperature and the insulator
have not been checked in Lean.

**Where to begin.** `BoseHubbard/Plain.lean`: the theorem in about 20 lines that use notions of Mathlib only (`condensate_plain`, 30 per cent).

In Lean (file `BoseHubbard/Condensate.lean`; the names in braces are filled in by Lean):

```lean
theorem condensate {L : ℕ} [NeZero L] {U : ℝ} (hL : 30000 ≤ L) (hU : 0 < U) (hU0 : U ≤ 11 / 2)
    {ψ : Fock (Tor 3 L)} (hψ : IsGround L U (L ^ 3) ψ) : 30 / 100 < gamma0 ψ / (L : ℝ) ^ 3

theorem condensate_four {L : ℕ} [NeZero L] {U : ℝ} (hL : 30000 ≤ L) (hU : 0 < U) (hU0 : U ≤ 4)
    {ψ : Fock (Tor 3 L)} (hψ : IsGround L U (L ^ 3) ψ) : 35 / 100 < gamma0 ψ / (L : ℝ) ^ 3

theorem condensate' : ∃ s > (0 : ℝ), ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ U : ℝ, 0 < U → U ≤ 11 / 2 →
    (∃ ψ, IsGround L U (L ^ 3) ψ) ∧ ∀ ψ : Fock (Tor 3 L), IsGround L U (L ^ 3) ψ → s < gamma0 ψ / (L : ℝ) ^ 3
```

## What is not checked here

In Theorem 1.1 of the paper: `5.5 < U <= 9` at one particle per site, all other densities, `d = 2`, and the bound on the charge gap.
Also not checked: positive temperature (Theorem 1.2), the insulator (Theorem 1.3), and hence the existence of a transition
(Corollary 1.4). For these the paper and its programs are the only proof.

## What a human has to read

Lean checks that the proof proves the statement. That the statement says what the words above say has to be checked by a reader. There
are two ways.

*With Mathlib notions only.* The file `BoseHubbard/Plain.lean` states the theorem again (`condensate_plain`) without any definition of the other files:
states are polynomials in variables `X_x`, the inner product and the Hamiltonian are written out in about ten lines. Reading these lines
and the statement is enough.

*In the words of the paper.* Read the theorems above and these definitions, all in `BoseHubbard/Condensate.lean` except the first two, which are in `BoseHubbard/Torus.lean`:

```lean
abbrev Tor (d L : ℕ) := Fin d → ZMod L              -- the torus (ℤ/L)^d
def ev (j : Fin d) : Tor d L := Pi.single j 1       -- the unit vector e_j

/-- `H = -∑_x ∑_{j=1,2,3} (a_x^* a_{x+e_j} + a_{x+e_j}^* a_x) + (U/2) ∑_x a_x^* a_x^* a_x a_x` on the Fock space over `(ℤ/L)³`;
`cF x`, `dF x` are the annihilation and creation operators (`fock_ccr`, `adj_c`), without a bound on the occupation numbers. -/
noncomputable def Hbh (L : ℕ) [NeZero L] (U : ℝ) : Module.End ℂ (Fock (Tor 3 L)) :=
  -(∑ x : Tor 3 L, ∑ j : Fin 3, (dF x * cF (x + ev j) + dF (x + ev j) * cF x)) + ((U / 2 : ℝ) : ℂ) • ∑ x : Tor 3 L, dF x * dF x * cF x * cF x

/-- `ψ` is a ground state with `N` particles: `‖ψ‖ = 1` and `⟨ψ, H ψ⟩ ≤ ⟨φ, H φ⟩` for every normalised `φ` with `N` particles. -/
structure IsGround (L : ℕ) [NeZero L] (U : ℝ) (N : ℕ) (ψ : Fock (Tor 3 L)) : Prop where
  mem : ψ ∈ particles (Tor 3 L) N
  norm : ‖ψ‖ = 1
  least : ∀ φ ∈ particles (Tor 3 L) N, ‖φ‖ = 1 → (⟪ψ, Hbh L U ψ⟫_ℂ).re ≤ (⟪φ, Hbh L U φ⟫_ℂ).re

/-- `γ_0 = ⟨a_0^* a_0⟩ = ‖a_0 ψ‖²` with `a_0 = L^{-3/2} ∑_x a_x`: the number of particles with momentum zero. -/
noncomputable def gamma0 {L : ℕ} [NeZero L] (ψ : Fock (Tor 3 L)) : ℝ := ‖∑ x : Tor 3 L, cF x ψ‖ ^ 2 / (L : ℝ) ^ 3
```

`Fock ι`, `cF x`, `dF x` and `particles ι N` are the Fock space of bosons with the sites `ι` as modes, the annihilation operator `a_x`, the
creation operator `a_x^*`, and the space of the states with exactly `N` bosons. They are defined in `BoseHubbard/Fock.lean` through polynomials:
`a_x = ∂/∂z_x`, `a_x^*` = multiplication by `z_x`, and the monomials `∏ z_x^(n_x)` are orthogonal with squared norm `∏ n_x!`. One need not trust these
definitions. The file `BoseHubbard/Textbook.lean` proves the properties that determine the Fock space up to a unitary map: the canonical
commutation relations, `a_x^*` is the adjoint of `a_x`, there is a normalised state without particles that every `a_x` maps to zero, and the
creation operators generate the whole space from it (`fock_space`); and `particles ι N` is the eigenspace of `∑_x a_x^* a_x` for the
eigenvalue `N` (`mem_particles_iff`).

For `L >= 3` the sum over `x` and `j` runs once over each pair of nearest neighbours, and `(U/2) a_x^* a_x^* a_x a_x = (U/2) n_x (n_x - 1)`, as in
equation (1.1) of the paper.

## How to compile

Lean 4.35.0 and Mathlib v4.35.0, commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (fixed in `lean-toolchain` and `lake-manifest.json`).

With [elan](https://github.com/leanprover/elan) installed, in this folder:

    lake exe cache get        # downloads the compiled Mathlib, several GB
    sh build.sh               # compiles the files, compares the output with axioms.txt, runs the control; last line: DONE

If you already have a Lean project with exactly this Mathlib, `sh build.sh PATH_TO_THE_PROJECT` uses it and writes nothing there. `lake build` also
compiles the files, without the comparison and the control.

Measured on a laptop (Apple M5 Pro): 23 minutes for the 21 files one after the other, with two threads and other programs running;
the largest file needs 2.8 GB of memory. The compiler prints warnings about old names of lemmas in Mathlib; they do not matter.

## Axioms

`Check.lean` prints the definitions, the statements and the axioms; `axioms.txt` is its output. For the main theorems it says

    'BoseHubbard.condensate' depends on axioms: [propext, Classical.choice, Quot.sound]

These are the three standard axioms of Lean and Mathlib; no other axiom occurs in the list. There is no `sorry` and no `native_decide`: the numerical step, a sum of 110592
integers in `LatticeSum.lean`, is evaluated by the kernel.

## Control

`Control.lean` contains the last numerical step twice with the same proof: once as it is used (`U <= 5.5`), once with `U <= 1000`. The second statement
is false, by Theorem 1.3 (b) of the paper. `build.sh` checks that the compiler accepts the first and refuses the second.

## Second check

    sh recheck.sh             # after build.sh; with PATH_TO_THE_PROJECT as above

replays all declarations of these files with `leanchecker`, and checks the theorems `condensate_plain`, `condensate_four` and `condensate'` with
everything they depend on, down to the axioms, with `nanoda`, a proof checker written in Rust independently of Lean. Both programs come with the Lean toolchain. For these files
`nanoda` reports: `Checked 36217 declarations with no errors`.

## Files

| file in `BoseHubbard/` | content | section of the paper |
|---|---|---|
| `Fock`, `Variational`, `Positivity` | Fock space; lowest eigenvalue; operators with non-negative amplitudes | 2.1 |
| `Model` | the Hamiltonian on a finite graph, its ground state | 2.1 |
| `Folding`, `Tensor`, `Convexity` | two copies, opposite phases, strict convexity of the energy | 2.2 |
| `SecondOrder` | the second-order inequality | 3.1 |
| `Torus`, `Occupation`, `InfraredBound`, `Statements` | momentum modes, sum rule, the infrared bound | 3.2 |
| `SumRules` | chemical potential, particle number, kinetic energy | 3.3, 2.1 |
| `Moments`, `LatticeSum` | sums of `ε`, `ε²`, `1/ε` over the momenta | in place of 4.1, 4.2 |
| `Excluded35`, `Excluded30` | the excluded values of the condensate | 4.3 |
| `Continuity`, `Condensate` | continuity in `U`, the theorem | 4.3 |
| `Textbook`, `Plain` | for the reader: properties of the objects in the statement; the theorem with Mathlib notions only | |

The convexity and the second-order inequality are proved for every finite connected graph, with any site potential and with a repulsion that may
vanish at all sites but one.

## Licence

Copyright (c) 2026 Arhan Canli. The files in this folder are released under the Apache License 2.0, the licence of Mathlib; see `LICENSE`.
