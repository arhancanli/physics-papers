/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Two copies of hard-core bosons with hopping between the copies: the statements

This file needs only Mathlib and contains every definition.

Matter: hard-core bosons (at most one on every site) on a finite graph with the sites `V` and the bonds `B`; the bond `b` joins the
sites `s b ≠ t b` (several bonds may join the same two sites).  Real site potentials `μ x`, a real phase `A b` on every bond.
Two copies: the sites are `(x, 0)` and `(x, 1)`; a boson may hop inside its copy or to the other one, with the amplitudes `U b a c`.
-/

open scoped Matrix ComplexOrder

namespace TwoCopies

variable {W V B : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype B]

/-- The matrix that removes a boson at the site `x`, in the basis of the occupation numbers `n : W → {false, true}`. -/
def S (x : W) : Matrix (W → Bool) (W → Bool) ℂ :=
  Matrix.of fun m n => if n x = true ∧ m = Function.update n x false then 1 else 0

/-- One copy: `H(A) = - ∑_b ( e^{iA_b} S⁺_x S⁻_y + e^{-iA_b} S⁺_y S⁻_x ) - ∑_x μ_x n_x`, `b` from `x` to `y`, `n_x = S⁺_x S⁻_x`. -/
noncomputable def H (s t : B → V) (μ : V → ℝ) (A : B → ℝ) : Matrix (V → Bool) (V → Bool) ℂ :=
  -∑ b : B, (Complex.exp (Complex.I * A b) • ((S (s b))ᴴ * S (t b)) + Complex.exp (-(Complex.I * A b)) • ((S (t b))ᴴ * S (s b)))
    - ∑ x : V, (μ x : ℂ) • ((S x)ᴴ * S x)

/-- Two copies: `K(U) = - ∑_b ∑_{a,c} ( U_b(a,c) S⁺_{x,a} S⁻_{y,c} + h.c. ) - ∑_x μ_x (n_{x,0} + n_{x,1})`, `b` from `x` to `y`.
For `U_b = 1` for all `b` these are two copies of `H(0)` that do not see each other. -/
noncomputable def K (s t : B → V) (μ : V → ℝ) (U : B → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ :=
  -∑ b : B, ∑ a : Fin 2, ∑ c : Fin 2, (U b a c • ((S (s b, a))ᴴ * S (t b, c)) + star (U b a c) • ((S (t b, c))ᴴ * S (s b, a)))
    - ∑ x : V, ∑ a : Fin 2, (μ x : ℂ) • ((S (x, a))ᴴ * S (x, a))

/-- The lowest eigenvalue of a matrix. -/
noncomputable def E {n : Type} [Fintype n] (M : Matrix n n ℂ) : ℝ := sInf {e : ℝ | ∃ v : n → ℂ, v ≠ 0 ∧ M *ᵥ v = (e : ℂ) • v}

/-- `M` is a contraction: `|M v| ≤ |v|` for every `v`. -/
def Con (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop := ∀ v : Fin 2 → ℂ, ∑ a, ‖(M *ᵥ v) a‖ ^ 2 ≤ ∑ a, ‖v a‖ ^ 2

/-- **Partition function.**  For all contractions `U_b` and all `β > 0`: `Tr e^{-βK(U)} ≤ Tr e^{-βK(1)}`. -/
def TraceInequality : Prop := ∀ (V B : Type) [Fintype V] [DecidableEq V] [Fintype B] (s t : B → V) (μ : V → ℝ)
  (U : B → Matrix (Fin 2) (Fin 2) ℂ), (∀ b, s b ≠ t b) → (∀ b, Con (U b)) → ∀ β : ℝ, 0 < β →
  (Matrix.trace (NormedSpace.exp (-(β : ℂ) • K s t μ U))).re ≤ (Matrix.trace (NormedSpace.exp (-(β : ℂ) • K s t μ fun _ => 1))).re

/-- **Ground state.**  For all contractions `U_b`: the lowest eigenvalue of `K(U)` is at least twice the lowest eigenvalue of `H(0)`. -/
def EnergyInequality : Prop := ∀ (V B : Type) [Fintype V] [DecidableEq V] [Fintype B] (s t : B → V) (μ : V → ℝ)
  (U : B → Matrix (Fin 2) (Fin 2) ℂ), (∀ b, s b ≠ t b) → (∀ b, Con (U b)) → 2 * E (H s t μ 0) ≤ E (K s t μ U)

/-! ### One copy in a field, compared with a state that has an order parameter -/

/-- A state: a density matrix.  The value of a matrix `X` in the state `ρ` is `Tr(ρX)`. -/
def IsState {n : Type} [Fintype n] (ρ : Matrix n n ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- **Comparison inequality.**  Let `φ` be a state with `φ(S⁻_x) = m` for all `x` (`m` real).  For every state `ρ` and every field `A`,
with `v_x = ρ(S⁻_x)`:  `ρ(H(A)) - E(0) + (φ(H(0)) - E(0)) ≥ (m²/2) ∑_b |v_x - e^{iA_b} v_y|²`. -/
def StateInequality : Prop := ∀ (V B : Type) [Fintype V] [DecidableEq V] [Fintype B] (s t : B → V) (μ : V → ℝ) (A : B → ℝ)
  (ρ φ : Matrix (V → Bool) (V → Bool) ℂ) (m : ℝ), (∀ b, s b ≠ t b) → IsState ρ → IsState φ → (∀ x, (φ * S x).trace = (m : ℂ)) →
  m ^ 2 / 2 * ∑ b, ‖(ρ * S (s b)).trace - Complex.exp (Complex.I * A b) * (ρ * S (t b)).trace‖ ^ 2 ≤
    (ρ * H s t μ A).trace.re - E (H s t μ 0) + ((φ * H s t μ 0).trace.re - E (H s t μ 0))

/-- The sites of the cubic torus of side `L`. -/
abbrev Site (L : ℕ) := Fin 3 → ZMod L
/-- The bond `(x, i)` goes from the site `x` to the site `x + e_i`. -/
abbrev Bond (L : ℕ) := Site L × Fin 3
/-- The end `x + e_i` of the bond `(x, i)`. -/
def tip {L : ℕ} (b : Bond L) : Site L := b.1 + Pi.single b.2 1
/-- The order of the vector `ψ`: `a₀ = L⁻³ ∑_{x,y} ⟨ψ, S⁺_x S⁻_y ψ⟩`. -/
noncomputable def order {L : ℕ} [NeZero L] (ψ : (Site L → Bool) → ℂ) : ℝ :=
  (star ψ ⬝ᵥ (∑ x, ∑ y, (S x)ᴴ * S y) *ᵥ ψ).re / L ^ 3

/-- **Comparison inequality on the cubic torus.**  `μ` is constant; `ψ` is a normalised ground state of `H(0)` with `N` particles and
`a₀ = order ψ > 0`.  For every state `ρ` and every field `A`, with `v_x = ρ(S⁻_x)`:
`ρ(H(A)) - E(0) + (12 + |μ|)/(2a₀) ≥ (a₀/(8L³)) ∑_b |v_x - e^{iA_b} v_y|²`. -/
def TorusInequality : Prop := ∀ (L : ℕ) [NeZero L] (μ : ℝ) (N : ℕ) (ψ : (Site L → Bool) → ℂ) (A : Bond L → ℝ)
  (ρ : Matrix (Site L → Bool) (Site L → Bool) ℂ), 2 ≤ L → star ψ ⬝ᵥ ψ = 1 →
  H Prod.fst tip (fun _ => μ) 0 *ᵥ ψ = (E (H (Prod.fst : Bond L → Site L) tip (fun _ => μ) 0) : ℂ) • ψ →
  (∑ x, (S x)ᴴ * S x) *ᵥ ψ = (N : ℂ) • ψ → 0 < order ψ → IsState ρ →
  order ψ / (8 * L ^ 3) * ∑ b : Bond L, ‖(ρ * S b.1).trace - Complex.exp (Complex.I * A b) * (ρ * S (tip b)).trace‖ ^ 2 ≤
    (ρ * H Prod.fst tip (fun _ => μ) A).trace.re - E (H (Prod.fst : Bond L → Site L) tip (fun _ => μ) 0) + (12 + |μ|) / (2 * order ψ)

end TwoCopies
