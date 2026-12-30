/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.AtomicEquilibrium

/-!
# Checks of the definitions: an equilibrium state exists, and two wrong variants of the theorem fail

`atomic_state`: for electrons that do not hop and do not interact, with the energy `ε` for each electron, the product state is a state of the
infinite lattice in the sense of `LState`, it is periodic, and it is an equilibrium state in the sense of `IsEquilibrium`.  Its mean charge is
`2 / (1 + e^{βε})` at every site.  So the definitions are not empty, and
* `variant_without_bipartite_false`: part (a) is false if the assumption on the sublattices is dropped;
* `variant_charge_one_false`: part (b) is false with the conclusion of part (a).
-/

open Matrix Finset Filter Topology
open NormedSpace (exp)
open scoped ComplexConjugate ComplexOrder Kronecker

namespace NoHallState

/-- **Part (a) is false without the assumption on the sublattices.** -/
theorem variant_without_bipartite_false : ¬ ∀ (d n : ℕ), d ≤ 2 → ∀ (M : LatticeModel d n) (sub : Site d n → Bool),
    (∀ k x, sub (shift k x) = sub x) → FormNonneg M.W → ∀ β : ℝ, 0 < β → ∀ ω : LState d n, ω.Periodic → IsEquilibrium M.HR β ω →
    ∀ x y : Site d n, sub x = sub y → ω.bond x y = if x = y then 1 else 0 := by
  intro h
  have h1 := h 2 1 le_rfl (atomicModel 2 1 1) (fun _ => true) (fun _ _ => rfl) (fun V v => by simp [atomicModel]) 1 one_pos _
    (atomic_periodic _) (atomic_equilibrium 1 1).1 ⟨0, 0⟩ ⟨0, 0⟩ rfl
  rw [atomic_charge, if_pos rfl, Complex.ofReal_eq_one, div_eq_one_iff_eq (by positivity)] at h1
  have h2 : Real.exp (-(1 * 1)) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  linarith

/-- **Part (b) is false with the conclusion of part (a).** -/
theorem variant_charge_one_false : ¬ ∀ (d n : ℕ), d ≤ 2 → ∀ (M : LatticeModel d n) (μ : Site d n → ℝ),
    (FormNonneg fun x y => -M.W x y) → ∀ β : ℝ, 0 < β → ∀ ω : LState d n, ω.Periodic → IsEquilibrium (M.HA μ) β ω →
    ∀ x y : Site d n, ω.bond x y = if x = y then 1 else 0 := by
  intro h
  have h1 := h 2 1 le_rfl (atomicModel 2 1 0) (fun _ => -1) (fun V v => by simp [atomicModel]) 1 one_pos _
    (atomic_periodic _) (atomic_equilibrium 1 1).2 ⟨0, 0⟩ ⟨0, 0⟩
  rw [atomic_charge, if_pos rfl, Complex.ofReal_eq_one, div_eq_one_iff_eq (by positivity)] at h1
  have h2 : Real.exp (-(1 * 1)) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  linarith

end NoHallState
