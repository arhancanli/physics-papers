/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.Main
import NoHallState.Honeycomb

/-!
# The honeycomb lattice (graphene)

The Hubbard model on the honeycomb lattice with a repulsion between neighbours: hopping `t` between the three nearest neighbours,
`½ U ∑ (n_x - 1)²` on the sites and `V (n_x - 1)(n_y - 1)` on the bonds.  For `U ≥ 3V ≥ 0` its periodic equilibrium states have no Haldane mass at any
positive temperature (`graphene_no_haldane_mass`); for `V = 0` and every real `U` no current flows on any bond (`graphene_no_current`).
-/

open Matrix Finset
open scoped ComplexConjugate

namespace NoHallState

/-- The Hubbard model on the honeycomb lattice with a repulsion `V` between neighbours. -/
noncomputable def graphene (t U V : ℝ) : LatticeModel 2 2 where
  t := graT t
  W := graW U V
  range := 1
  t_symm := graT_symm t
  t_periodic := graT_shift t
  t_range _ _ h := graT_far fun h1 => absurd h1.near (not_le.2 h)
  W_symm := graW_symm U V
  W_periodic := graW_shift U V
  W_summable := graW_summable U V

/-- The two sublattices. -/
def subl (x : Site 2 2) : Bool := x.orb = 0

theorem fin2_eq : ∀ i j : Fin 2, (i = 0 ↔ j = 0) → i = j := by decide

theorem graphene_bip (t : ℝ) (x y : Site 2 2) (h : subl x = subl y) : graT t x y = 0 := by
  refine graT_far fun h1 => h1.orb ?_
  simp only [subl, decide_eq_decide] at h
  exact fin2_eq _ _ h

/-- The interaction is nonnegative for `U ≥ 3V ≥ 0`. -/
theorem graphene_form {U V : ℝ} (hV : 0 ≤ V) (hU : 3 * V ≤ U) : FormNonneg (graW U V) := by
  classical
  intro S v
  have h1 : ∀ x ∈ S, ∀ y ∈ S, (if x = y then U * v x ^ 2 else 0) - ((if Nb x y then V / 2 * v x ^ 2 else 0) + (if Nb x y then V / 2 * v y ^ 2 else 0))
      ≤ graW U V x y * v x * v y := by
    intro x _ y _
    by_cases h : x = y
    · subst h
      have : ¬ Nb x x := fun h => h.orb rfl
      rw [graW_self, if_pos rfl, if_neg this]
      exact le_of_eq (by ring)
    · by_cases h2 : Nb x y
      · simp only [graW_nb h2, if_neg h, if_pos h2]
        have := mul_nonneg hV (sq_nonneg (v x + v y))
        linarith [show V / 2 * v x ^ 2 + V / 2 * v y ^ 2 + V * v x * v y = V * (v x + v y) ^ 2 / 2 by ring]
      · simp only [graW_far h h2, if_neg h, if_neg h2]; simp
  refine le_trans ?_ (sum_le_sum fun x hx => sum_le_sum fun y hy => h1 x hx y hy)
  have h2 : ∀ x : Site 2 2, ∑ y ∈ S, (if Nb x y then V / 2 * v x ^ 2 else 0) ≤ 3 * (V / 2 * v x ^ 2) := by
    intro x
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_nbs_filter x S) (by positivity)
  have h3 : ∑ x ∈ S, ∑ y ∈ S, (if Nb x y then V / 2 * v y ^ 2 else 0) = ∑ x ∈ S, ∑ y ∈ S, (if Nb x y then V / 2 * v x ^ 2 else 0) := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => if_congr ⟨Nb.symm, Nb.symm⟩ rfl rfl
  have h4 := sum_le_sum fun x (_ : x ∈ S) => h2 x
  have h5 : ∑ x ∈ S, ∑ y ∈ S, (if x = y then U * v x ^ 2 else 0) = ∑ x ∈ S, U * v x ^ 2 :=
    sum_congr rfl fun x hx => by rw [sum_ite_eq, if_pos hx]
  have h6 : ∑ x ∈ S, 3 * (V / 2 * v x ^ 2) + ∑ x ∈ S, 3 * (V / 2 * v x ^ 2) ≤ ∑ x ∈ S, U * v x ^ 2 := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have := mul_le_mul_of_nonneg_right hU (sq_nonneg (v x))
    linarith
  simp only [sum_sub_distrib, sum_add_distrib]
  rw [h3, h5]
  linarith

/-- **Graphene does not become Haldane's crystal by itself.**  For the Hubbard model on the honeycomb lattice at half filling with hopping `t`,
repulsion `U` on the sites and `V` between neighbours, `U ≥ 3V ≥ 0`: in every periodic equilibrium state of the infinite lattice, at every temperature
`1/β > 0`, `∑_s ⟨c*_{xs} c_{ys}⟩ = 0` for all `x ≠ y` in the same sublattice (so the Haldane mass is zero), and every site has mean charge one. -/
theorem graphene_no_haldane_mass {t U V : ℝ} (hV : 0 ≤ V) (hU : 3 * V ≤ U) {β : ℝ} (hβ : 0 < β) {ω : LState 2 2} (hω : ω.Periodic)
    (he : IsEquilibrium (graphene t U V).HR β ω) (x y : Site 2 2) (hxy : x.orb = y.orb) : ω.bond x y = if x = y then 1 else 0 :=
  no_haldane_mass le_rfl (graphene t U V) subl (fun _ _ => rfl) (graphene_bip t) (graphene_form hV hU) hβ hω he x y (by rw [subl, subl, hxy])

/-- Without `V` the interaction is that of Hubbard. -/
theorem graW_onsite (U : ℝ) (x y : Site 2 2) : graW U 0 x y = if x = y then U else 0 := by
  by_cases h : x = y
  · rw [if_pos h, h, graW_self]
  · rw [if_neg h]
    by_cases h2 : Nb x y
    · exact graW_nb h2
    · exact graW_far h h2

/-- **No currents in graphene with an interaction on the sites**, attractive or repulsive, at half filling. -/
theorem graphene_no_current (t U : ℝ) {β : ℝ} (hβ : 0 < β) {ω : LState 2 2} (hω : ω.Periodic)
    (he : IsEquilibrium (graphene t U 0).HR β ω) (x y : Site 2 2) : (ω.bond x y).im = 0 :=
  no_current_hubbard le_rfl (graphene t U 0) subl (fun _ _ => rfl) (graphene_bip t) U (graW_onsite U) hβ hω he x y

end NoHallState
