import Doped.Colours

/-!
# A hop exchanges two colours
-/

open Finset
open scoped ComplexConjugate InnerProductSpace symmDiff
open PairOrder (Electrons occ hole)

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 4000

namespace Doped
open Slot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {L : ℕ} [NeZero L] {c : Orb L × Bool → H →L[ℂ] H} {vac : H}

section
variable (he : Electrons c vac)
include he

attribute [local irreducible] evens

/-! ### A hop exchanges the colours -/

theorem col_swap (v : Site L) {A' A : Finset Slot} (hA' : A' ∈ evens) : col c v (ec A') * swap c v A' A = swap c v A' A := by
  rw [swap_eq he, ← mul_assoc, col, if_neg (ec_ne A'), (siteFrame he v).mv_mul (evc_sub _) id hA', if_pos (mem_evc.mpr ⟨hA', rfl⟩), id, X_vacant he]

theorem swap_col (v : Site L) {A' A : Finset Slot} (hA : A ∈ evens) : swap c v A' A * col c v (ec A) = swap c v A' A := by
  have h := congrArg star (col_swap he v (A' := A) (A := A') hA)
  rw [star_mul, star_col he] at h
  have e : star (swap c v A A') = swap c v A' A := by rw [swap_eq he, swap_eq he, star_mul, star_star]
  rwa [e] at h

theorem hop_cols {v : Site L} {j : Fin 3} (h : v ≠ v + step j) : col c v 2 * hop c v j = hop c v j ∧ col c (v + step j) 1 * hop c v j = hop c v j ∧
    hop c v j * col c v 1 = hop c v j ∧ hop c v j * col c (v + step j) 2 = hop c v j := by
  set w := v + step j
  have cm : ∀ k A B, Commute (col c w k) (swap c v A B) := fun k A B => (on_col he w k).comm (on_swap he v A B) (at_disj h.symm)
  have cm' : ∀ k A B, Commute (swap c w A B) (col c v k) := fun k A B => (on_swap he w A B).comm (on_col he v k) (at_disj h.symm)
  have t1 : ∀ A : Finset Slot, site ∉ A → ec (A ∆ {site, fwd j}) = 2 := fun A hA => by rw [ec, if_pos ((toggle_mem _ _ _ _).mpr (by simp [hA]))]
  have t2 : ∀ B : Finset Slot, site ∈ B → ec (B ∆ {site, bwd j}) = 1 := fun B hB => by
    rw [ec, if_neg fun h => absurd ((toggle_mem _ _ _ _).mp h) (by simp [hB])]
  have t3 : ∀ A : Finset Slot, site ∉ A → ec A = 1 := fun A hA => by rw [ec, if_neg hA]
  have t4 : ∀ A : Finset Slot, site ∈ A → ec A = 2 := fun A hA => by rw [ec, if_pos hA]
  simp only [hop, mul_sum, sum_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine sum_congr rfl fun A hA => sum_congr rfl fun B hB => ?_ <;> split_ifs with hc <;> try simp only [mul_zero, zero_mul]
  · have := col_swap he v (A := A) (toggle_even A hA site (fwd j) (by simp))
    rw [t1 A hc.1] at this; rw [← mul_assoc, this]
  · have := col_swap he w (A := B) (toggle_even B hB site (bwd j) (by simp))
    rw [t2 B hc.2.1] at this; rw [← mul_assoc, (cm _ _ _).eq, mul_assoc, this]
  · have := swap_col he v (A' := A ∆ {site, fwd j}) hA
    rw [t3 A hc.1] at this; rw [mul_assoc, (cm' _ _ _).eq, ← mul_assoc, this]
  · have := swap_col he w (A' := B ∆ {site, bwd j}) hB
    rw [t4 B hc.2.1] at this; rw [mul_assoc, this]

theorem on_hop (v : Site L) (j : Fin 3) : On c (at' v ∪ at' (v + step j)) (hop c v j) :=
  On.sum _ fun A _ => On.sum _ fun B _ => by
    split_ifs
    exacts [((on_swap he v _ _).mono Set.subset_union_left).mul ((on_swap he _ _ _).mono Set.subset_union_right), On.zero]

theorem hop_Q_zero {v : Site L} {j : Fin 3} (h : v ≠ v + step j) {κ : Site L → Fin 3} (hκ : ¬ (κ v = 1 ∧ κ (v + step j) = 2)) (x : H) :
    hop c v j (Q c κ x) = 0 := by
  obtain ⟨-, -, h3, h4⟩ := hop_cols he h
  by_cases h1 : κ v = 1
  · have h2 : κ (v + step j) ≠ 2 := fun h2 => hκ ⟨h1, h2⟩
    rw [← h4, ContinuousLinearMap.mul_apply, col_Q_ap he, if_neg h2, map_zero]
  · rw [← h3, ContinuousLinearMap.mul_apply, col_Q_ap he, if_neg h1, map_zero]

theorem hop_Q_orth {v : Site L} {j : Fin 3} (h : v ≠ v + step j) {κ κ' : Site L → Fin 3} (hκ : κ v = 1 ∧ κ (v + step j) = 2)
    (hne : κ' ≠ κ ∘ Equiv.swap v (v + step j)) (x y : H) : ⟪Q c κ' y, hop c v j (Q c κ x)⟫_ℂ = 0 := by
  obtain ⟨h1, h2, -, -⟩ := hop_cols he h
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hne
  by_cases e1 : u = v
  · subst e1
    rw [Function.comp_apply, Equiv.swap_apply_left, hκ.2] at hu
    rw [← h1, ContinuousLinearMap.mul_apply, inner_col he, col_Q_ap he, if_neg hu, inner_zero_left]
  by_cases e2 : u = v + step j
  · subst e2
    rw [Function.comp_apply, Equiv.swap_apply_right, hκ.1] at hu
    rw [← h2, ContinuousLinearMap.mul_apply, inner_col he, col_Q_ap he, if_neg hu, inner_zero_left]
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne e1 e2] at hu
    have cm : Commute (col c u (κ u)) (hop c v j) := (on_col he u _).comm (on_hop he v j) (Set.disjoint_union_right.mpr ⟨at_disj e1, at_disj e2⟩)
    have h3 := col_Q_ap he κ u (κ u) x
    rw [if_pos rfl] at h3
    rw [← h3, ← ContinuousLinearMap.mul_apply, ← cm.eq, ContinuousLinearMap.mul_apply, inner_col he, col_Q_ap he, if_neg hu, inner_zero_left]

/-- The mean of a hop, colour by colour. -/
theorem hop_split {v : Site L} {j : Fin 3} (h : v ≠ v + step j) (x : H) : ⟪x, hop c v j x⟫_ℂ =
    ∑ κ : Site L → Fin 3, if κ v = 1 ∧ κ (v + step j) = 2 then ⟪Q c (κ ∘ Equiv.swap v (v + step j)) x, hop c v j (Q c κ x)⟫_ℂ else 0 := by
  have e : ⟪x, hop c v j x⟫_ℂ = ∑ κ, ⟪x, hop c v j (Q c κ x)⟫_ℂ := by rw [← inner_sum, ← map_sum, sum_Q he]
  rw [e]
  refine sum_congr rfl fun κ _ => ?_
  split_ifs with hκ
  · conv_lhs => rw [← sum_Q he x, sum_inner]
    rw [sum_eq_single_of_mem (κ ∘ Equiv.swap v (v + step j)) (mem_univ _)]
    · rw [sum_Q he]
    · intro κ' _ hne; exact hop_Q_orth he h hκ hne _ _
  · rw [hop_Q_zero he h hκ, inner_zero_right]
end

end Doped
