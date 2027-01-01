import Doped.Pictures

/-!
# Three colours at each site

`col c v 1`: the site is good and its site orbital is empty (a hole). `col c v 2`: good, and the site orbital is occupied. `col c v 0`: not good.
`Q c κ` projects onto the states with the colours `κ`. The term `hop c v j` exchanges the colours `1`, `2` of its two sites and kills every other pair.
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

def ec (A : Finset Slot) : Fin 3 := if site ∈ A then 2 else 1
def evc (k : Fin 3) : Finset (Finset Slot) := evens.filter fun A => ec A = k
noncomputable def col (c : Orb L × Bool → H →L[ℂ] H) (v : Site L) (k : Fin 3) : H →L[ℂ] H :=
  if k = 0 then 1 - good c v else mv (evc k) (X c v) id
noncomputable def Q (c : Orb L × Bool → H →L[ℂ] H) (κ : Site L → Fin 3) : H →L[ℂ] H := ((sites L).map fun v => col c v (κ v)).prod

theorem evc_sub (k : Fin 3) : evc k ⊆ evens := filter_subset _ _
theorem mem_evc {k : Fin 3} {A : Finset Slot} : A ∈ evc k ↔ A ∈ evens ∧ ec A = k := by rw [evc, mem_filter]
attribute [irreducible] evc
attribute [local irreducible] evens
theorem ec_ne (A : Finset Slot) : ec A ≠ 0 := by rw [ec]; split_ifs <;> decide

section
variable (he : Electrons c vac)
include he

theorem on_mv (v : Site L) (S : Finset (Finset Slot)) (m : Finset Slot → Finset Slot) : On c (at' v) (mv S (X c v) m) :=
  On.sum _ fun _ _ => (on_X he v _).mul (on_X he v _).star
theorem on_good (v : Site L) : On c (at' v) (good c v) := by rw [good_eq he]; exact on_mv he v _ _
theorem on_col (v : Site L) (k : Fin 3) : On c (at' v) (col c v k) := by
  rw [col]; split_ifs
  exacts [On.one.sub (on_good he v), on_mv he v _ _]

theorem mv_id_mul (v : Site L) {S S' : Finset (Finset Slot)} (hS : S ⊆ evens) (hS' : S' ⊆ evens) :
    mv S (X c v) id * mv S' (X c v) id = ∑ A ∈ S', if A ∈ S then X c v A * star (X c v A) else 0 := by
  have h := (siteFrame he v).mv_mv hS hS' id id fun _ h => hS' h
  rw [h, mv, sum_filter]; rfl

theorem mv_id_sub (v : Site L) {S S' : Finset (Finset Slot)} (hS : S ⊆ evens) (h : S' ⊆ S) : mv S (X c v) id * mv S' (X c v) id = mv S' (X c v) id := by
  rw [mv_id_mul he v hS (h.trans hS)]
  exact sum_congr rfl fun A hA => if_pos (h hA)

theorem star_col (v : Site L) (k : Fin 3) : star (col c v k) = col c v k := by
  rw [col]; split_ifs
  · rw [good_eq he, star_sub, star_one, Frame.star_mv_id]
  · exact Frame.star_mv_id _ _

theorem col_zero (v : Site L) : col c v 0 = 1 - mv evens (X c v) id := by rw [col, if_pos rfl, good_eq he]
omit he in
theorem col_pos (v : Site L) {k : Fin 3} (h : k ≠ 0) : col c v k = mv (evc k) (X c v) id := by rw [col, if_neg h]

omit he in
theorem alg1 {G : H →L[ℂ] H} (h : G * G = G) : (1 - G) * (1 - G) = 1 - G := by
  rw [sub_mul, one_mul, mul_sub, mul_one, h, sub_self, sub_zero]
omit he in
theorem alg2 {G F : H →L[ℂ] H} (h : G * F = F) : (1 - G) * F = 0 := by rw [sub_mul, one_mul, h, sub_self]
omit he in
theorem alg3 {G F : H →L[ℂ] H} (h : F * G = F) : F * (1 - G) = 0 := by rw [mul_sub, mul_one, h, sub_self]

theorem col_zero_zero (v : Site L) : col c v 0 * col c v 0 = col c v 0 := by
  have h := alg1 (mv_id_sub he v subset_rfl subset_rfl : mv evens (X c v) id * mv evens (X c v) id = _)
  rewrite [← col_zero he] at h; exact h
theorem col_zero_pos (v : Site L) {k : Fin 3} (hk : k ≠ 0) : col c v 0 * col c v k = 0 := by
  have h := alg2 (mv_id_sub he v subset_rfl (evc_sub k))
  rewrite [← col_zero he, ← col_pos v hk] at h; exact h
theorem col_pos_zero (v : Site L) {k : Fin 3} (hk : k ≠ 0) : col c v k * col c v 0 = 0 := by
  have h1 := congrArg star (mv_id_sub he v subset_rfl (evc_sub k))
  rewrite [star_mul, Frame.star_mv_id, Frame.star_mv_id] at h1
  have h := alg3 h1
  rewrite [← col_zero he, ← col_pos v hk] at h; exact h

theorem col_mul (v : Site L) (k k' : Fin 3) : col c v k * col c v k' = if k = k' then col c v k else 0 := by
  by_cases h0 : k = 0
  · by_cases h1 : k' = 0
    · rewrite [h0, h1, if_pos rfl]; exact col_zero_zero he v
    · rewrite [h0, if_neg (Ne.symm h1)]; exact col_zero_pos he v h1
  · by_cases h1 : k' = 0
    · rewrite [h1, if_neg h0]; exact col_pos_zero he v h0
    · rewrite [col_pos v h0, col_pos v h1]
      by_cases h : k = k'
      · subst h; rewrite [if_pos rfl]; exact mv_id_sub he v (evc_sub _) subset_rfl
      · rewrite [if_neg h, mv_id_mul he v (evc_sub _) (evc_sub _)]
        exact sum_eq_zero fun A hA => if_neg fun hA' => h ((mem_evc.mp hA').2.symm.trans (mem_evc.mp hA).2)

theorem col_sum (v : Site L) : ∑ k, col c v k = 1 := by
  rewrite [Fin.sum_univ_three, col_zero he, col_pos v (by decide), col_pos v (by decide)]
  have h : mv evens (X c v) id = mv (evc 1) (X c v) id + mv (evc 2) (X c v) id := by
    have e1 : evens.filter (fun A => ec A = 1) = evc 1 := by ext A; rw [mem_filter, mem_evc]
    have e2 : evens.filter (fun A => ¬ ec A = 1) = evc 2 := by
      ext A; rw [mem_filter, mem_evc, ec]
      by_cases h : site ∈ A
      · rw [if_pos h]; simp
      · rw [if_neg h]; simp
    rewrite [mv, mv, mv, ← sum_filter_add_sum_filter_not evens fun A => ec A = 1, e1, e2]; rfl
  rewrite [h]
  generalize mv (evc 1) (X c v) id = F
  generalize mv (evc 2) (X c v) id = G
  abel

theorem good_col (v : Site L) : good c v = col c v 1 + col c v 2 := by
  have h1 := col_sum he v
  have h2 := col_zero he v
  rw [← good_eq he] at h2
  rw [Fin.sum_univ_three, h2] at h1
  generalize col c v 1 = F at h1 ⊢
  generalize col c v 2 = E at h1 ⊢
  generalize good c v = G at h1 ⊢
  have h3 : F + E - G = 0 := by rw [← sub_eq_zero] at h1; rw [← h1]; abel
  exact (sub_eq_zero.mp h3).symm

theorem num_col (v : Site L) : num c (v, site) * col c v 1 = 0 ∧ num c (v, site) * col c v 2 = col c v 2 := by
  constructor
  · rw [col_pos v (by decide), mv, mul_sum]
    refine sum_eq_zero fun A hA => ?_
    have h1 := mem_evc.mp hA
    have h2 : site ∉ A := fun h => by have := h1.2; rw [ec, if_pos h] at this; exact absurd this (by decide)
    rw [← mul_assoc, id, num_X he v h1.1, if_neg h2, zero_mul]
  · rw [col_pos v (by decide), mv, mul_sum]
    refine sum_congr rfl fun A hA => ?_
    have h1 := mem_evc.mp hA
    have h2 : site ∈ A := by by_contra h; have := h1.2; rw [ec, if_neg h] at this; exact absurd this (by decide)
    rw [← mul_assoc, id, num_X he v h1.1, if_pos h2]

theorem col_Q (κ : Site L → Fin 3) (v : Site L) (k : Fin 3) : col c v k * Q c κ = if κ v = k then Q c κ else 0 := by
  have cm : ∀ u ∈ sites L, u ≠ v → Commute (col c v k) (col c u (κ u)) := fun u _ hu => (on_col he v k).comm (on_col he u _) (at_disj hu.symm)
  by_cases h : κ v = k
  · rw [if_pos h]
    exact pull (sites L) nodup_sites (mem_sites v) cm (by rw [col_mul he, if_pos h.symm, h]) fun _ _ _ => rfl
  · rw [if_neg h]
    exact pull_zero (sites L) nodup_sites (mem_sites v) cm (by rw [col_mul he, if_neg (Ne.symm h)])

theorem Q_sum : ∑ κ, Q c κ = 1 := by
  have h1 := prod_of_sums (fun v k => col c v k) (fun _ => univ) (fun _ : Site L => 0) (sites L) nodup_sites
  simp only [mem_sites, if_true, col_sum he, Fintype.piFinset_univ] at h1
  have h2 : ∀ l : List (Site L), (l.map fun _ => (1 : H →L[ℂ] H)).prod = 1 := fun l => by simp
  rw [h2] at h1
  exact h1.symm

theorem col_Q_ap (κ : Site L → Fin 3) (v : Site L) (k : Fin 3) (x : H) : col c v k (Q c κ x) = if κ v = k then Q c κ x else 0 := by
  rw [← ContinuousLinearMap.mul_apply, col_Q he]; split_ifs <;> rfl

theorem inner_col (v : Site L) (k : Fin 3) (x y : H) : ⟪x, col c v k y⟫_ℂ = ⟪col c v k x, y⟫_ℂ := by
  nth_rewrite 1 [← star_col he v k]; rw [inner_star]

theorem Q_orth {κ κ' : Site L → Fin 3} (h : κ ≠ κ') (x y : H) : ⟪Q c κ x, Q c κ' y⟫_ℂ = 0 := by
  obtain ⟨v, hv⟩ := Function.ne_iff.mp h
  have h1 := col_Q_ap he κ v (κ v) x
  rw [if_pos rfl] at h1
  rw [← h1, ← inner_col he, col_Q_ap he, if_neg (Ne.symm hv), inner_zero_right]

theorem sum_Q (x : H) : ∑ κ, Q c κ x = x := by
  have := congrArg (fun Z : H →L[ℂ] H => Z x) (Q_sum he)
  simpa using this

/-- An operator that does not change the colours. -/
theorem diag {Z : H →L[ℂ] H} (hZ : ∀ v k, Commute Z (col c v k)) (x : H) : ⟪x, Z x⟫_ℂ = ∑ κ, ⟪Q c κ x, Z (Q c κ x)⟫_ℂ := by
  have cm : ∀ κ, Commute Z (Q c κ) := fun κ => Commute.list_prod_right _ _ fun y hy => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hy; exact hZ v _
  have e : ∀ κ, Z (Q c κ x) = Q c κ (Z x) := fun κ => by rw [← ContinuousLinearMap.mul_apply, (cm κ).eq]; rfl
  conv_lhs => rw [← sum_Q he x, map_sum, sum_inner]
  refine sum_congr rfl fun κ _ => ?_
  rw [inner_sum, sum_eq_single_of_mem κ (mem_univ _)]
  intro κ' _ h
  rw [e, Q_orth he h.symm]

theorem parseval (x : H) : ‖x‖ ^ 2 = ∑ κ, ‖Q c κ x‖ ^ 2 := by
  have h := congrArg Complex.re (diag he (Z := 1) (fun _ _ => Commute.one_left _) x)
  rw [Complex.re_sum] at h
  simpa only [ContinuousLinearMap.one_apply, re_self] using h

end

end Doped
