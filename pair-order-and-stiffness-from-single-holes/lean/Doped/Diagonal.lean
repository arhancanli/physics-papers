import Doped.Hops

/-!
# The cost of bad sites and bad bonds

`|(n - 1)| ≤ (n - 1)²` for the number `n` of electrons on a bond (`bond_cost`): checked on joint eigenvectors of the four occupation numbers.
`count`: for a state with fixed colours the number of holes differs from the number of missing electrons by at most the cost `Dg`.
-/

open Finset
open scoped ComplexConjugate InnerProductSpace symmDiff
open PairOrder (Electrons occ hole)

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 4000

namespace Doped
open Slot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Positivity may be checked on joint eigenvectors of commuting projections. -/
theorem joint {M : H →L[ℂ] H} : ∀ (ps : List (H →L[ℂ] H)), (∀ p ∈ ps, p * p = p ∧ star p = p ∧ Commute p M) → (∀ p ∈ ps, ∀ q ∈ ps, Commute p q) →
    ∀ R : H → Prop, (∀ z, R z → ∀ p ∈ ps, R (p z) ∧ R (z - p z)) →
    (∀ z, R z → (∀ p ∈ ps, p z = z ∨ p z = 0) → 0 ≤ (⟪z, M z⟫_ℂ).re) → ∀ y, R y → 0 ≤ (⟪y, M y⟫_ℂ).re
  | [], _, _, R, _, hl, y, hy => hl y hy fun p hp => by simp at hp
  | p :: ps, hp, hc, R, hR, hl, y, hy => by
    obtain ⟨p1, p2, p3⟩ := hp p List.mem_cons_self
    have pp : ∀ z, p (p z) = p z := fun z => by rw [← ContinuousLinearMap.mul_apply, p1]
    have ih := joint ps (fun q hq => hp q (List.mem_cons_of_mem _ hq)) (fun q hq r hr => hc q (List.mem_cons_of_mem _ hq) r (List.mem_cons_of_mem _ hr))
      (fun z => R z ∧ (p z = z ∨ p z = 0)) (fun z hz q hq => by
        have h1 := hR z hz.1 q (List.mem_cons_of_mem _ hq)
        have h2 : p (q z) = q (p z) := by
          rw [← ContinuousLinearMap.mul_apply, (hc p List.mem_cons_self q (List.mem_cons_of_mem _ hq)).eq]; rfl
        refine ⟨⟨h1.1, ?_⟩, h1.2, ?_⟩
        · rcases hz.2 with h | h
          · left; rw [h2, h]
          · right; rw [h2, h, map_zero]
        · rcases hz.2 with h | h
          · left; rw [map_sub, h2, h]
          · right; rw [map_sub, h2, h, map_zero, sub_zero])
      (fun z hz hq => hl z hz.1 fun r hr => by
        rcases List.mem_cons.mp hr with rfl | h
        exacts [hz.2, hq r h])
    have r := hR y hy p List.mem_cons_self
    have a1 := ih (p y) ⟨r.1, Or.inl (pp y)⟩
    have a2 := ih (y - p y) ⟨r.2, Or.inr (by rw [map_sub, pp, sub_self])⟩
    have cM : ∀ z, p (M z) = M (p z) := fun z => by rw [← ContinuousLinearMap.mul_apply, p3.eq]; rfl
    have cr : ∀ u w, ⟪p u, M (w - p w)⟫_ℂ = 0 := fun u w => by
      nth_rewrite 1 [← p2]
      rw [star_inner, cM, map_sub, pp, sub_self, map_zero, inner_zero_right]
    have cr' : ∀ u w, ⟪u - p u, M (p w)⟫_ℂ = 0 := fun u w => by
      rw [← cM]; nth_rewrite 2 [← p2]
      rw [inner_star, map_sub, pp, sub_self, inner_zero_left]
    have e : ⟪y, M y⟫_ℂ = ⟪p y, M (p y)⟫_ℂ + ⟪y - p y, M (y - p y)⟫_ℂ := by
      have h1 : y = p y + (y - p y) := by abel
      conv_lhs => rw [h1, map_add, inner_add_left, inner_add_right, inner_add_right, cr, cr', zero_add, add_zero]
    rw [e, Complex.add_re]; exact add_nonneg a1 a2

theorem int_cost (k : ℤ) : 0 ≤ (k - 1) * (k - 1) + (k - 1) ∧ 0 ≤ (k - 1) * (k - 1) - (k - 1) := by
  constructor
  · rcases le_or_gt 1 k with h | h
    · nlinarith
    · nlinarith
  · rcases le_or_gt 1 k with h | h
    · rcases h.eq_or_lt with h | h
      · subst h; norm_num
      · nlinarith
    · nlinarith

variable {L : ℕ} [NeZero L] {c : Orb L × Bool → H →L[ℂ] H} {vac : H}

/-- The sum of the squares and the number of bad sites. -/
noncomputable def Dg (c : Orb L × Bool → H →L[ℂ] H) : H →L[ℂ] H := ∑ v, (1 - good c v) + ∑ v, ∑ j, (bond c v j - 1) ^ 2

theorem slot_sum {M : Type*} [AddCommMonoid M] (f : Slot → M) : ∑ s, f s = f site + (∑ j, f (fwd j) + ∑ j, f (bwd j)) := by
  have h : (univ : Finset Slot) = slots.toFinset := by decide
  rw [h, List.sum_toFinset _ nodup_slots, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [slots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [add_assoc]

theorem total_split : total c = ∑ v, num c (v, site) + ∑ v, ∑ j, bond c v j := by
  rw [total, Fintype.sum_prod_type]
  simp only [slot_sum, sum_add_distrib, bond]
  congr 2
  rw [sum_comm]; conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => (Equiv.sum_comp (Equiv.addRight (step j : Site L)) fun v => num c (v, bwd j)).symm

section
variable (he : Electrons c vac)
include he

theorem occ_comm' (i j : Orb L × Bool) : Commute (occ c i) (occ c j) := by
  by_cases h : i = j
  · rw [h]
  · exact he.occ_comm h

theorem num_comm (a b : Orb L) : Commute (num c a) (num c b) :=
  ((occ_comm' he _ _).add_right (occ_comm' he _ _)).add_left ((occ_comm' he _ _).add_right (occ_comm' he _ _))

omit he in
theorem star_bond (v : Site L) (j : Fin 3) : star (bond c v j) = bond c v j := by rw [bond, star_add, star_num, star_num]

theorem bond_cost (v : Site L) (j : Fin 3) (y : H) : |(⟪y, (1 - bond c v j) y⟫_ℂ).re| ≤ (⟪y, ((bond c v j - 1) ^ 2 : H →L[ℂ] H) y⟫_ℂ).re := by
  set p : Fin 4 → (H →L[ℂ] H) := ![occ c ((v, fwd j), true), occ c ((v, fwd j), false), occ c ((v + step j, bwd j), true), occ c ((v + step j, bwd j), false)] with hp
  have pj : ∀ i, p i * p i = p i ∧ star (p i) = p i := by
    intro i; fin_cases i <;> exact ⟨he.occ_idem _, Electrons.star_occ _⟩
  have pc : ∀ i k, Commute (p i) (p k) := by
    intro i k; fin_cases i <;> fin_cases k <;> exact occ_comm' he _ _
  have e : bond c v j = p 0 + p 1 + p 2 + p 3 := by rw [bond, num, num, ← add_assoc]; rfl
  have key : ∀ s : ℤ, (s = 1 ∨ s = -1) → 0 ≤ (⟪y, ((bond c v j - 1) ^ 2 + (s : ℂ) • (bond c v j - 1) : H →L[ℂ] H) y⟫_ℂ).re := fun s hs => by
    refine joint [p 0, p 1, p 2, p 3] ?_ ?_ (fun _ => True) (fun _ _ _ _ => ⟨trivial, trivial⟩) ?_ y trivial
    · have cb : ∀ i, Commute (p i) (bond c v j) := fun i => by rw [e]; exact (((pc _ _).add_right (pc _ _)).add_right (pc _ _)).add_right (pc _ _)
      have c1 : ∀ i, Commute (p i) (bond c v j - 1) := fun i => (cb i).sub_right (Commute.one_right _)
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨(pj _).1, (pj _).2, ((c1 _).pow_right 2).add_right ((c1 _).smul_right _)⟩
    · intro q hq r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq hr
      rcases hq with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl <;> exact pc _ _
    · intro z _ hz
      have ex : ∀ i, ∃ m : ℤ, p i z = (m : ℂ) • z := fun i => by
        have : p i z = z ∨ p i z = 0 := hz _ (by fin_cases i <;> simp)
        rcases this with h | h
        · exact ⟨1, by rw [h]; simp⟩
        · exact ⟨0, by rw [h]; simp⟩
      obtain ⟨m0, h0⟩ := ex 0
      obtain ⟨m1, h1⟩ := ex 1
      obtain ⟨m2, h2⟩ := ex 2
      obtain ⟨m3, h3⟩ := ex 3
      have b1 : (bond c v j - 1) z = ((m0 + m1 + m2 + m3 - 1 : ℤ) : ℂ) • z := by
        rw [e]; simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, h0, h1, h2, h3, ContinuousLinearMap.one_apply]
        push_cast; module
      set m := m0 + m1 + m2 + m3
      have b2 : ((bond c v j - 1) ^ 2 + (s : ℂ) • (bond c v j - 1) : H →L[ℂ] H) z = (((m - 1) * (m - 1) + s * (m - 1) : ℤ) : ℂ) • z := by
        rw [ContinuousLinearMap.add_apply, sq, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, b1, map_smul, b1]
        push_cast; module
      rw [b2, inner_smul_right, inner_self_eq_norm_sq_to_K]
      have b3 : 0 ≤ (m - 1) * (m - 1) + s * (m - 1) := by
        rcases hs with rfl | rfl
        · simpa using (int_cost m).1
        · simpa [sub_eq_add_neg] using (int_cost m).2
      have b4 : ((((m - 1) * (m - 1) + s * (m - 1) : ℤ) : ℂ) * (RCLike.ofReal ‖z‖ : ℂ) ^ 2) = ((((m - 1) * (m - 1) + s * (m - 1) : ℤ) : ℝ) * ‖z‖ ^ 2 : ℝ) := by
        push_cast; rfl
      rw [b4, Complex.ofReal_re]
      exact mul_nonneg (by exact_mod_cast b3) (sq_nonneg _)
  have k1 := key 1 (Or.inl rfl)
  have k2 := key (-1) (Or.inr rfl)
  have n1 : (⟪y, (1 - bond c v j) y⟫_ℂ).re = -(⟪y, (bond c v j - 1) y⟫_ℂ).re := by
    rw [show (1 - bond c v j) = -(bond c v j - 1) by abel, ContinuousLinearMap.neg_apply, inner_neg_right, Complex.neg_re]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right, inner_smul_right, Complex.add_re, Int.cast_one, one_mul,
    Int.cast_neg, neg_mul, Complex.neg_re] at k1 k2
  rw [n1, abs_neg, abs_le]
  constructor <;> linarith

theorem bond_nonneg (v : Site L) (j : Fin 3) (y : H) : 0 ≤ (⟪y, ((bond c v j - 1) ^ 2 : H →L[ℂ] H) y⟫_ℂ).re := (abs_nonneg _).trans (bond_cost he v j y)

theorem good_cost (v : Site L) (y : H) : (⟪y, (1 - good c v) y⟫_ℂ).re = ‖col c v 0 y‖ ^ 2 := by
  have e : 1 - good c v = col c v 0 := by rw [col, if_pos rfl]
  have h := col_mul he v 0 0
  rw [if_pos rfl] at h
  rw [e, ← h, ContinuousLinearMap.mul_apply, inner_col he, re_self, ← ContinuousLinearMap.mul_apply, h]

theorem num_le (a : Orb L) (y : H) : 0 ≤ (⟪y, num c a y⟫_ℂ).re ∧ (⟪y, num c a y⟫_ℂ).re ≤ 2 * ‖y‖ ^ 2 := by
  have h : ∀ i, (⟪y, occ c i y⟫_ℂ).re = ‖c i y‖ ^ 2 := fun i => by
    rw [occ, ContinuousLinearMap.mul_apply, inner_star, re_self]
  have h2 : ∀ i, ‖c i y‖ ^ 2 ≤ ‖y‖ ^ 2 := fun i => by have := he.normSq_add i y; nlinarith [sq_nonneg ‖star (c i) y‖]
  rw [num, ContinuousLinearMap.add_apply, inner_add_right, Complex.add_re, h, h]
  exact ⟨by positivity, by linarith [h2 (a, true), h2 (a, false)]⟩

/-- The sites with colour `k`. -/
def Cl (κ : Site L → Fin 3) (k : Fin 3) : Finset (Site L) := univ.filter fun v => κ v = k

/-- **Counting.** `Nh` is the number of missing electrons. -/
theorem count {Ne Nh : ℕ} (hN : Nh + Ne = 4 * Fintype.card (Site L)) {y : H} (hy : total c y = (Ne : ℂ) • y) (κ : Site L → Fin 3) (hQ : Q c κ y = y) :
    |(Nh : ℝ) - #(Cl κ 1)| * ‖y‖ ^ 2 ≤ (⟪y, Dg c y⟫_ℂ).re := by
  have hc : ∀ v k, col c v k y = if κ v = k then y else 0 := fun v k => by
    have := col_Q_ap he κ v k y; rwa [hQ] at this
  have s1 : ∀ v, |(⟪y, (1 - num c (v, site)) y⟫_ℂ).re - (if κ v = 1 then ‖y‖ ^ 2 else 0)| ≤ (⟪y, (1 - good c v) y⟫_ℂ).re := fun v => by
    rw [good_cost he, hc, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_right, Complex.sub_re, re_self]
    obtain ⟨n1, n2⟩ := num_col he v
    rcases (by omega : κ v = 0 ∨ κ v = 1 ∨ κ v = 2) with h | h | h
    · rw [h, if_neg (by decide), if_pos rfl, abs_le]
      have := num_le he (v, site) y
      constructor <;> linarith [this.1, this.2]
    · have e : num c (v, site) y = 0 := by
        have h1 := hc v 1
        rw [if_pos h] at h1
        conv_lhs => rw [← h1]
        rw [← ContinuousLinearMap.mul_apply, n1]; rfl
      rw [e, h, if_pos rfl, if_neg (by decide)]; simp
    · have e : num c (v, site) y = y := by
        have h1 := hc v 2
        rw [if_pos h] at h1
        conv_lhs => rw [← h1]
        rw [← ContinuousLinearMap.mul_apply, n2, h1]
      rw [e, h, if_neg (by decide), if_neg (by decide), re_self]; simp
  have tot : ∑ v, (⟪y, (1 - num c (v, site)) y⟫_ℂ).re + ∑ v, ∑ j, (⟪y, (1 - bond c v j) y⟫_ℂ).re = Nh * ‖y‖ ^ 2 := by
    have h1 : (⟪y, total c y⟫_ℂ).re = Ne * ‖y‖ ^ 2 := by
      rw [hy, inner_smul_right, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, re_self]
    rw [total_split] at h1
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, inner_add_right, inner_sum, Complex.add_re, Complex.re_sum] at h1
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_right, Complex.sub_re, re_self, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have h2 : (Nh : ℝ) + Ne = 4 * Fintype.card (Site L) := by exact_mod_cast hN
    push_cast
    linear_combination (-1 : ℝ) * h1 - ‖y‖ ^ 2 * h2
  have cnt : ∑ v, (if κ v = 1 then ‖y‖ ^ 2 else 0) = #(Cl κ 1) * ‖y‖ ^ 2 := by rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
  have e : ((Nh : ℝ) - #(Cl κ 1)) * ‖y‖ ^ 2 = ∑ v, ((⟪y, (1 - num c (v, site)) y⟫_ℂ).re - (if κ v = 1 then ‖y‖ ^ 2 else 0)) + ∑ v, ∑ j, (⟪y, (1 - bond c v j) y⟫_ℂ).re := by
    rw [sum_sub_distrib, cnt, sub_mul, ← tot]; ring
  rw [← abs_of_nonneg (sq_nonneg ‖y‖), ← abs_mul, e, Dg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, inner_add_right, inner_sum, Complex.add_re, Complex.re_sum]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => s1 v)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => bond_cost he v j y)
end

end Doped
