/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Site
import ZeroConductivity.Super

/-!
# The weights of the steps

`YY k` is the matrix of the time step `k`: the pair operator at `k0`, its adjoint at `k1`, `Mst` else.  `msk` keeps only the entries that
agree with the prescribed steps.  `border_bound` bounds every such matrix; `weights_bound` is the hypothesis of `two_curves`.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder

namespace ZeroConductivity

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ] {N : ℕ}

/-- The matrix of the time step `k`. -/
noncomputable def YY (g : Geo N Λ) (α ε : ℝ) (K : Λ → Λ → ℝ) (k : ZMod N) : Matrix (Conf Λ) (Conf Λ) ℂ :=
  if k = g.k0 then Edg α * pr dE g.x0 g.y0 * Edg α else if k = g.k1 then Edg α * prs cE g.x1 g.y1 * Edg α else Mst α ε K

theorem pr_ne {x y : Λ} {S T : Conf Λ} (h : pr dE x y S T ≠ 0) : ∃ s, Rs x y s S T := by
  classical
  by_contra hc
  have h1 := pr_norm x y S T
  rw [sum_eq_zero (fun s _ => if_neg (fun hs => hc ⟨s, hs⟩))] at h1
  exact h (norm_le_zero_iff.1 h1)

theorem prs_ne {x y : Λ} {S T : Conf Λ} (h : prs cE x y S T ≠ 0) : ∃ s, Rs x y s T S := by
  rw [← pr_star, conjTranspose_apply] at h
  exact pr_ne (fun e => h (by rw [e, star_zero]))

theorem Mst_entry (α ε : ℝ) (K : Λ → Λ → ℝ) (S T : Conf Λ) :
    Mst α ε K S T = ((α ^ nch S : ℝ) : ℂ) * ((1 : Matrix (Conf Λ) (Conf Λ) ℂ) S T + (ε : ℂ) * Kin K S T) * ((α ^ nch T : ℝ) : ℂ) := by
  rw [Mst, Edg_entry, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- What an entry that is not zero says about the charges. -/
theorem YY_border (g : Geo N Λ) (α ε : ℝ) {K : Λ → Λ → ℝ} (hK : ∀ x, K x x = 0) {k : ZMod N} {S T : Conf Λ} (h : YY g α ε K k S T ≠ 0) :
    Border qc S T g k := by
  refine ⟨fun z => ⟨(qc_range S z).1, (qc_range S z).2, (qc_range T z).1, (qc_range T z).2⟩, ?_⟩
  unfold YY at h
  split_ifs at h with h1 h2
  · rw [Edg_entry] at h
    obtain ⟨s, hs⟩ := pr_ne (right_ne_zero_of_mul (left_ne_zero_of_mul h))
    obtain ⟨a, b, c⟩ := hs.charge g.h0
    exact .inl ⟨h1, a, b, c⟩
  · rw [Edg_entry] at h
    obtain ⟨s, hs⟩ := prs_ne (right_ne_zero_of_mul (left_ne_zero_of_mul h))
    obtain ⟨a, b, c⟩ := hs.charge g.h1
    exact .inr (.inl ⟨h2, a, b, fun z hz hz' => (c z hz hz').symm⟩)
  · refine .inr (.inr ⟨h1, h2, ?_⟩)
    rw [Mst_entry] at h
    by_cases e : S = T
    · exact .inl fun z => by rw [e]
    · have h3 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
      rw [one_apply_ne e, zero_add] at h3
      obtain ⟨x, y, s, hxy, _, hs⟩ := Kin_ne hK (right_ne_zero_of_mul h3)
      obtain ⟨a, b, c⟩ := hs.charge hxy
      exact .inr ⟨x, y, hxy, a, b, c⟩

/-- The conditions at the border `k`. -/
def Cond (g : Geo N Λ) (sx sy : Bool) (γ : Finset (Stp N Λ)) (k : ZMod N) (S T : Conf Λ) : Prop :=
  (∀ st ∈ γ, st.1.1 = k → OkB qc S T g k st.1.2.1 st.1.2.2 st.2) ∧ (k = g.k0 → pOut qc S T g.x0 sx ∧ pOut qc S T g.y0 sy)

open Classical in
/-- The entries that agree with the prescribed steps. -/
noncomputable def msk (g : Geo N Λ) (α ε : ℝ) (K : Λ → Λ → ℝ) (sx sy : Bool) (γ : Finset (Stp N Λ)) (k : ZMod N) :
    Matrix (Conf Λ) (Conf Λ) ℂ := of fun S T => if Cond g sx sy γ k S T then YY g α ε K k S T else 0

/-- The weight of a history. -/
noncomputable def Wh [NeZero N] (g : Geo N Λ) (α ε : ℝ) (K : Λ → Λ → ℝ) (n : ZMod N → Conf Λ) : ℂ := ∏ k, YY g α ε K k (n k) (n (k + 1))

theorem SS_msk [NeZero N] (g : Geo N Λ) (α ε : ℝ) (K : Λ → Λ → ℝ) (sx sy : Bool) (γ : Finset (Stp N Λ)) :
    SS qc g (Wh g α ε K) sx sy γ = ∑ n : ZMod N → Conf Λ, ∏ k, msk g α ε K sx sy γ k (n k) (n (k + 1)) := by
  classical
  unfold SS
  refine sum_congr rfl fun n _ => ?_
  have key : (Mu qc g n sx sy ∧ ∀ st ∈ γ, Ok qc g n st) ↔ ∀ k, Cond g sx sy γ k (n k) (n (k + 1)) := by
    constructor
    · rintro ⟨h1, h2⟩ k
      refine ⟨fun st hst e => ?_, fun e => ?_⟩
      · subst e; exact h2 st hst
      · subst e; exact h1
    · intro h
      exact ⟨(h g.k0).2 rfl, fun st hst => (h st.1.1).1 st hst rfl⟩
  by_cases h : Mu qc g n sx sy ∧ ∀ st ∈ γ, Ok qc g n st
  · rw [if_pos h, Wh]
    exact prod_congr rfl fun k _ => by rw [msk, of_apply, if_pos (key.1 h k)]
  · rw [if_neg h]
    have hk : ∃ k, ¬ Cond g sx sy γ k (n k) (n (k + 1)) := by
      by_contra hc
      exact h (key.2 fun k => by by_contra hk; exact hc ⟨k, hk⟩)
    obtain ⟨k, hk⟩ := hk
    exact (prod_eq_zero (mem_univ k) (by rw [msk, of_apply, if_neg hk])).symm

/-- At most `2` pairs, and at most one if the spin is known. -/
theorem count_le (P : Spin → Conf Λ → Prop) [∀ s S, Decidable (P s S)] (h : ∀ s S S', P s S → P s S' → S = S') (d : Prop) [Decidable d]
    (hd : d → ∀ s s' S S', P s S → P s' S' → s = s') : ∑ S, ∑ s : Spin, (if P s S then (1 : ℝ) else 0) ≤ if d then 1 else 2 := by
  have h1 : ∀ s, ∑ S, (if P s S then (1 : ℝ) else 0) ≤ 1 := fun s => by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    norm_cast
    exact card_le_one.2 fun S hS S' hS' => h s S S' (mem_filter.1 hS).2 (mem_filter.1 hS').2
  rw [sum_comm, sum_spin]
  split_ifs with hd'
  · by_cases hu : ∃ S, P .up S
    · obtain ⟨S, hS⟩ := hu
      have h2 : ∑ S, (if P .dn S then (1 : ℝ) else 0) = 0 :=
        sum_eq_zero fun S' _ => if_neg fun h' => by have := hd hd' _ _ _ _ hS h'; cases this
      rw [h2, add_zero]; exact h1 _
    · have h2 : ∑ S, (if P .up S then (1 : ℝ) else 0) = 0 := sum_eq_zero fun S' _ => if_neg fun h' => hu ⟨S', h'⟩
      rw [h2, zero_add]; exact h1 _
  · linarith [h1 .up, h1 .dn]

/-- The spin that sits at a site with one electron. -/
def hasS (S : Conf Λ) (z : Λ) : Spin → Prop
  | .up => z ∈ S.1
  | .dn => z ∈ S.2

omit [Fintype Λ] in
theorem hasS_unique {S : Conf Λ} {z : Λ} (h : qc S z = 0) {s s' : Spin} (hs : hasS S z s) (hs' : hasS S z s') : s = s' := by
  cases s <;> cases s' <;> simp only [hasS] at hs hs' <;> first | rfl | (simp [qc, hs, hs'] at h)

omit [Fintype Λ] in
theorem hasS_unique' {S : Conf Λ} {z : Λ} (h : qc S z = 0) {s s' : Spin} (hs : ¬ hasS S z s) (hs' : ¬ hasS S z s') : s = s' := by
  cases s <;> cases s' <;> simp only [hasS] at hs hs' <;> first | rfl | (simp [qc, hs, hs'] at h)

omit [Fintype Λ] in
theorem Mv.has {x y : Λ} (hxy : x ≠ y) {s : Spin} {S T : Conf Λ} (h : Mv x y s S T) :
    hasS S x s ∧ ¬ hasS T x s ∧ ¬ hasS S y s ∧ hasS T y s := by
  cases s
  · obtain ⟨a, b, c, d, _⟩ := h.1.facts hxy; exact ⟨a, b, c, d⟩
  · obtain ⟨a, b, c, d, _⟩ := h.2.facts hxy; exact ⟨a, b, c, d⟩

/-- The spin that is put at `y`. -/
def opp : Spin → Spin
  | .up => .dn
  | .dn => .up

theorem opp_inj {s s' : Spin} (h : opp s = opp s') : s = s' := by cases s <;> cases s' <;> simp_all [opp]

omit [Fintype Λ] in
theorem Rs.has {x y : Λ} {s : Spin} {S T : Conf Λ} (h : Rs x y s S T) :
    hasS S x s ∧ ¬ hasS T x s ∧ hasS S y (opp s) ∧ ¬ hasS T y (opp s) := by
  cases s
  · exact ⟨h.1.facts.1, h.1.facts.2.1, h.2.facts.1, h.2.facts.2.1⟩
  · exact ⟨h.2.facts.1, h.2.facts.2.1, h.1.facts.1, h.1.facts.2.1⟩

/-- A matrix whose entries are at most `C` on pairs `P s S T` that are unique up to the spin. -/
theorem Sm_pairs (m : ℕ) {Y : Matrix (Conf Λ) (Conf Λ) ℂ} {C : ℝ} (hC : 0 ≤ C) (P : Spin → Conf Λ → Conf Λ → Prop)
    [∀ s S T, Decidable (P s S T)] (hY : ∀ S T, ‖Y S T‖ ≤ C * ∑ s : Spin, if P s S T then (1 : ℝ) else 0)
    (hl : ∀ s S S' T, P s S T → P s S' T → S = S') (hr : ∀ s S T T', P s S T → P s S T' → T = T') (dl dr : Prop) [Decidable dl]
    [Decidable dr] (h1 : dl → ∀ T s s' S S', P s S T → P s' S' T → s = s') (h2 : dr → ∀ S s s' T T', P s S T → P s' S T' → s = s') :
    Sm (m + 1) Y ≤ (C ^ 2 * ((if dr then 1 else 2) * (if dl then 1 else 2))) ^ 2 ^ (m + 1) * Fintype.card (Conf Λ) := by
  have a1 : ∀ T, ∑ S, ‖Y S T‖ ≤ C * (if dl then 1 else 2) := fun T => by
    refine (sum_le_sum fun S _ => hY S T).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (count_le (fun s S => P s S T) (fun s S S' => hl s S S' T) dl (fun d => h1 d T)) hC
  have a2 : ∀ S, ∑ T, ‖Y S T‖ ≤ C * (if dr then 1 else 2) := fun S => by
    refine (sum_le_sum fun T _ => hY S T).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (count_le (fun s T => P s S T) (fun s T T' => hr s S T T') dr (fun d => h2 d S)) hC
  have a3 := schur a1 a2 (mul_nonneg hC (by split_ifs <;> norm_num))
  have a4 := Sm_le_card m a3
  refine a4.trans (le_of_eq ?_)
  congr 2; ring

end ZeroConductivity
