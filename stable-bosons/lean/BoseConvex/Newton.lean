import Mathlib

/-! A real polynomial with nonnegative coefficients and no zero in the upper half plane has log-concave coefficients. -/

open Polynomial

namespace BoseConvex

/-- Nonnegative, log-concave without inner zeros. -/
def LC (a : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ a n) ∧ ∀ i j, i ≤ j → a i * a (j + 2) ≤ a (i + 1) * a (j + 1)

lemma LC.mul_linear (p : ℝ[X]) (hp : LC p.coeff) (r : ℝ) (hr : 0 ≤ r) : LC ((X + C r) * p).coeff := by
  obtain ⟨h0, h1⟩ := hp
  have c0 : ((X + C r) * p).coeff 0 = r * p.coeff 0 := by simp [add_mul]
  have cs : ∀ n, ((X + C r) * p).coeff (n + 1) = p.coeff n + r * p.coeff (n + 1) := by
    intro n
    simp [add_mul, coeff_X_mul]
  constructor
  · rintro (_ | n)
    · rw [c0]; exact mul_nonneg hr (h0 0)
    · rw [cs]; exact add_nonneg (h0 n) (mul_nonneg hr (h0 _))
  · rintro (_ | i) j hij
    · rw [c0, cs, cs, cs]
      have e1 := h1 0 j (Nat.zero_le j)
      have e2 := mul_le_mul_of_nonneg_left e1 (mul_nonneg hr hr)
      have e3 := mul_nonneg (h0 0) (h0 j)
      have e4 := mul_nonneg hr (mul_nonneg (h0 1) (h0 j))
      simp only [zero_add] at *
      nlinarith [e2, e3, e4]
    · obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have hij' : i ≤ j := by omega
      rw [cs, cs, cs, cs]
      have e1 := h1 i j hij'
      have e2 := mul_le_mul_of_nonneg_left (h1 (i + 1) (j + 1) hij) (mul_nonneg hr hr)
      have e3 : p.coeff i * p.coeff (j + 3) ≤ p.coeff (i + 2) * p.coeff (j + 1) := by
        have k1 := h1 i (j + 1) (by omega)
        rcases Nat.lt_or_ge i j with hlt | hge
        · exact k1.trans (h1 (i + 1) j hlt)
        · have : i = j := le_antisymm hij' hge
          subst this
          linarith [k1, mul_comm (p.coeff (i + 1)) (p.coeff (i + 2))]
      have e4 := mul_le_mul_of_nonneg_left e3 hr
      simp only [add_assoc, Nat.reduceAdd] at *
      nlinarith [e1, e2, e4]

lemma LC.prod (s : Multiset ℝ) (hs : ∀ r ∈ s, r ≤ 0) (l : ℝ) (hl : 0 ≤ l) :
    LC (C l * (s.map fun r => X - C r).prod).coeff := by
  induction s using Multiset.induction_on with
  | empty =>
    constructor
    · intro n
      simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, coeff_C]
      split_ifs <;> simp [hl]
    · intro i j _
      simp [coeff_C]
  | cons r s ih =>
    have := (ih fun q hq => hs q (Multiset.mem_cons_of_mem hq)).mul_linear _ (-r)
      (by linarith [hs r (Multiset.mem_cons_self r s)])
    convert this using 2
    rw [Multiset.map_cons, Multiset.prod_cons, C_neg]
    ring

/-- The weak form of Newton's inequality that is used. -/
theorem newton (p : ℝ[X]) (h0 : ∀ n, 0 ≤ p.coeff n) (hp : ∀ z : ℂ, 0 < z.im → aeval z p ≠ 0) (N : ℕ) :
    p.coeff N * p.coeff (N + 2) ≤ p.coeff (N + 1) ^ 2 := by
  have hne : p ≠ 0 := by
    rintro rfl
    exact hp Complex.I (by simp) (by simp)
  have hroot : ∀ a ∈ (p.map (algebraMap ℝ ℂ)).roots, a ∈ (algebraMap ℝ ℂ).range := by
    intro a ha
    have ha0 : aeval a p = 0 := by
      have := (mem_roots'.mp ha).2
      rwa [IsRoot.def, eval_map_algebraMap] at this
    refine ⟨a.re, ?_⟩
    have him : a.im = 0 := by
      rcases lt_trichotomy a.im 0 with h | h | h
      · exfalso
        refine hp ((starRingEnd ℂ) a) (by simpa using h) ?_
        have := congrArg (starRingEnd ℂ) ha0
        rwa [aeval_conj, map_zero] at *
      · exact h
      · exact absurd ha0 (hp a h)
    apply Complex.ext <;> simp [him]
  have hsp : p.Splits := Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _) hroot
  have hle : ∀ r ∈ p.roots, r ≤ 0 := by
    intro r hr
    by_contra hc
    have hc : 0 < r := not_le.mp hc
    have hr0 : p.eval r = 0 := (mem_roots hne).mp hr
    rw [eval_eq_sum_range] at hr0
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (h0 i) (pow_nonneg hc.le i))).mp hr0
      p.natDegree (by simp)
    have h2 : p.coeff p.natDegree = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h (pow_pos hc _).ne'
    exact hne (leadingCoeff_eq_zero.mp h2)
  have hlc := LC.prod p.roots hle p.leadingCoeff (h0 _)
  rw [← hsp.eq_prod_roots] at hlc
  have := hlc.2 N N le_rfl
  rw [sq]
  exact this

end BoseConvex
