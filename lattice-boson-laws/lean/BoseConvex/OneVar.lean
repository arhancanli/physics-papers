import Mathlib

/-! One complex variable: the logarithmic derivative of a polynomial without zeros in the upper half plane,
and two operations that create no zeros there. -/

open Polynomial

namespace BoseConvex

lemma normSq_sum_le (b : ℝ) (hb : 0 < b) (S : Multiset ℂ)
    (h : ∀ u ∈ S, b * Complex.normSq u ≤ -u.im) :
    b * Complex.normSq S.sum ≤ -((S.card : ℝ) * S.sum.im) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons u S ih =>
    have h1 := h u (Multiset.mem_cons_self u S)
    have h2 := ih (fun v hv => h v (Multiset.mem_cons_of_mem hv))
    rw [Multiset.sum_cons, Multiset.card_cons]
    rcases Nat.eq_zero_or_pos S.card with h0 | h0
    · have hS : S = 0 := Multiset.card_eq_zero.mp h0
      subst hS
      simpa using h1
    · have hd : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast h0
      push_cast
      generalize (S.card : ℝ) = d at *
      generalize S.sum = s at *
      rw [Complex.normSq_apply] at h1 h2 ⊢
      simp only [Complex.add_re, Complex.add_im]
      have k1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ d * (d + 1))
      have k2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ d + 1)
      have k3 := mul_nonneg hb.le (add_nonneg (sq_nonneg (d * u.re - s.re)) (sq_nonneg (d * u.im - s.im)))
      refine le_of_mul_le_mul_left ?_ hd
      nlinarith [k1, k2, k3]

/-- `S = p'(s)/p(s)` for a polynomial without zeros in the upper half plane, `s` in the upper half plane. -/
lemma logDeriv_bound (p : ℂ[X]) (hp : ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0) (s : ℂ) (hs : 0 < s.im) :
    s.im * Complex.normSq (p.derivative.eval s / p.eval s)
      ≤ -((p.natDegree : ℝ) * (p.derivative.eval s / p.eval s).im) := by
  have hsp : p.Splits := IsAlgClosed.splits p
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hp s hs (by simp)
  rw [hsp.eval_derivative_div_eval_of_ne_zero (hp s hs), hsp.natDegree_eq_card_roots]
  have := normSq_sum_le s.im hs (p.roots.map fun z => 1 / (s - z)) (by
    intro u hu
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hu
    have hr0 : p.eval r = 0 := (mem_roots hp0).mp hr
    have hri : r.im ≤ 0 := by
      by_contra hc
      exact hp r (not_le.mp hc) hr0
    have hne : s - r ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith
    have hpos : 0 < Complex.normSq (s - r) := Complex.normSq_pos.mpr hne
    rw [one_div, Complex.normSq_inv, Complex.inv_im, Complex.sub_im, neg_div, neg_neg, ← div_eq_mul_inv]
    gcongr
    linarith)
  simpa using this

/-- Hopping step in one variable. -/
lemma hop_ne_zero (p : ℂ[X]) (hp : ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0) (s w : ℂ) (hs : 0 < s.im)
    (hw : 0 < w.im) (c : ℝ) (hc : 0 ≤ c) :
    p.eval s + (c : ℂ) * (w * p.derivative.eval s) ≠ 0 := by
  intro h
  have hP := hp s hs
  have hb := logDeriv_bound p hp s hs
  set S := p.derivative.eval s / p.eval s with hS
  have h1 : ((c : ℂ) * w) * S = -1 := by
    rw [hS]
    field_simp
    linear_combination h
  have hS0 : S ≠ 0 := by
    rintro h0
    rw [h0] at h1
    simp at h1
  have hn : 0 < Complex.normSq S := Complex.normSq_pos.mpr hS0
  have h2 : ((c : ℂ) * w) * (Complex.normSq S : ℂ) = -(starRingEnd ℂ) S := by
    rw [← Complex.mul_conj, ← mul_assoc, h1]
    ring
  have h3 := congrArg Complex.im h2
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im,
    Complex.conj_im] at h3
  have h4 : 0 < s.im * Complex.normSq S := mul_pos hs hn
  have h5 : 0 ≤ c * w.im * Complex.normSq S := by positivity
  have h6 : 0 ≤ (p.natDegree : ℝ) := Nat.cast_nonneg _
  have h7 : 0 ≤ S.im := by linarith
  nlinarith [mul_nonneg h6 h7]

/-- The factor `1 - e n` in one variable. -/
lemma num_ne_zero (p : ℂ[X]) (hp : ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0) (s : ℂ) (hs : 0 < s.im)
    (e : ℝ) (hd : e * p.natDegree < 1) :
    p.eval s - (e : ℂ) * (s * p.derivative.eval s) ≠ 0 := by
  intro h
  have hP := hp s hs
  have hb := logDeriv_bound p hp s hs
  set S := p.derivative.eval s / p.eval s with hS
  have h1 : ((e : ℂ) * s) * S = 1 := by
    rw [hS]
    field_simp
    linear_combination -h
  have hS0 : S ≠ 0 := by
    rintro h0
    rw [h0] at h1
    simp at h1
  have hn : 0 < Complex.normSq S := Complex.normSq_pos.mpr hS0
  have h2 : ((e : ℂ) * s) * (Complex.normSq S : ℂ) = (starRingEnd ℂ) S := by
    rw [← Complex.mul_conj, ← mul_assoc, h1]
    ring
  have h3 := congrArg Complex.im h2
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_im] at h3
  have h4 : 0 < s.im * Complex.normSq S := mul_pos hs hn
  have h8 : S.im = -(e * s.im * Complex.normSq S) := by linarith
  rw [h8] at hb
  nlinarith [mul_pos (sub_pos.mpr hd) h4]

end BoseConvex
