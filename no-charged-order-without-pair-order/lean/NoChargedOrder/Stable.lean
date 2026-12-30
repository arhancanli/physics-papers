/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Three facts on polynomials

* `lieb_sokal`: if `α + β s + γ s' + δ s s'` has no zero with `Re s, Re s' > 0`, then `α + β s + γ s' + δ (s s' + κ)` has none, `κ ≥ 0`
  (after Lieb and Sokal, 1981).
* `eval_le`: a polynomial of degree at most `D` without zeros in `Re z > 0` satisfies `|p(z₁)| ≤ C^D |p(z)|` with an explicit `C`: a
  quantitative form of the theorem of Hurwitz.
* `coeff_le`: a real polynomial with `p(0) = 1`, degree at most `n`, all complex zeros on the negative axis satisfies
  `p_k ≤ binom(n,k) (p_1 / n)^k` (the inequality of Maclaurin).
-/

open Polynomial

namespace NoChargedOrder

theorem lieb_sokal (α β γ δ : ℂ) (κ : ℝ) (hκ : 0 ≤ κ)
    (h : ∀ s s' : ℂ, 0 < s.re → 0 < s'.re → α + β * s + γ * s' + δ * (s * s') ≠ 0) (s s' : ℂ) (hs : 0 < s.re) (hs' : 0 < s'.re) :
    α + β * s + γ * s' + δ * (s * s' + κ) ≠ 0 := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · simpa using h s s' hs hs'
  obtain ⟨u, rfl⟩ : ∃ u, γ = δ * u := ⟨γ / δ, by field_simp⟩
  have hφ : ∀ s : ℂ, 0 < s.re → s + u ≠ 0 := by
    intro s0 h0 h1
    have hu : u = -s0 := by linear_combination h1
    set N := α + β * s0 with hN
    have hN0 : N ≠ 0 := by
      intro h2
      refine h s0 1 h0 (by simp) ?_
      rw [hu]; linear_combination h2
    set T : ℝ := |(β / δ).re| + |(N / δ).re| / s0.re + 1 with hT
    have hT0 : 0 < T := by positivity
    have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
    refine h (s0 - N / δ / T) (T - β / δ) ?_ ?_ ?_
    · have e : (N / δ / T).re = (N / δ).re / T := by rw [Complex.div_ofReal_re]
      rw [Complex.sub_re, e, sub_pos, div_lt_iff₀ hT0]
      have h3 : s0.re * (|(N / δ).re| / s0.re) = |(N / δ).re| := by field_simp
      have h4 := le_abs_self (N / δ).re
      have h5 := abs_nonneg (β / δ).re
      nlinarith
    · rw [Complex.sub_re, Complex.ofReal_re, sub_pos]
      have h4 := le_abs_self (β / δ).re
      have h5 : 0 ≤ |(N / δ).re| / s0.re := by positivity
      linarith
    · rw [hu]
      have hα : α = N - β * s0 := by rw [hN]; ring
      rw [hα]
      field_simp
      ring
  have hγδ : 0 ≤ u.re := by
    by_contra hc
    exact hφ (-u) (by simpa using hc) (by ring)
  have hφs := hφ s hs
  have hg : 0 ≤ ((α + β * s) / (δ * (s + u))).re := by
    by_contra hc
    refine h s (-((α + β * s) / (δ * (s + u)))) hs (by simpa using hc) ?_
    have : δ * (s + u) * ((α + β * s) / (δ * (s + u))) = α + β * s := by field_simp
    linear_combination -this
  have hr : 0 ≤ ((κ : ℂ) / (s + u)).re := by
    rw [Complex.div_re]
    have : 0 < (s + u).re := by rw [Complex.add_re]; linarith
    have h1 := Complex.normSq_nonneg (s + u)
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
    positivity
  intro h0
  have h1 : (α + β * s) / (δ * (s + u)) + s' + (κ : ℂ) / (s + u) = 0 := by
    have : (α + β * s) / (δ * (s + u)) + s' + (κ : ℂ) / (s + u)
        = (α + β * s + δ * u * s' + δ * (s * s' + κ)) / (δ * (s + u)) := by
      rw [eq_div_iff (mul_ne_zero hδ hφs)]
      have e1 : (α + β * s) / (δ * (s + u)) * (δ * (s + u)) = α + β * s := by field_simp
      have e2 : (κ : ℂ) / (s + u) * (s + u) = κ := by field_simp
      linear_combination e1 + δ * e2
    rw [this, h0, zero_div]
  have := congrArg Complex.re h1
  simp only [Complex.add_re, Complex.zero_re] at this
  linarith

theorem dist_ratio (z z₁ r : ℂ) (hz : 0 < z.re) (hr : r.re ≤ 0) : ‖z₁ - r‖ ≤ (1 + ‖z₁ - z‖ / z.re) * ‖z - r‖ := by
  have h1 : z.re ≤ ‖z - r‖ := by
    have := Complex.re_le_norm (z - r)
    rw [Complex.sub_re] at this
    linarith
  have h2 : ‖z₁ - r‖ ≤ ‖z₁ - z‖ + ‖z - r‖ := by
    have := norm_add_le (z₁ - z) (z - r)
    simpa using this
  have h3 : ‖z₁ - z‖ ≤ ‖z₁ - z‖ / z.re * ‖z - r‖ := by
    calc ‖z₁ - z‖ = ‖z₁ - z‖ / z.re * z.re := by field_simp
      _ ≤ _ := by gcongr
  linarith

theorem eval_le (p : ℂ[X]) (D : ℕ) (hd : p.natDegree ≤ D) (h : ∀ z : ℂ, 0 < z.re → p.eval z ≠ 0) (z z₁ : ℂ) (hz : 0 < z.re) :
    ‖p.eval z₁‖ ≤ (1 + ‖z₁ - z‖ / z.re) ^ D * ‖p.eval z‖ := by
  have hsp := (IsAlgClosed.splits p).eq_prod_roots
  have hp0 : p ≠ 0 := by rintro rfl; exact h 1 (by simp) (by simp)
  have hr : ∀ r ∈ p.roots, r.re ≤ 0 := fun r hr => by
    by_contra hc
    exact h r (not_le.1 hc) ((mem_roots hp0).1 hr)
  have key : ∀ S : Multiset ℂ, (∀ r ∈ S, r.re ≤ 0) → ‖((S.map fun r => X - C r).prod).eval z₁‖
      ≤ (1 + ‖z₁ - z‖ / z.re) ^ (Multiset.card S) * ‖((S.map fun r => X - C r).prod).eval z‖ := by
    intro S
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a S ih =>
      intro hS
      have h1 := ih fun r hr => hS r (Multiset.mem_cons_of_mem hr)
      have h2 := dist_ratio z z₁ a hz (hS a (Multiset.mem_cons_self a S))
      simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C, norm_mul, Multiset.card_cons, pow_succ]
      calc _ ≤ ((1 + ‖z₁ - z‖ / z.re) * ‖z - a‖) * ((1 + ‖z₁ - z‖ / z.re) ^ (Multiset.card S) * ‖((S.map fun r => X - C r).prod).eval z‖) := by
            gcongr
        _ = _ := by ring
  have h1 : (1 : ℝ) ≤ 1 + ‖z₁ - z‖ / z.re := by
    have : 0 ≤ ‖z₁ - z‖ / z.re := by positivity
    linarith
  have e : ∀ w, ‖p.eval w‖ = ‖p.leadingCoeff‖ * ‖((p.roots.map fun r => X - C r).prod).eval w‖ := by
    intro w; conv_lhs => rw [hsp]
    rw [eval_mul, eval_C, norm_mul]
  rw [e, e]
  calc _ ≤ ‖p.leadingCoeff‖ * ((1 + ‖z₁ - z‖ / z.re) ^ (Multiset.card p.roots) * ‖((p.roots.map fun r => X - C r).prod).eval z‖) :=
        mul_le_mul_of_nonneg_left (key _ hr) (norm_nonneg _)
    _ ≤ ‖p.leadingCoeff‖ * ((1 + ‖z₁ - z‖ / z.re) ^ D * ‖((p.roots.map fun r => X - C r).prod).eval z‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 ((card_roots' p).trans hd)) (norm_nonneg _))
          (norm_nonneg _)
    _ = _ := by ring

/-! ### Real zeros -/

theorem binom_step (n k : ℕ) (hk : k ≤ n) (A x : ℝ) (hA : 0 ≤ A) (hx : 0 ≤ x) :
    (n.choose (k + 1) : ℝ) * A ^ (k + 1) + x * (n.choose k * A ^ k)
      ≤ ((n + 1).choose (k + 1) : ℝ) * ((n * A + x) / (n + 1)) ^ (k + 1) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have c1 : ((n + 1).choose (k + 1) : ℝ) * (k + 1) = (n + 1) * n.choose k := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
  have c2 : ((n + 1).choose (k + 1) : ℝ) = n.choose k + n.choose (k + 1) := by exact_mod_cast Nat.choose_succ_succ n k
  set P : ℝ := (((n + 1).choose (k + 1) : ℕ) : ℝ) with hP
  have hP0 : 0 ≤ P := by positivity
  have hk0 : (n.choose k : ℝ) = P * (k + 1) / (n + 1) := by field_simp; linarith
  have hk1 : (n.choose (k + 1) : ℝ) = P * (n - k) / (n + 1) := by
    have : (n.choose (k + 1) : ℝ) = P - n.choose k := by linarith
    rw [this, hk0]; field_simp; ring
  rcases hA.eq_or_lt with rfl | hA
  · rw [hk0, hk1]
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simp; apply le_of_eq; ring
    · have : (0 : ℝ) ≤ P * ((n * 0 + x) / (n + 1)) ^ (k + 1) := by positivity
      simpa [hk'.ne'] using this
  · have hb := one_add_mul_le_pow (a := (x / A - 1) / (n + 1)) (by
      rw [le_div_iff₀ hn]
      have : 0 ≤ x / A := by positivity
      have h2 : (0 : ℝ) ≤ n := by positivity
      linarith) (k + 1)
    have e1 : (n * A + x) / (n + 1) = A * (1 + (x / A - 1) / (n + 1)) := by field_simp; ring
    rw [e1, mul_pow, hk0, hk1]
    calc _ = P * (A ^ (k + 1) * (1 + ((k + 1 : ℕ) : ℝ) * ((x / A - 1) / (n + 1)))) := by
          push_cast; field_simp; ring
      _ ≤ _ := by gcongr

/-- `∏ (1 + a X)`. -/
noncomputable def pol (S : Multiset ℝ) : ℝ[X] := (S.map fun a => 1 + C a * X).prod

theorem prod_coeff_le (S : Multiset ℝ) (hS : ∀ a ∈ S, 0 ≤ a) :
    ∀ n : ℕ, Multiset.card S ≤ n → (pol S).coeff 0 = 1 ∧ 0 ≤ (pol S).coeff 1 ∧
      ∀ k : ℕ, (pol S).coeff k ≤ (n.choose k : ℝ) * ((pol S).coeff 1 / n) ^ k := by
  induction S using Multiset.induction_on with
  | empty =>
    intro n _
    have : pol 0 = 1 := by simp [pol]
    rw [this]
    refine ⟨by simp, by simp [coeff_one], fun k => ?_⟩
    rcases k with _ | k
    · simp
    · simp [coeff_one]
  | cons a S ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have ha := hS a (Multiset.mem_cons_self a S)
    obtain ⟨h0, h1, h2⟩ := ih (fun r hr => hS r (Multiset.mem_cons_of_mem hr)) m (by simpa using hn)
    set p := pol S with hp
    have hcons : pol (a ::ₘ S) = (1 + C a * X) * p := by rw [hp, pol, pol, Multiset.map_cons, Multiset.prod_cons]
    have c0 : ((1 + C a * X) * p).coeff 0 = 1 := by simp [add_mul, mul_assoc, h0]
    have cs : ∀ k, ((1 + C a * X) * p).coeff (k + 1) = p.coeff (k + 1) + a * p.coeff k := by
      intro k; rw [add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul]
    rw [hcons]
    refine ⟨c0, by rw [cs 0, h0]; linarith, fun k => ?_⟩
    rcases k with _ | k
    · simp [c0]
    · have e1 : ((1 + C a * X) * p).coeff 1 = p.coeff 1 + a := by rw [cs 0, h0, mul_one]
      rw [cs k, e1]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have hS0 : S = 0 := by simpa using hn
        have hp1 : p = 1 := by rw [hp, hS0]; simp [pol]
        rw [hp1]
        rcases k with _ | k
        · simp [coeff_one]
        · simp [coeff_one]; positivity
      · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
        rcases le_or_gt k m with hkm | hkm
        · have := binom_step m k hkm (p.coeff 1 / m) a (by positivity) ha
          have e2 : (m * (p.coeff 1 / m) + a) = p.coeff 1 + a := by field_simp
          rw [e2] at this
          push_cast
          refine le_trans (add_le_add (h2 (k + 1)) (mul_le_mul_of_nonneg_left (h2 k) ha)) this
        · have z1 := h2 (k + 1)
          have z2 := h2 k
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul] at z1 z2
          have : 0 ≤ (((m + 1).choose (k + 1) : ℕ) : ℝ) * ((p.coeff 1 + a) / ((m + 1 : ℕ) : ℝ)) ^ (k + 1) := by positivity
          nlinarith [mul_nonneg ha (neg_nonneg.2 z2)]

theorem factor : ∀ (n : ℕ) (p : ℝ[X]), p.natDegree ≤ n → p.coeff 0 = 1 → (∀ s ∈ Complex.slitPlane, aeval s p ≠ 0) →
    ∃ S : Multiset ℝ, (∀ a ∈ S, 0 ≤ a) ∧ Multiset.card S ≤ n ∧ p = pol S := by
  intro n
  induction n with
  | zero =>
    intro p hp h0 _
    refine ⟨0, by simp, by simp, ?_⟩
    rw [eq_C_of_natDegree_le_zero hp, h0]; simp [pol]
  | succ n ih =>
    intro p hp h0 hz
    rcases Nat.eq_zero_or_pos p.natDegree with hd | hd
    · refine ⟨0, by simp, by simp, ?_⟩
      rw [eq_C_of_natDegree_eq_zero hd, h0]; simp [pol]
    · obtain ⟨r, hr⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p (by
        rw [Ne, degree_eq_natDegree (by rintro rfl; simp at h0)]; exact_mod_cast hd.ne')
      have hr1 : r ∉ Complex.slitPlane := fun h => hz r h hr
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hr1
      have hrr : r = ((r.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hr1.2]
      set ρ := r.re with hρ
      have hroot : p.eval ρ = 0 := by
        rw [hrr] at hr
        have : ((p.eval ρ : ℝ) : ℂ) = 0 := by
          rw [← hr]
          have := (aeval_algebraMap_apply ℂ ρ p).symm
          simpa using this
        exact_mod_cast this
      have hρ0 : ρ ≠ 0 := by
        intro h; rw [h, ← coeff_zero_eq_eval_zero, h0] at hroot; exact one_ne_zero hroot
      have hρn : ρ < 0 := lt_of_le_of_ne hr1.1 hρ0
      obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 hroot
      have hp0 : p ≠ 0 := by rintro rfl; simp at h0
      have hq0 : q ≠ 0 := by rintro rfl; simp [hq] at hp0
      set q' := C (-ρ) * q with hq'
      have e : p = (1 + C (-ρ⁻¹) * X) * q' := by
        rw [hq', hq, ← mul_assoc]
        congr 1
        have : (C (-ρ⁻¹) : ℝ[X]) * C (-ρ) = 1 := by rw [← C_mul, neg_mul_neg, inv_mul_cancel₀ hρ0, C_1]
        rw [add_mul, one_mul, mul_assoc, mul_comm X, ← mul_assoc, this, one_mul, C_neg]; ring
      have hdeg : q'.natDegree ≤ n := by
        rw [hq', natDegree_C_mul (neg_ne_zero.2 hρ0)]
        have := congrArg natDegree hq
        rw [natDegree_mul (X_sub_C_ne_zero ρ) hq0, natDegree_X_sub_C] at this
        omega
      have hq'0 : q'.coeff 0 = 1 := by
        have := congrArg (fun p => coeff p 0) e
        simpa [h0, add_mul, mul_assoc] using this.symm
      obtain ⟨S, h1, h2, h3⟩ := ih q' hdeg hq'0 (fun s hs h => hz s hs (by rw [e, map_mul, h, mul_zero]))
      refine ⟨(-ρ⁻¹) ::ₘ S, ?_, by simpa using h2, by rw [pol, Multiset.map_cons, Multiset.prod_cons, ← pol, ← h3]; exact e⟩
      intro a ha
      rcases Multiset.mem_cons.1 ha with rfl | ha
      · have := inv_lt_zero.2 hρn; linarith
      · exact h1 a ha

/-- A real polynomial with `p(0) = 1`, degree at most `n` and all zeros on the negative axis: `p_k ≤ binom(n,k) (p₁/n)^k`. -/
theorem coeff_le (n : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ n) (h0 : p.coeff 0 = 1) (hz : ∀ s ∈ Complex.slitPlane, aeval s p ≠ 0) (k : ℕ) :
    p.coeff k ≤ (n.choose k : ℝ) * (p.coeff 1 / n) ^ k := by
  obtain ⟨S, h1, h2, h3⟩ := factor n p hp h0 hz
  have := (prod_coeff_le S h1 n h2).2.2 k
  rwa [← h3] at this

theorem exists_sqrt (s : ℂ) (hs : s ∈ Complex.slitPlane) : ∃ z : ℂ, 0 < z.re ∧ z * z = s := by
  have hs0 := Complex.slitPlane_ne_zero hs
  refine ⟨Complex.exp (Complex.log s / 2), ?_, ?_⟩
  · rw [Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    all_goals
      have h1 := Complex.neg_pi_lt_arg s
      have h2 := lt_of_le_of_ne (Complex.arg_le_pi s) (Complex.mem_slitPlane_iff_arg.1 hs).1
      have h3 : (Complex.log s / 2).im = s.arg / 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.log_im]
      rw [h3]; linarith
  · rw [← Complex.exp_add, add_halves, Complex.exp_log hs0]

end NoChargedOrder
