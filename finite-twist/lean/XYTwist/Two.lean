/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYTwist.Noise2

/-!
# A fixed twist in two dimensions

`noise_sum`, `rho_sum`: the two lattice sums for `L ≥ 10⁸`.
`twist_cost_two`: **`E(φ) ≥ E(0) + φ²/5000 - 1/(40 L)` for even `L ≥ 10⁸`, `|φ| ≤ π`, `d = 2`, `T = 0`.**
-/

open Finset

namespace XYT
open Potts.LS (c1 ep1 dz)

section sums
variable {h : ℕ} [NeZero h]

theorem cl_low1 (hh : 50000000 ≤ h) {φ : ℝ} (h0 : φ ≠ 0) (hφ : |φ| ≤ Real.pi) :
    0 < 2 - 2 * Real.cos (φ / ((2 * h : ℕ) : ℝ)) ∧ 2 - 2 * Real.cos (φ / ((2 * h : ℕ) : ℝ)) ≤ 1 / 1000 := by
  have hL : (100000000 : ℝ) ≤ ((2 * h : ℕ) : ℝ) := by exact_mod_cast (show 100000000 ≤ 2 * h by omega)
  set L : ℝ := ((2 * h : ℕ) : ℝ)
  have hLp : 0 < L := by linarith
  have hp := Real.pi_pos
  have hx : |φ / L| ≤ 1 / 1000 := by
    rw [abs_div, abs_of_pos hLp, div_le_iff₀ hLp]; have := Real.pi_le_four; linarith
  have hx2 : (φ / L) ^ 2 ≤ 1 / 1000000 := by rw [← sq_abs]; nlinarith [abs_nonneg (φ / L)]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := φ / L)
  have h2 := Real.cos_le_one_sub_mul_cos_sq (x := φ / L) (by have := Real.pi_gt_three; linarith)
  have h3 : 0 < 2 / Real.pi ^ 2 * (φ / L) ^ 2 := by have := div_ne_zero h0 hLp.ne'; positivity
  constructor <;> linarith
theorem cl_low2 {φ : ℝ} (hφ : |φ| ≤ Real.pi) (i j : ZMod (2 * h)) :
    2 - 2 * Real.cos (φ / ((2 * h : ℕ) : ℝ)) ≤ lph (φ / ((2 * h : ℕ) : ℝ)) i j := by
  have h1 := cos_low (ZMod.val_lt i) hφ
  have h2 := (abs_le.1 (cl_le 0 j)).2
  unfold lph
  rw [show cl (φ / ((2 * h : ℕ) : ℝ)) i = 2 * Real.cos (φ / ((2 * h : ℕ) : ℝ) + 2 * Real.pi * i.val / ((2 * h : ℕ) : ℝ)) from rfl]; linarith

theorem rho_shift (i j : ZMod (2 * h)) : rho (i + (h : ZMod (2 * h))) (j + (h : ZMod (2 * h))) = rho i j := by unfold rho; rw [yt_shift]

theorem rho_sum (hh : 50000000 ≤ h) : ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), rho i j ≤ 9123 / 10000 * ((2 * h : ℕ) : ℝ) ^ 2 := by
  have a1 := sumT (h := h) (by omega)
  have a2 := sum_s1 (h := h) (by omega)
  have e : ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), rho i j = ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), TT ((2 * h) ^ 2) (yt i j)
      - 72 / 125 * ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), (1 - yt i j) * TT ((2 * h) ^ 2) (yt i j) := by
    rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by unfold rho; ring
  have hL : (100000000 : ℝ) ≤ ((2 * h : ℕ) : ℝ) := by exact_mod_cast (show 100000000 ≤ 2 * h by omega)
  rw [e]; nlinarith

set_option maxHeartbeats 3200000 in
theorem noise_sum (hh : 50000000 ≤ h) {φ : ℝ} (h0 : φ ≠ 0) (hφ : |φ| ≤ Real.pi) :
    ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), ab (lph (φ / ((2 * h : ℕ) : ℝ)) i j) / rho i j
      ≤ 2365 / 10000 * ((2 * h : ℕ) : ℝ) ^ 2 + 1 / (((2 * h : ℕ) : ℝ) * (2 - 2 * Real.cos (φ / ((2 * h : ℕ) : ℝ)))) := by
  have hL : (100000000 : ℝ) ≤ ((2 * h : ℕ) : ℝ) := by exact_mod_cast (show 100000000 ≤ 2 * h by omega)
  have hh' : 400 ≤ h := by omega
  have hh1 : (h : ZMod (2 * h)) ≠ 0 := fun e => by
    rw [ZMod.natCast_eq_zero_iff] at e
    have := Nat.le_of_dvd (NeZero.pos h) e; omega
  have s1' := sumT (h := h) hh'
  have s2 := sum_s1 (h := h) hh'
  have s3 := sum_s3 (h := h) hh'
  have s4 := sum_z (h := h) hh'
  have s5 := sum_sing (h := h)
  have hc1 := cl_low1 (h := h) hh h0 hφ
  set L : ℝ := ((2 * h : ℕ) : ℝ) with hLd
  set θ₀ : ℝ := Real.pi / L with hθ₀
  set l₁ : ℝ := 2 - 2 * Real.cos (φ / L) with hl₁
  have hp := Real.pi_pos
  have hp4 := Real.pi_le_four
  have hθp : 0 < θ₀ := by positivity
  have hθL : θ₀ * L = Real.pi := by rw [hθ₀]; field_simp
  have hθ1 : θ₀ ≤ 1 / 1000 := by rw [hθ₀, div_le_iff₀ (by linarith)]; linarith
  -- the summands
  let T : ZMod (2 * h) → ZMod (2 * h) → ℝ := fun i j => TT ((2 * h) ^ 2) (yt i j)
  let F : ZMod (2 * h) → ZMod (2 * h) → ℝ := fun i j => if spc i j then 0 else ab (ee i j) / rho i j
  let G : ZMod (2 * h) → ZMod (2 * h) → ℝ := fun i j => T i j * (1 / 2 - 141 / 1000 * (1 - yt i j) - 467 / 2500 * (1 - yt i j) ^ 3) + yt i j ^ ((2 * h) ^ 2) * T i j
  have hpt : ∀ i j : ZMod (2 * h), ab (lph (φ / L) i j) / rho i j ≤ F i j
      + (1 / 2000 * (12 / 5) * T i j + 12 / 5 * (8000 * θ₀ ^ 2) * sg i j + 12 / 5 * (175 / 1024 * θ₀))
      + ((if i = 0 ∧ j = 0 then 1 / (L * l₁) else 0) + (if i = (h : ZMod (2 * h)) ∧ j = (h : ZMod (2 * h)) then 5 else 0)) := by
    intro i j
    obtain ⟨r1, hT⟩ := rho_pos hh' i j
    have hr : 0 < rho i j := by linarith
    have hsg : 0 ≤ sg i j := by
      unfold sg; split_ifs
      · exact le_rfl
      · have := (ee_range i j).1; positivity
    have hT' : (1 : ℝ) ≤ T i j := hT
    have hU : 0 ≤ 1 / 2000 * (12 / 5) * T i j + 12 / 5 * (8000 * θ₀ ^ 2) * sg i j + 12 / 5 * (175 / 1024 * θ₀) := by positivity
    by_cases hij : i = 0 ∧ j = 0
    · have hq : ¬(i = (h : ZMod (2 * h)) ∧ j = (h : ZMod (2 * h))) := fun e => hh1 (e.1.symm.trans hij.1)
      have hF : F i j = 0 := if_pos (Or.inl hij)
      rw [hF, if_pos hij, if_neg hq]
      obtain ⟨hi, hj⟩ := hij
      have e1 : lph (φ / L) i j = l₁ := by rw [hi, hj, lph, cl_zero, hl₁]; simp [cl]
      have e2 : yt i j = 1 := by rw [hi, hj, yt, ← cl_c1, cl_zero]; norm_num
      have e3 : rho i j = T i j := by show T i j * (1 - 72 / 125 * (1 - yt i j)) = _; rw [e2]; ring
      have e4 : L ≤ T i j := by
        have h1 := T_sq ((2 * h) ^ 2) (show (0 : ℝ) ≤ yt i j by rw [e2]; norm_num)
        rw [e2] at h1; simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h1
        have h2 : L ^ 2 ≤ T i j ^ 2 := by show _ ≤ TT _ (yt i j) ^ 2; rw [e2]; refine le_trans (le_of_eq ?_) h1; rw [hLd]; push_cast; ring
        exact abs_le_of_sq_le_sq' h2 (by linarith) |>.2
      have e5 : ab l₁ ≤ 1 / l₁ := by
        unfold ab; refine div_le_div_of_nonneg_right ?_ hc1.1.le
        have := hc1.2; nlinarith [hc1.1]
      rw [e1, e3]
      have e6 : ab l₁ / T i j ≤ 1 / (L * l₁) := by
        refine (div_le_div_of_nonneg_right e5 (by linarith)).trans ?_
        rw [div_div]; exact one_div_le_one_div_of_le (mul_pos (by linarith) hc1.1) (by nlinarith [hc1.1])
      linarith
    · obtain ⟨he0, hi1, hi2⟩ := inv_l hφ (by rw [← hLd]; linarith) hij
      rw [← hLd, ← hθ₀] at hi1 hi2
      have hlow := l_low hφ hij
      rw [← hLd] at hlow
      have hl0 : 0 < lph (φ / L) i j := lt_of_lt_of_le (by positivity) hlow
      have hab : ab (lph (φ / L) i j) ≤ ab (ee i j) + (1 / 2000 / ee i j + 8000 * θ₀ ^ 2 / ee i j ^ 2 + 175 / 1024 * θ₀) := by
        rw [ab_eq hl0.ne', ab_eq he0.ne']
        have e1 : (1 + 1 / 2000) / ee i j = 1 / ee i j + 1 / 2000 / ee i j := by rw [add_div]
        rw [e1] at hi1; linarith
      have hab' := div_le_div_of_nonneg_right hab hr.le
      rw [add_div] at hab'
      rw [if_neg hij]
      by_cases hq : i = (h : ZMod (2 * h)) ∧ j = (h : ZMod (2 * h))
      · have hF : F i j = 0 := if_pos (Or.inr hq)
        rw [hF, if_pos hq]
        have e1 : ee i j = 8 := by
          have := ee_shift (h := h) 0 0
          rw [zero_add] at this
          rw [hq.1, hq.2, this, ee_c1, ← cl_c1, cl_zero]; norm_num
        rw [e1] at hab
        have e2 : ab (lph (φ / L) i j) ≤ 2 := by
          refine hab.trans ?_
          have : ab 8 = 1 / 128 := by unfold ab; norm_num
          rw [this]; nlinarith
        have e3 : ab (lph (φ / L) i j) / rho i j ≤ 5 := by
          rw [div_le_iff₀ hr]; linarith
        linarith
      · have hs : ¬ spc i j := fun e => e.elim hij hq
        have hF : F i j = ab (ee i j) / rho i j := if_neg hs
        rw [hF, if_neg hq]
        have := rest_pt hh' hs (c := 8000 * θ₀ ^ 2) (a := 175 / 1024 * θ₀) (by positivity) (by positivity)
        linarith
  -- the main part
  have hFG : ∑ i, ∑ j, F i j ≤ 1 / 2 * ∑ i, ∑ j, G i j := by
    have e1 : 2 * ∑ i, ∑ j, F i j = ∑ i, ∑ j, (F i j + F (i + (h : ZMod (2 * h))) (j + (h : ZMod (2 * h)))) := by
      simp only [sum_add_distrib]; rw [shift_sum F]; ring
    have e2 : ∀ i j, F i j + F (i + (h : ZMod (2 * h))) (j + (h : ZMod (2 * h))) ≤ G i j := by
      intro i j
      obtain ⟨r1, hT⟩ := rho_pos hh' i j
      by_cases hs : spc i j
      · have a1 : F i j = 0 := if_pos hs
        have a2 : F (i + (h : ZMod (2 * h))) (j + (h : ZMod (2 * h))) = 0 := if_pos ((spc_shift i j).2 hs)
        rw [a1, a2, add_zero]
        have b0 := yt_nonneg i j
        have b1 := yt_le i j
        have b2 : (1 - yt i j) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have b3 : 0 ≤ T i j := le_trans zero_le_one hT
        exact add_nonneg (mul_nonneg b3 (by linarith)) (mul_nonneg (pow_nonneg b0 _) b3)
      · have a1 : F i j = ab (ee i j) / rho i j := if_neg hs
        have a2 : F (i + (h : ZMod (2 * h))) (j + (h : ZMod (2 * h))) = ab (8 - ee i j) / rho i j := by
          show (if spc _ _ then _ else _) = _
          rw [if_neg (fun e => hs ((spc_shift i j).1 e)), ee_shift, rho_shift]
        rw [a1, a2, ← add_div]; exact pair_pt hh' hs
    have := sum_le_sum fun i (_ : i ∈ (univ : Finset (ZMod (2 * h)))) => sum_le_sum fun j (_ : j ∈ (univ : Finset (ZMod (2 * h)))) => e2 i j
    rw [← e1] at this; linarith
  have hG : ∑ i, ∑ j, G i j = 1 / 2 * ∑ i, ∑ j, T i j - 141 / 1000 * ∑ i, ∑ j, (1 - yt i j) * T i j - 467 / 2500 * ∑ i, ∑ j, (1 - yt i j) ^ 3 * T i j
      + ∑ i, ∑ j, yt i j ^ ((2 * h) ^ 2) * T i j := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [G]; ring
  have hsum := sum_le_sum fun i (_ : i ∈ (univ : Finset (ZMod (2 * h)))) => sum_le_sum fun j (_ : j ∈ (univ : Finset (ZMod (2 * h)))) => hpt i j
  simp only [sum_add_distrib] at hsum
  have d1 : ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), (if i = 0 ∧ j = 0 then 1 / (L * l₁) else 0) = 1 / (L * l₁) := by
    rw [sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp)]; simp
  have d2 : ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), (if i = (h : ZMod (2 * h)) ∧ j = (h : ZMod (2 * h)) then (5 : ℝ) else 0) = 5 := by
    rw [sum_eq_single (h : ZMod (2 * h)) (fun i _ hi => by simp [hi]) (by simp)]; simp
  have d3 : ∑ _i : ZMod (2 * h), ∑ _j : ZMod (2 * h), 12 / 5 * (175 / 1024 * θ₀) = L ^ 2 * (12 / 5 * (175 / 1024 * θ₀)) := by
    simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; rw [← hLd]; ring
  rw [d1, d2, d3] at hsum
  simp only [← mul_sum] at hsum
  refine hsum.trans ?_
  rw [hG] at hFG
  have k1 : ∑ i, ∑ j, T i j ≤ 13941 / 10000 * L ^ 2 + 1200 * L := s1'
  have k2 : 8365 / 10000 * L ^ 2 ≤ ∑ i, ∑ j, (1 - yt i j) * T i j := s2
  have k3 : 6037 / 10000 * L ^ 2 ≤ ∑ i, ∑ j, (1 - yt i j) ^ 3 * T i j := s3
  have k4 : ∑ i, ∑ j, yt i j ^ ((2 * h) ^ 2) * T i j ≤ 5 * L := s4
  have k5 : 12 / 5 * (8000 * θ₀ ^ 2) * ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), sg i j ≤ 12 / 5 * (8000 * θ₀ ^ 2) * (49 / 64 * L ^ 3) :=
    mul_le_mul_of_nonneg_left s5 (by positivity)
  have k6 : 12 / 5 * (8000 * θ₀ ^ 2) * (49 / 64 * L ^ 3) = 14700 * Real.pi ^ 2 * L := by rw [← hθL]; ring
  have k7 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_gt_three]
  have hL0 : 0 ≤ L := by linarith
  have k8 : 14700 * Real.pi ^ 2 * L ≤ 147000 * L := by have := mul_le_mul_of_nonneg_right k7 hL0; linarith
  have k9 : L ^ 2 * (12 / 5 * (175 / 1024 * θ₀)) ≤ 2 * L := by
    have : L ^ 2 * (12 / 5 * (175 / 1024 * θ₀)) = 12 / 5 * (175 / 1024) * Real.pi * L := by rw [← hθL]; ring
    rw [this]; have := mul_le_mul_of_nonneg_right hp4 hL0; linarith
  have k10 : 100000000 * L ≤ L ^ 2 := by have := mul_le_mul_of_nonneg_right hL hL0; rw [pow_two]; linarith
  linarith
end sums

theorem sum_two {L : ℕ} [NeZero L] (f : ZMod L → ZMod L → ℝ) : ∑ q : Site 2 L, f (q 0) (q 1) = ∑ i, ∑ j, f i j := by
  let e : Site 2 L ≃ ZMod L × ZMod L := ⟨fun b => (b 0, b 1), fun t => ![t.1, t.2], fun b => by funext j; fin_cases j <;> rfl, fun t => rfl⟩
  refine (Fintype.sum_equiv e _ (fun t => f t.1 t.2) (fun b => rfl)).trans ?_
  rw [Fintype.sum_prod_type]

set_option maxHeartbeats 3200000 in
/-- **A twist of fixed size in two dimensions.** -/
theorem twist_cost_two (L : ℕ) [NeZero L] (hL : Even L) (hL₀ : 100000000 ≤ L) (φ : ℝ) (hφ : |φ| ≤ Real.pi) (E₀ E : ℝ)
    (h₀ : IsLowest (H (d := 2) (L := L) 0) E₀) (hE : IsLowest (H (twist 2 L φ)) E) : E₀ + φ ^ 2 / 5000 - 1 / (40 * L) ≤ E := by
  have hL1 : (100000000 : ℝ) ≤ L := by exact_mod_cast hL₀
  have hLp : (0 : ℝ) < L := by linarith
  by_cases h0 : φ = 0
  · have := diamagnetic hL h₀ _ hE
    subst h0
    have : (0 : ℝ) < 1 / (40 * L) := by positivity
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]; linarith
  obtain ⟨h, rfl⟩ : ∃ n, L = 2 * n := by obtain ⟨n, hn⟩ := hL; exact ⟨n, by omega⟩
  haveI : NeZero h := ⟨by rintro rfl; omega⟩
  have hh : 50000000 ≤ h := by omega
  have hh' : 400 ≤ h := by omega
  have hN := noise_sum (h := h) hh h0 hφ
  have hR := rho_sum (h := h) hh
  have hc1 := cl_low1 (h := h) hh h0 hφ
  have hcq := cl_low2 (h := h) hφ
  set l₁ : ℝ := 2 - 2 * Real.cos (φ / ((2 * h : ℕ) : ℝ)) with hl₁
  -- the measurement
  let ρ : Site 2 (2 * h) → ℝ := fun q => rho (q 0) (q 1)
  have hρ : ∀ q, 0 < ρ q := fun q => by obtain ⟨a, b⟩ := rho_pos hh' (q 0) (q 1); show 0 < rho _ _; linarith
  have hρe : ∀ q, ρ (-q) = ρ q := fun q => by
    show rho (-(q 0)) (-(q 1)) = rho (q 0) (q 1)
    have c : ∀ k : ZMod (2 * h), c1 (-k) = c1 k := fun k => by
      apply Complex.ofReal_injective; rw [Potts.LS.c1_chr, Potts.LS.c1_chr, neg_neg, add_comm]
    unfold rho yt; rw [c, c]
  set V : ℝ := (Fintype.card (Site 2 (2 * h)) : ℝ) with hV
  have hVL : V = ((2 * h : ℕ) : ℝ) ^ 2 := by rw [hV, Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; ring
  have hV0 : 0 < V := by rw [hVL]; positivity
  set M₁ : ℝ := V⁻¹ * ∑ q, ρ q with hM₁
  have hS0 : 0 < ∑ q, ρ q := sum_pos (fun q _ => hρ q) univ_nonempty
  have hM0 : 0 < M₁ := by positivity
  have hMle : M₁ ≤ 9123 / 10000 := by
    rw [hM₁, inv_mul_le_iff₀ hV0, hVL]
    refine le_trans (le_of_eq (sum_two fun i j => rho i j)) ?_
    linarith
  set X : ℝ := l₁ / 64 with hX
  have hl0 : 0 < l₁ := hc1.1
  have hX0 : 0 < X := by positivity
  let D : Site 2 (2 * h) → ℝ := fun q => 5 / 2 * X / M₁ * ρ q
  have hD : ∀ q, 0 < D q := fun q => mul_pos (by positivity) (hρ q)
  have hQ' : ∀ μ : Fin 2, (ZMod.stdAddChar ((fun _ => (h : ZMod (2 * h)) : Site 2 (2 * h)) μ) : ℂ) = -1 := fun _ => by
    have h1 : ((h : ℕ) : ZMod (2 * h)) = (((h : ℕ) : ℤ) : ZMod (2 * h)) := by push_cast; rfl
    have hhc : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne h)
    show (ZMod.stdAddChar (h : ZMod (2 * h)) : ℂ) = -1
    rw [h1, ZMod.stdAddChar_coe, ← Complex.exp_pi_mul_I]; congr 1; push_cast; field_simp
  let M := waves (L := 2 * h) (fun μ : Fin 2 => if μ = 0 then φ / ((2 * h : ℕ) : ℝ) else 0) D hD (fun q => by show _ * ρ (-q) = _ * ρ q; rw [hρe])
    (fun _ => (h : ZMod (2 * h))) (fun q => by show _ * rho (q 0 + (h : ZMod (2 * h))) (q 1 + (h : ZMod (2 * h))) = _ * rho (q 0) (q 1); rw [rho_shift]) hQ'
  have hD₀ : M.D₀ = 16 * (5 / 32) * X := by
    show V⁻¹ * ∑ q, 5 / 2 * X / M₁ * ρ q = _
    rw [← mul_sum, show V⁻¹ * (5 / 2 * X / M₁ * ∑ q, ρ q) = 5 / 2 * X / M₁ * M₁ by rw [hM₁]; ring, div_mul_cancel₀ _ hM0.ne']; ring
  have hlq : ∀ q : Site 2 (2 * h), (plane (L := 2 * h) fun μ : Fin 2 => if μ = 0 then φ / ((2 * h : ℕ) : ℝ) else 0).l q = lph (φ / ((2 * h : ℕ) : ℝ)) (q 0) (q 1) := by
    intro q
    show ∑ μ : Fin 2, (2 - 2 * Real.cos ((if μ = 0 then φ / ((2 * h : ℕ) : ℝ) else 0) + 2 * Real.pi * (q μ).val / ((2 * h : ℕ) : ℝ))) = _
    rw [Fin.sum_univ_two]; unfold lph cl; simp
  have hl8 : l₁ ≤ 1 / 1000 := hc1.2
  have key := corr_bound (plane (L := 2 * h) fun μ : Fin 2 => if μ = 0 then φ / ((2 * h : ℕ) : ℝ) else 0) M hL h₀ hE (l₁ := l₁) (X := X) (β := 5 / 32) hl0
    (fun q => by rw [hlq]; exact hcq _ _) (fun q => by
      rw [hlq]; have a := (abs_le.1 (cl_le (φ / ((2 * h : ℕ) : ℝ)) (q 0))).1; have b := (abs_le.1 (cl_le 0 (q 1))).1; unfold lph; linarith) hX0 (by norm_num) le_rfl le_rfl hD₀
    (by linarith)
  have hns : ∑ q : Site 2 (2 * h), 4 * X ^ 2 * ((1 - 5 / 32 * (plane (L := 2 * h) fun μ : Fin 2 => if μ = 0 then φ / ((2 * h : ℕ) : ℝ) else 0).l q) ^ 2
      / (plane (L := 2 * h) fun μ : Fin 2 => if μ = 0 then φ / ((2 * h : ℕ) : ℝ) else 0).l q * M.nu q)
      = 8 / 5 * X * M₁ * ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), ab (lph (φ / ((2 * h : ℕ) : ℝ)) i j) / rho i j := by
    rw [← sum_two fun i j => ab (lph (φ / ((2 * h : ℕ) : ℝ)) i j) / rho i j, mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [hlq]
    show 4 * X ^ 2 * (ab (lph (φ / ((2 * h : ℕ) : ℝ)) (q 0) (q 1)) * (1 / (5 / 2 * X / M₁ * rho (q 0) (q 1)))) = _
    have := (hρ q).ne'
    have hr : rho (q 0) (q 1) ≠ 0 := this
    field_simp; ring
  rw [hns, ← hV, hVL] at key
  set Λ : ℝ := ((2 * h : ℕ) : ℝ) with hΛ
  set N : ℝ := ∑ i : ZMod (2 * h), ∑ j : ZMod (2 * h), ab (lph (φ / Λ) i j) / rho i j with hNdef
  have hW : 0 ≤ 2365 / 10000 * Λ ^ 2 + 1 / (Λ * l₁) := by positivity
  have n1 : 8 / 5 * X * M₁ * N ≤ 8 / 5 * X * (9123 / 10000) * (2365 / 10000 * Λ ^ 2 + 1 / (Λ * l₁)) := by
    refine (mul_le_mul_of_nonneg_left hN (by positivity)).trans (mul_le_mul_of_nonneg_right ?_ hW)
    exact mul_le_mul_of_nonneg_left hMle (by positivity)
  have n2 : 8 / 5 * X * (9123 / 10000) * (1 / (Λ * l₁)) = 9123 / 400000 * (1 / Λ) := by rw [hX]; field_simp; norm_num
  have n3 : X / l₁ = 1 / 64 := by rw [hX]; field_simp
  have n4 : 1 / (40 * Λ) = 1 / 40 * (1 / Λ) := by field_simp
  -- size of `l₁`
  have hb : 999 / 1000 * (φ / Λ) ^ 2 ≤ l₁ := by
    have hx : |φ / Λ| ≤ 1 / 1000 := by
      rw [abs_div, abs_of_pos hLp, div_le_iff₀ hLp]; have := Real.pi_le_four; linarith
    have hx2 : (φ / Λ) ^ 2 ≤ 1 / 1000000 := by rw [← sq_abs]; nlinarith [abs_nonneg (φ / Λ)]
    have hb := abs_le.1 (Real.cos_bound (x := φ / Λ) (by linarith))
    have hx4 : |φ / Λ| ^ 4 = (φ / Λ) ^ 2 * (φ / Λ) ^ 2 := by rw [← sq_abs (φ / Λ)]; ring
    rw [hx4] at hb
    have := sq_nonneg (φ / Λ)
    rw [hl₁]; nlinarith [hb.2]
  have n5 : 999 / 1000 * φ ^ 2 ≤ l₁ * Λ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hb (sq_nonneg Λ)
    have e : 999 / 1000 * (φ / Λ) ^ 2 * Λ ^ 2 = 999 / 1000 * φ ^ 2 := by field_simp
    linarith
  have n6 : 0 ≤ 1 / Λ := by positivity
  have n7 : X * Λ ^ 2 = 1 / 64 * (l₁ * Λ ^ 2) := by rw [hX]; ring
  have n8 : X ≤ 1 / 64000 := by rw [hX]; linarith
  have n9 : 0 ≤ l₁ * Λ ^ 2 := by positivity
  have n10 : X * (X * Λ ^ 2) ≤ 1 / 64000 * (X * Λ ^ 2) := mul_le_mul_of_nonneg_right n8 (by rw [n7]; positivity)
  rw [n3] at key
  rw [mul_add, n2, show 8 / 5 * X * (9123 / 10000) * (2365 / 10000 * Λ ^ 2) = 8 / 5 * (9123 / 10000) * (2365 / 10000) * (X * Λ ^ 2) by ring] at n1
  rw [n4]
  have key2 : E₀ + (X * Λ ^ 2 * (1 - 1 / 64 - 5 / 8) - 2 * (X * (X * Λ ^ 2)) - 8 / 5 * X * M₁ * N) ≤ E := by
    refine le_trans (le_of_eq ?_) key
    push_cast; ring
  linarith
end XYT
