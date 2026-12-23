/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYTwist.CorrMaster
import XYTwist.Plane

/-!
# The correlated measurement for plane waves, and the lower bound with one lattice sum

`waves a D`: a measurement with the spectral weight `D q > 0`, `D (-q) = D q`, and `D (q + Q) = D q` for a shift `Q` that changes the sign of every `e^{i q_μ}`
(the momentum `(π, …, π)`): then neighbours are not correlated.  Noise of the mode `q`: `1 / D q`.  `D₀` = mean of `D`.
`corr_bound`: `E(A) ≥ E(0) + X V (1 - X/l₁ - 2 X - 2 β d) - ∑_q 4 X² (1 - β l_q)² / (l_q D_q)`, if the mean of `D` is `16 β X`.
-/

open Matrix Finset
open scoped ComplexConjugate

namespace XYT
variable {d L : ℕ} [NeZero L]

theorem wv_neg_left (q x : Site d L) : wv (-q) x = conj (wv q x) := by rw [wv_symm, wv_neg, wv_symm]
theorem nv_real : conj (nv d L) = nv d L := by unfold nv; exact Complex.conj_ofReal _

/-- `√(D q / V)`. -/
noncomputable def sB (D : Site d L → ℝ) (q : Site d L) : ℝ := √(D q / Fintype.card (Site d L))

theorem card_pos' : (0 : ℝ) < Fintype.card (Site d L) := by exact_mod_cast Fintype.card_pos

theorem B_sum (D : Site d L → ℝ) (hD : ∀ q, 0 < D q) (x y : Site d L) :
    ∑ ν : Site d L × Bool, (sB D ν.1 * (if ν.2 = true then (wv ν.1 x).re else (wv ν.1 x).im)) * (sB D ν.1 * (if ν.2 = true then (wv ν.1 y).re else (wv ν.1 y).im))
      = (Fintype.card (Site d L) : ℝ)⁻¹ * (∑ q, (D q : ℂ) * wv q (y - x)).re := by
  rw [Fintype.sum_prod_type, Complex.re_sum, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  have h1 : sB D q * sB D q = D q * (Fintype.card (Site d L) : ℝ)⁻¹ := by
    unfold sB; rw [Real.mul_self_sqrt (div_nonneg (hD q).le card_pos'.le), div_eq_mul_inv]
  have h2 : wv q (y - x) = wv q y * conj (wv q x) := by rw [sub_eq_add_neg, wv_add, wv_neg]
  rw [Fintype.sum_bool, h2, Complex.re_ofReal_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  simp only [if_true, Bool.false_eq_true, if_false]
  linear_combination ((wv q x).re * (wv q y).re + (wv q x).im * (wv q y).im) * h1

/-- The estimate of the mode `q` uses the outcomes of `q` and `-q`. -/
noncomputable def rq (D : Site d L → ℝ) (q : Site d L) (ν : Site d L × Bool) : ℂ :=
  nv d L * (1 / 2) * ((sB D q)⁻¹ : ℝ) * (if ν.2 = true then (if ν.1 = q then 1 else 0) + (if ν.1 = -q then 1 else 0)
    else -Complex.I * ((if ν.1 = q then 1 else 0) - (if ν.1 = -q then 1 else 0)))

noncomputable def waves (a : Fin d → ℝ) (D : Site d L → ℝ) (hD : ∀ q, 0 < D q) (he : ∀ q, D (-q) = D q) (Q : Site d L)
    (hQ : ∀ q, D (q + Q) = D q) (hQ' : ∀ μ, (ZMod.stdAddChar (Q μ) : ℂ) = -1) : Meas (plane (L := L) a).toModes (Site d L × Bool) where
  B ν x := sB D ν.1 * (if ν.2 = true then (wv ν.1 x).re else (wv ν.1 x).im)
  r := rq D
  D₀ := (Fintype.card (Site d L) : ℝ)⁻¹ * ∑ q, D q
  nu q := 1 / D q
  unb q x := by
    show _ = conj (nv d L * wv q x)
    have hs : 0 < sB D q := Real.sqrt_pos.2 (div_pos (hD q) card_pos')
    have hs' : sB D (-q) = sB D q := by unfold sB; rw [he]
    have hsc : ((sB D q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, rq, if_true, Bool.false_eq_true, if_false]
    have e : ∀ p : Site d L, nv d L * (1 / 2) * ((sB D q)⁻¹ : ℝ) * ((if p = q then 1 else 0) + (if p = -q then 1 else 0)) * ((sB D p * (wv p x).re : ℝ) : ℂ)
        + nv d L * (1 / 2) * ((sB D q)⁻¹ : ℝ) * (-Complex.I * ((if p = q then 1 else 0) - (if p = -q then 1 else 0))) * ((sB D p * (wv p x).im : ℝ) : ℂ)
        = (if p = q then nv d L * (1 / 2) * ((sB D q)⁻¹ : ℝ) * ((sB D p : ℝ) * ((wv p x).re - Complex.I * (wv p x).im)) else 0)
          + (if p = -q then nv d L * (1 / 2) * ((sB D q)⁻¹ : ℝ) * ((sB D p : ℝ) * ((wv p x).re + Complex.I * (wv p x).im)) else 0) := by
      intro p; split_ifs <;> push_cast <;> ring
    simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, if_true, hs', wv_neg_left, Complex.conj_re, Complex.conj_im]
    have h1 : conj (wv q x) = (wv q x).re - Complex.I * (wv q x).im := by
      apply Complex.ext <;> simp
    rw [map_mul, nv_real, h1]; push_cast; field_simp; ring
  noise q := by
    have hs : 0 < sB D q := Real.sqrt_pos.2 (div_pos (hD q) card_pos')
    have h1 : sB D q * sB D q = D q * (Fintype.card (Site d L) : ℝ)⁻¹ := by
      unfold sB; rw [Real.mul_self_sqrt (div_nonneg (hD q).le card_pos'.le), div_eq_mul_inv]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, rq, if_true, Bool.false_eq_true, if_false]
    have e : ∀ p : Site d L, conj (nv d L * (1 / 2) * ((sB D q)⁻¹ : ℝ) * ((if p = q then 1 else 0) + (if p = -q then 1 else 0)))
          * (nv d L * (1 / 2) * ((sB D q)⁻¹ : ℝ) * ((if p = q then 1 else 0) + (if p = -q then 1 else 0)))
        + conj (nv d L * (1 / 2) * ((sB D q)⁻¹ : ℝ) * (-Complex.I * ((if p = q then 1 else 0) - (if p = -q then 1 else 0))))
          * (nv d L * (1 / 2) * ((sB D q)⁻¹ : ℝ) * (-Complex.I * ((if p = q then 1 else 0) - (if p = -q then 1 else 0))))
        = conj (nv d L) * nv d L * (1 / 2) * (((sB D q)⁻¹ * (sB D q)⁻¹ : ℝ) : ℂ) * ((if p = q then 1 else 0) + (if p = -q then 1 else 0)) := by
      intro p
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_div₀, map_one, Complex.conj_ofNat, map_add, map_sub]
      split_ifs <;> simp only [map_one, map_zero] <;> push_cast <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
    simp only [e]
    rw [← mul_sum, sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_univ _), if_pos (mem_univ _), ← mul_inv, h1]
    have h2 := nv_sq (d := d) (L := L)
    have hDc : ((D q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hD q).ne'
    have hVc : ((Fintype.card (Site d L) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast card_pos'.ne'
    push_cast at hVc ⊢
    rw [mul_inv, inv_inv]
    linear_combination ((D q : ℂ)⁻¹) * h2
  dB x := by
    have h := B_sum D hD x x
    simp only [pow_two]
    refine h.trans ?_
    congr 1
    rw [sub_self]; simp only [wv_zero, mul_one]; rw [← Complex.ofReal_sum, Complex.ofReal_re]
  nb b := by
    refine (B_sum D hD b.1 (tip b)).trans ?_
    rw [show tip b - b.1 = Pi.single b.2 1 by rw [tip, add_sub_cancel_left]]
    have h : ∑ q, (D q : ℂ) * wv q (Pi.single b.2 1) = 0 := by
      have h1 : ∑ q, (D q : ℂ) * wv q (Pi.single b.2 1) = -∑ q, (D q : ℂ) * wv q (Pi.single b.2 1) := by
        conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight Q)]
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun q _ => ?_
        show (D (q + Q) : ℂ) * wv (q + Q) (Pi.single b.2 1) = _
        rw [hQ, wv_single, wv_single, Pi.add_apply, AddChar.map_add_eq_mul, hQ']; ring
      exact self_eq_neg.1 h1
    rw [h, Complex.zero_re, mul_zero]

/-- The sum of `s_j`. -/
theorem sum_ss {A : Bond d L → ℝ} {J : Type} [Fintype J] [DecidableEq J] (m : FullModes A J) {ψ : Cfg (Site d L) → ℂ} (hψ : nrm ψ = 1) :
    ∑ j, Meas.ss ψ m.toModes j = (Fintype.card (Site d L) : ℝ) / 2 := by
  have h : ∀ α, ∑ j, Meas.sa ψ m.toModes α j = (Fintype.card (Site d L) : ℂ) / 4 := by
    intro α; unfold Meas.sa
    rw [sum_comm]
    calc _ = ∑ x : Site d L, (1 / 4 : ℂ) := sum_congr rfl fun x _ => by
          rw [sum_comm, sum_eq_single x (fun y _ hy => ?_) (by simp)]
          · rw [← Finset.sum_mul, m.comp, if_pos rfl, one_mul, pp_self, hψ]; push_cast; ring
          · rw [← Finset.sum_mul, m.comp, if_neg (Ne.symm hy), zero_mul]
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  unfold Meas.ss
  rw [← Complex.re_sum, sum_add_distrib, h, h, show (Fintype.card (Site d L) : ℂ) / 4 + (Fintype.card (Site d L) : ℂ) / 4 = (((Fintype.card (Site d L) : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]
theorem ss_nonneg {A : Bond d L → ℝ} {J : Type} [Fintype J] [DecidableEq J] (m : Modes A J) (ψ : Cfg (Site d L) → ℂ) (j : J) : 0 ≤ Meas.ss ψ m j := by
  have h : ∀ α, Meas.sa ψ m α j = ((nrm ((∑ y, conj (m.u j y) • sp α y) *ᵥ ψ) : ℝ) : ℂ) := by
    intro α
    rw [Modes.nrm_mulVec, conjTranspose_sum, Finset.sum_mul, ev_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ev_sum]
    exact sum_congr rfl fun y _ => by rw [conjTranspose_smul, sp_H, RCLike.star_def, Complex.conj_conj, smul_mul_smul_comm, ev_smul]
  unfold Meas.ss; rw [h, h, ← Complex.ofReal_add, Complex.ofReal_re]; exact add_nonneg (nrm_nonneg _) (nrm_nonneg _)

theorem exp_two {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) : 1 - Real.exp (-(2 * y)) ≤ 2 * y ∧ 2 * y - 2 * y ^ 2 ≤ 1 - Real.exp (-(2 * y)) := by
  refine ⟨by linarith [Real.add_one_le_exp (-(2 * y))], ?_⟩
  have h5 := Real.exp_pos (-y)
  have h7 := Real.quadratic_le_exp_of_nonneg h0.le
  have h8 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
  have h9 := mul_le_mul_of_nonneg_left h7 h5.le
  rw [h8] at h9
  have hq : 0 < 1 + y + y ^ 2 / 2 := by positivity
  have h10 : Real.exp (-y) ≤ 1 / (1 + y + y ^ 2 / 2) := by rw [le_div_iff₀ hq]; exact h9
  have h2 : Real.exp (-(2 * y)) = Real.exp (-y) ^ 2 := by rw [pow_two, ← Real.exp_add]; congr 1; ring
  have h11 : Real.exp (-y) ^ 2 ≤ (1 / (1 + y + y ^ 2 / 2)) ^ 2 := pow_le_pow_left₀ h5.le h10 2
  have h12 : (1 / (1 + y + y ^ 2 / 2)) ^ 2 ≤ 1 - 2 * y + 2 * y ^ 2 := by
    rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
    nlinarith [pow_pos h0 2, pow_pos h0 3, pow_pos h0 4, pow_pos h0 5, pow_pos h0 6]
  rw [h2]; linarith

theorem wn_le {X β l δ : ℝ} (hX : 0 < X) (hβ : 0 < β) (hl : 0 < l) (hl8 : l ≤ 8) (h0 : 0 ≤ δ) (h1 : δ ≤ 2 * (β * X)) (h2 : 2 * (β * X) - 2 * (β * X) ^ 2 ≤ δ) :
    2 * X - (16 * β ^ 2 + 4 * β) * X ^ 2 ≤ 2 * X * (1 - β * l) * (1 - δ) + δ * l := by
  have a1 : (2 * (β * X) - 2 * (β * X) ^ 2) * l ≤ δ * l := mul_le_mul_of_nonneg_right h2 hl.le
  have a2 : δ * (1 - β * l) ≤ 2 * (β * X) := by have := mul_nonneg h0 (mul_pos hβ hl).le; linarith
  have a3 : 2 * X * (δ * (1 - β * l)) ≤ 2 * X * (2 * (β * X)) := mul_le_mul_of_nonneg_left a2 (by linarith)
  have a4 : 2 * (β * X) ^ 2 * l ≤ 2 * (β * X) ^ 2 * 8 := mul_le_mul_of_nonneg_left hl8 (by positivity)
  linarith

theorem ws_le {X β l l₁ δ : ℝ} (hX : 0 < X) (hβ : 0 < β) (hβ' : β ≤ 5 / 32) (hl1 : 0 < l₁) (hl : l₁ ≤ l) (hl8 : l ≤ 8) (h0 : 0 ≤ δ) (h1 : δ ≤ 2 * (β * X)) :
    -(β * X ^ 2 + 2 * X ^ 2 / l₁) ≤ 2 * X * (1 - β * l) * δ - 2 * X ^ 2 * (1 - β * l) ^ 2 * (1 / l) := by
  have hl0 : 0 < l := hl1.trans_le hl
  have hb0 : 0 < β * l := mul_pos hβ hl0
  have hb1 : β * l ≤ 5 / 4 := by have := mul_le_mul hβ' hl8 hl0.le (by norm_num); linarith
  have a1 : -(1 / 4 * (2 * (β * X))) ≤ (1 - β * l) * δ := by
    have : -(1 / 4) * δ ≤ (1 - β * l) * δ := mul_le_mul_of_nonneg_right (by linarith) h0
    linarith
  have a2 : 2 * X * -(1 / 4 * (2 * (β * X))) ≤ 2 * X * ((1 - β * l) * δ) := mul_le_mul_of_nonneg_left a1 (by linarith)
  have a3 : (1 - β * l) ^ 2 ≤ 1 := by nlinarith
  have a4 : (1 - β * l) ^ 2 * (1 / l) ≤ 1 * (1 / l₁) := mul_le_mul a3 (one_div_le_one_div_of_le hl1 hl) (by positivity) zero_le_one
  have a5 : 2 * X ^ 2 * ((1 - β * l) ^ 2 * (1 / l)) ≤ 2 * X ^ 2 * (1 * (1 / l₁)) := mul_le_mul_of_nonneg_left a4 (by positivity)
  have a6 : 2 * X ^ 2 / l₁ = 2 * X ^ 2 * (1 * (1 / l₁)) := by ring
  rw [a6]; linarith

set_option maxHeartbeats 800000 in
theorem corr_bound {A : Bond d L → ℝ} {J N : Type} [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N] (m : FullModes A J) (M : Meas m.toModes N) (hL : Even L)
    {E₀ E : ℝ} (h₀ : IsLowest (H (d := d) (L := L) 0) E₀) (hE : IsLowest (H A) E)
    {l₁ X β : ℝ} (hl : 0 < l₁) (hj : ∀ j, l₁ ≤ m.l j) (hj' : ∀ j, m.l j ≤ 8) (hX : 0 < X) (hβ : 0 < β) (hβ' : β ≤ 5 / 32) (hd : d ≤ 2) (hD : M.D₀ = 16 * β * X)
    (hX1 : β * X ≤ 1) :
    E₀ + X * (Fintype.card (Site d L) : ℝ) * (1 - X / l₁ - 2 * X - 2 * β * d) - ∑ j, 4 * X ^ 2 * ((1 - β * m.l j) ^ 2 / m.l j * M.nu j) ≤ E := by
  obtain ⟨φ, hφ, hφ'⟩ := hE.1
  obtain ⟨ψ, hψ, hψE⟩ : ∃ ψ : Cfg (Site d L) → ℂ, nrm ψ = 1 ∧ (ev ψ (H A)).re = E := by
    have hp := nrm_pos hφ
    refine ⟨(((Real.sqrt (nrm φ))⁻¹ : ℝ) : ℂ) • φ, ?_, ?_⟩
    · have e0 : ∀ c : ℝ, nrm ((c : ℂ) • φ) = c * c * nrm φ := fun c => by
        unfold nrm; rw [mul_sum]
        exact sum_congr rfl fun x _ => by rw [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
      rw [e0, ← mul_inv, Real.mul_self_sqrt hp.le]; exact inv_mul_cancel₀ hp.ne'
    · have e1 : ev φ (H A) = ((E * nrm φ : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, ← ev_one, ← ev_smul]; unfold ev; rw [hφ', smul_mulVec, one_mulVec]
      have e2 : ev ((((Real.sqrt (nrm φ))⁻¹ : ℝ) : ℂ) • φ) (H A) = (((Real.sqrt (nrm φ))⁻¹ * (Real.sqrt (nrm φ))⁻¹ : ℝ) : ℂ) * ev φ (H A) := by
        unfold ev
        rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, RCLike.star_def, Complex.conj_ofReal]; push_cast; ring
      rw [e2, e1, ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_inv, Real.mul_self_sqrt hp.le]
      field_simp
  set V : ℝ := (Fintype.card (Site d L) : ℝ) with hV
  have hB : (Fintype.card (Bond d L) : ℝ) = d * V := by rw [Fintype.card_prod, Fintype.card_fin, hV]; push_cast; ring
  have hV0 : 0 ≤ V := Nat.cast_nonneg _
  have r1 := m.sum_occ hψ
  have r1' := sum_ss m hψ
  have r2 := m.sum_l_occ hL hψ
  rw [hB, hψE] at r2
  have hbX : 0 < β * X := mul_pos hβ hX
  -- the overlap
  have ho : M.o = Real.exp (-(2 * (β * X))) := by unfold Meas.o; rw [hD]; congr 1; ring
  obtain ⟨o1, o2⟩ := exp_two hbX hX1
  rw [← ho] at o1 o2
  have o3 : 0 ≤ 1 - M.o := by rw [ho]; linarith [Real.exp_le_one_iff.2 (show -(2 * (β * X)) ≤ 0 by linarith)]
  have key := M.corr_master ψ hL h₀ hψ (fun j => 2 * X * (1 - β * m.l j) / m.l j)
  rw [hψE, hB] at key
  set δ : ℝ := 1 - M.o with hδ
  have hoδ : M.o = 1 - δ := by rw [hδ]; ring
  rw [hoδ] at key
  have hlj : ∀ j, 0 < m.l j := fun j => hl.trans_le (hj j)
  have hterm : ∀ j, (2 * X - (16 * β ^ 2 + 4 * β) * X ^ 2) * m.occ ψ j - (β * X ^ 2 + 2 * X ^ 2 / l₁) * Meas.ss ψ m.toModes j
      - 4 * X ^ 2 * ((1 - β * m.l j) ^ 2 / m.l j * M.nu j) - δ * (m.l j * m.occ ψ j)
      ≤ m.l j * (2 * X * (1 - β * m.l j) / m.l j * ((1 - δ) * m.occ ψ j + δ * Meas.ss ψ m.toModes j)
        - (2 * X * (1 - β * m.l j) / m.l j) ^ 2 * Meas.ss ψ m.toModes j / 2 - (2 * X * (1 - β * m.l j) / m.l j) ^ 2 * M.nu j) := by
    intro j
    have h3 := hlj j
    have h4 := m.occ_nonneg ψ j
    have h4' := ss_nonneg m.toModes ψ j
    have e : m.l j * (2 * X * (1 - β * m.l j) / m.l j * ((1 - δ) * m.occ ψ j + δ * Meas.ss ψ m.toModes j)
        - (2 * X * (1 - β * m.l j) / m.l j) ^ 2 * Meas.ss ψ m.toModes j / 2 - (2 * X * (1 - β * m.l j) / m.l j) ^ 2 * M.nu j)
        = (2 * X * (1 - β * m.l j) * (1 - δ)) * m.occ ψ j + (2 * X * (1 - β * m.l j) * δ - 2 * X ^ 2 * (1 - β * m.l j) ^ 2 * (1 / m.l j)) * Meas.ss ψ m.toModes j
          - 4 * X ^ 2 * ((1 - β * m.l j) ^ 2 / m.l j * M.nu j) := by field_simp; ring
    rw [e]
    have g1 := mul_le_mul_of_nonneg_right (wn_le hX hβ h3 (hj' j) o3 o1 o2) h4
    have g2 := mul_le_mul_of_nonneg_right (ws_le hX hβ hβ' hl (hj j) (hj' j) o3 o1) h4'
    linarith
  have hsum := sum_le_sum fun j (_ : j ∈ (univ : Finset J)) => hterm j
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, r1, r1', r2] at hsum
  rw [← mul_sum]
  have hd' : (d : ℝ) ≤ 2 := by exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hdV : 0 ≤ d * V := mul_nonneg hd0 hV0
  have k1 : δ * (d * V) ≤ 2 * (β * X) * (d * V) := mul_le_mul_of_nonneg_right o1 hdV
  have k2 : δ ^ 2 / 2 * (d * V) ≤ (2 * (β * X)) ^ 2 / 2 * (2 * V) := by
    have : δ ^ 2 ≤ (2 * (β * X)) ^ 2 := pow_le_pow_left₀ o3 o1 2
    exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hd' hV0) hdV (by positivity)
  have k3 : X ^ 2 * V * (8 * β ^ 2 + 5 / 2 * β + 4 * β ^ 2) ≤ X ^ 2 * V * 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have k4 : 2 * X ^ 2 / l₁ * (V / 2) = X * V * (X / l₁) := by ring
  have k5 : X * V * (1 - X / l₁ - 2 * X - 2 * β * d) = X * V - X * V * (X / l₁) - 2 * (X ^ 2 * V) - 2 * (β * X) * (d * V) := by ring
  rw [k5, ← k4]
  linarith
end XYT
