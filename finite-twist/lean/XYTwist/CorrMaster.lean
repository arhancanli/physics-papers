/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYTwist.Corr

/-! # The master inequality for a correlated measurement: `Meas.corr_master` (see `XYTwist/Corr.lean`) -/

open Matrix Finset MeasureTheory
open scoped ComplexConjugate

namespace XYT
variable {d L : ℕ} [NeZero L] {A : Bond d L → ℝ} {J : Type} [Fintype J] [DecidableEq J]

/-- Gaussian domination in the modes: any numbers `e j` in one state. -/
theorem Modes.gd_modes (m : Modes A J) (hL : Even L) {E₀ : ℝ} (h₀ : IsLowest (H (d := d) (L := L) 0) E₀) (φ : Cfg (Site d L) → ℂ) (e : J → ℂ) :
    0 ≤ (ev φ (H A) - E₀ * nrm φ - ∑ j, (m.l j : ℂ) * (2 * (conj (e j) * ∑ y, conj (m.u j y) * ev φ (S y)) - conj (e j) * e j * nrm φ)).re := by
  let z : Site d L → ℂ := fun x => ∑ j, e j * m.u j x
  have hz : ∀ j, ∑ x, conj (m.u j x) * z x = e j := fun j => m.expand j e
  have h1 := gd_ev hL h₀ A (fun b => z b.1 - Complex.exp (Complex.I * A b) * z (tip b)) φ
  have e1 := congrArg Complex.re (m.diag z fun y => ev φ (S y))
  have e2 := congrArg Complex.re (m.diag z z)
  simp only [hz] at e1 e2
  rw [Complex.re_sum] at e1 e2
  have e3 : ∀ b : Bond d L, ev φ (D A b) = ev φ (S b.1) - Complex.exp (Complex.I * A b) * ev φ (S (tip b)) := fun b => by rw [D, ev_sub, ev_smul]
  have e4 : ∀ c : ℂ, Complex.normSq c = (conj c * c).re := fun c => by rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  simp only [e3, e4] at h1
  rw [sum_sub_distrib, ← mul_sum, e1, ← sum_mul, e2] at h1
  have e5 : ∑ j, (m.l j : ℂ) * (2 * (conj (e j) * ∑ y, conj (m.u j y) * ev φ (S y)) - conj (e j) * e j * nrm φ)
      = 2 * ∑ j, (m.l j : ℂ) * (conj (e j) * ∑ y, conj (m.u j y) * ev φ (S y)) - (∑ j, (m.l j : ℂ) * (conj (e j) * e j)) * nrm φ := by
    rw [mul_sum, Finset.sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [e5]
  simp only [Complex.sub_re, Complex.re_mul_ofReal, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    Complex.ofReal_im, mul_zero] at h1 ⊢
  linarith

/-- A correlated measurement for the modes `m`. -/
structure Meas (m : Modes A J) (N : Type) [Fintype N] [DecidableEq N] where
  B : N → Site d L → ℝ
  r : J → N → ℂ
  D₀ : ℝ
  nu : J → ℝ
  unb : ∀ j x, ∑ ν, r j ν * (B ν x : ℂ) = conj (m.u j x)
  noise : ∀ j, ∑ ν, conj (r j ν) * r j ν = nu j
  dB : ∀ x, ∑ ν, B ν x ^ 2 = D₀
  nb : ∀ b : Bond d L, ∑ ν, B ν b.1 * B ν (tip b) = 0

namespace Meas
variable {m : Modes A J} {N : Type} [Fintype N] [DecidableEq N] (M : Meas m N) (ψ : Cfg (Site d L) → ℂ)

/-- The overlap `exp (-D₀/8)`. -/
noncomputable def o : ℝ := Real.exp (-M.D₀ / 8)
/-- The phase of the component. -/
noncomputable def ph (α : Bool) : ℂ := if α = true then 1 else -Complex.I
theorem ph_unit (α : Bool) : conj (ph α) * ph α = 1 := by cases α <;> simp [ph]
theorem S_ph (α : Bool) (y : Site d L) : S y = ph α • sp α y + ph (!α) • sp (!α) y := by
  rw [S_sp]; cases α
  · simp only [ph, Bool.not_false, if_true, Bool.false_eq_true, if_false, one_smul, neg_smul]; abel
  · simp only [ph, Bool.not_true, if_true, Bool.false_eq_true, if_false, one_smul, neg_smul]; abel

/-- The estimate of the mode `j`. -/
noncomputable def est (j : J) (ξ : N → ℝ) : ℂ := ∑ ν, M.r j ν * (ξ ν : ℂ)
/-- `⟨S¹_x S¹_y + S²_x S²_y⟩`. -/
noncomputable def sy (x y : Site d L) : ℂ := ev ψ (sp true x * sp true y) + ev ψ (sp false x * sp false y)
/-- `∑ u_j(x) conj u_j(y) ⟨S^α_x S^α_y⟩`. -/
noncomputable def sa (m : Modes A J) (α : Bool) (j : J) : ℂ := ∑ x, ∑ y, m.u j x * conj (m.u j y) * ev ψ (sp α x * sp α y)

theorem cross (α : Bool) (j : J) : HI (fun ξ => conj (ph α * M.est j ξ) * ∑ y, conj (m.u j y) * ev (Kr α M.B ξ *ᵥ ψ) (S y))
    (∑ x, ∑ y, m.u j x * conj (m.u j y) * (ev ψ (sp α x * sp α y)
      + (if x = y then 0 else M.o * (conj (ph α) * ph (!α) * ev ψ (sp α x * sp (!α) y))))) := by
  have h := HI.sum (univ : Finset N) fun ν _ => HI.sum (univ : Finset (Site d L)) fun y _ =>
    (((M_P α M.B ψ ν y).mul 1).add ((M_Q α M.B ψ M.dB ν y).mul (conj (ph α) * ph (!α)))).mul (conj (M.r j ν) * conj (m.u j y))
  refine HI.congr h (fun ξ => ?_) ?_
  · have e0 : conj (ph α * M.est j ξ) = ∑ ν, conj (ph α) * (conj (M.r j ν) * (ξ ν : ℂ)) := by
      unfold est; rw [map_mul, map_sum, mul_sum]; exact sum_congr rfl fun ν _ => by rw [map_mul, Complex.conj_ofReal]
    rw [e0, Finset.sum_mul]
    refine sum_congr rfl fun ν _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [S_ph α y, ev_add, ev_smul, ev_smul]
    linear_combination (conj (M.r j ν) * (ξ ν : ℂ) * conj (m.u j y) * ev (Kr α M.B ξ *ᵥ ψ) (sp α y)) * ph_unit α
  · have hu : ∀ x, m.u j x = ∑ ν, conj (M.r j ν) * (M.B ν x : ℂ) := fun x => by
      have := congrArg conj (M.unb j x)
      rw [Complex.conj_conj, map_sum] at this
      rw [← this]; exact sum_congr rfl fun ν _ => by rw [map_mul, Complex.conj_ofReal]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [show ∑ x, m.u j x * conj (m.u j y) * (ev ψ (sp α x * sp α y) + (if x = y then 0 else M.o * (conj (ph α) * ph (!α) * ev ψ (sp α x * sp (!α) y))))
        = ∑ x, ∑ ν, conj (M.r j ν) * (M.B ν x : ℂ) * (conj (m.u j y) * (ev ψ (sp α x * sp α y)
          + (if x = y then 0 else M.o * (conj (ph α) * ph (!α) * ev ψ (sp α x * sp (!α) y))))) from
      sum_congr rfl fun x _ => by rw [← Finset.sum_mul, ← hu]; ring]
    rw [sum_comm]
    refine sum_congr rfl fun ν _ => ?_
    rw [one_mul, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    unfold o; split_ifs <;> push_cast <;> ring

theorem noise_mean (α : Bool) (j : J) : HI (fun ξ => conj (ph α * M.est j ξ) * (ph α * M.est j ξ) * nrm (Kr α M.B ξ *ᵥ ψ))
    (sa ψ m α j + M.nu j * nrm ψ) := by
  have h := HI.sum (univ : Finset N) fun ν _ => HI.sum (univ : Finset N) fun μ _ => (e2 α M.B ψ ν μ).mul (conj (M.r j ν) * M.r j μ)
  refine HI.congr h (fun ξ => ?_) ?_
  · unfold est
    rw [map_mul, show ∀ a b c d e : ℂ, a * b * (c * d) * e = a * c * (b * d * e) from fun a b c d e => by ring, ph_unit, one_mul, map_sum, sum_mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun ν _ => ?_
    rw [Finset.sum_mul]
    exact sum_congr rfl fun μ _ => by rw [map_mul, Complex.conj_ofReal]; ring
  · have hs : ∀ σ : Cfg (Site d L), ∑ ν, M.r j ν * (am M.B σ ν : ℂ) = ∑ x, conj (m.u j x) * vl (σ x) := fun σ => by
      unfold am; push_cast
      simp only [mul_sum]
      rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
      rw [← M.unb, Finset.sum_mul]; exact sum_congr rfl fun ν _ => by ring
    have h1 : ∑ ν, ∑ μ, conj (M.r j ν) * M.r j μ * ev ψ (Dg α fun σ => ((am M.B σ ν * am M.B σ μ + if ν = μ then 1 else 0 : ℝ) : ℂ))
        = ev ψ (Dg α fun σ => (∑ x, ∑ y, m.u j x * conj (m.u j y) * ((vl (σ x) : ℂ) * vl (σ y))) + (M.nu j : ℂ) * 1) := by
      simp only [← ev_smul, ← Dg_smul, ← ev_sum, ← Dg_sum]
      congr 2; funext σ
      have h2 : ∑ x, ∑ y, m.u j x * conj (m.u j y) * ((vl (σ x) : ℂ) * vl (σ y)) = conj (∑ x, conj (m.u j x) * (vl (σ x) : ℂ)) * ∑ y, conj (m.u j y) * (vl (σ y) : ℂ) := by
        rw [map_sum, sum_mul_sum]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [map_mul, Complex.conj_conj, Complex.conj_ofReal]; ring
      rw [h2, ← hs, map_sum, sum_mul_sum, ← M.noise j, mul_one, ← sum_add_distrib]
      refine sum_congr rfl fun ν _ => ?_
      rw [show conj (M.r j ν) * M.r j ν = ∑ μ, conj (M.r j ν) * M.r j μ * (if ν = μ then 1 else 0) by simp, ← sum_add_distrib]
      refine sum_congr rfl fun μ _ => ?_
      rw [map_mul, Complex.conj_ofReal]; split_ifs <;> push_cast <;> ring
    rw [h1, Dg_add, ev_add, Dg_smul, ev_smul, Dg_one, ev_one, Dg_sum, ev_sum, sa]
    congr 1; refine sum_congr rfl fun x _ => ?_
    rw [Dg_sum, ev_sum]; exact sum_congr rfl fun y _ => by rw [Dg_smul, ev_smul, dg_vl2]

/-- One bond. -/
theorem bond (α : Bool) {x y : Site d L} (hxy : x ≠ y) (h0 : ∑ ν, M.B ν x * M.B ν y = 0) : HI (fun ξ => ev (Kr α M.B ξ *ᵥ ψ) ((S x)ᴴ * S y))
    (ev ψ (sp α x * sp α y) + M.o ^ 2 * ev ψ (sp (!α) x * sp (!α) y)
      + M.o * (ev ψ ((S x)ᴴ * S y) - ev ψ (sp α x * sp α y) - ev ψ (sp (!α) x * sp (!α) y))) := by
  have hS : (S x)ᴴ * S y = sp α x * sp α y + sp (!α) x * sp (!α) y + (conj (ph α) * ph (!α)) • (sp α x * sp (!α) y)
      + (conj (ph (!α)) * ph α) • (sp α y * sp (!α) x) := by
    rw [S_ph α x, S_ph α y, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, sp_H, sp_H, add_mul, mul_add, mul_add, RCLike.star_def,
      smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, ph_unit, ph_unit, one_smul, one_smul, sp_comm (!α) α hxy]
    abel
  have hD := M.dB
  have h := (((E_PP α M.B ψ x y).add (E_QQ α M.B ψ hD hxy h0)).add ((E_PQ α M.B ψ hD x y).mul (conj (ph α) * ph (!α)))).add
    ((E_PQ α M.B ψ hD y x).mul (conj (ph (!α)) * ph α))
  refine HI.congr h (fun ξ => ?_) ?_
  · rw [hS]; simp only [ev_add, ev_smul]
  · rw [hS]; simp only [ev_add, ev_smul]; unfold o; push_cast; ring

/-- The energy, both components together. -/
theorem energy (hL : Even L) (α : Bool) : ∃ I : Bool → ℂ, (∀ α, HI (fun ξ => ev (Kr α M.B ξ *ᵥ ψ) (H A)) (I α)) ∧
    (I true + I false).re ≤ 2 * M.o * (ev ψ (H A)).re + (1 - M.o) ^ 2 * (Fintype.card (Bond d L) * nrm ψ) := by
  let T : Bool → Site d L → Site d L → ℂ := fun α x y => ev ψ (sp α x * sp α y) + M.o ^ 2 * ev ψ (sp (!α) x * sp (!α) y)
      + M.o * (ev ψ ((S x)ᴴ * S y) - ev ψ (sp α x * sp α y) - ev ψ (sp (!α) x * sp (!α) y))
  refine ⟨fun α => -1 * ∑ b, (Complex.exp (Complex.I * A b) * T α b.1 (tip b) + Complex.exp (-(Complex.I * A b)) * T α (tip b) b.1), fun α => ?_, ?_⟩
  · refine HI.congr ((HI.sum univ fun b _ => ((M.bond ψ α (tip_ne hL b) (M.nb b)).mul (Complex.exp (Complex.I * A b))).add
      ((M.bond ψ α (tip_ne hL b).symm (by rw [← M.nb b]; exact sum_congr rfl fun _ _ => mul_comm _ _)).mul (Complex.exp (-(Complex.I * A b))))).mul (-1)) (fun ξ => ?_) rfl
    rw [H, ev_neg, ev_sum, neg_one_mul]
    congr 1; exact sum_congr rfl fun b _ => by rw [hop, ev_add, ev_smul, ev_smul]
  · have hT : ∀ x y, T true x y + T false x y = 2 * M.o * ev ψ ((S x)ᴴ * S y) + (1 - M.o) ^ 2 * sy ψ x y := fun x y => by
      simp only [T, sy, Bool.not_true, Bool.not_false]; ring
    have e1 : (-1 * ∑ b, (Complex.exp (Complex.I * A b) * T true b.1 (tip b) + Complex.exp (-(Complex.I * A b)) * T true (tip b) b.1))
        + (-1 * ∑ b, (Complex.exp (Complex.I * A b) * T false b.1 (tip b) + Complex.exp (-(Complex.I * A b)) * T false (tip b) b.1))
        = ((2 * M.o : ℝ) : ℂ) * ev ψ (H A) + (((1 - M.o) ^ 2 : ℝ) : ℂ) * ∑ b, -(Complex.exp (Complex.I * A b) * sy ψ b.1 (tip b) + Complex.exp (-(Complex.I * A b)) * sy ψ (tip b) b.1) := by
      rw [H, ev_neg, ev_sum, ← mul_add, ← sum_add_distrib, mul_neg, mul_sum, mul_sum, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun b _ => ?_
      rw [hop, ev_add, ev_smul, ev_smul]
      push_cast
      linear_combination (-Complex.exp (Complex.I * A b)) * hT b.1 (tip b) + (-Complex.exp (-(Complex.I * A b))) * hT (tip b) b.1
    rw [e1, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) _
    rw [Complex.re_sum, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_le_sum fun b _ => ?_
    obtain ⟨p, hp, hp'⟩ := pp_real true ψ b.1 (tip b)
    obtain ⟨q, hq, hq'⟩ := pp_real false ψ b.1 (tip b)
    have hs : sy ψ b.1 (tip b) = ((p + q : ℝ) : ℂ) := by rw [sy, hp, hq]; push_cast; ring
    have hs' : sy ψ (tip b) b.1 = ((p + q : ℝ) : ℂ) := by
      rw [← hs, sy, sy, sp_comm true true (tip_ne hL b).symm, sp_comm false false (tip_ne hL b).symm]
    rw [hs, hs', ← add_mul, ← conj_exp, Complex.add_conj, ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_re]
    have hc : |(Complex.exp (Complex.I * A b)).re| ≤ 1 := by
      refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_); rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have h2 : |p + q| ≤ nrm ψ / 2 := (abs_add_le p q).trans (by linarith)
    have h3 : |(Complex.exp (Complex.I * A b)).re * (p + q)| ≤ 1 * (nrm ψ / 2) := by
      rw [abs_mul]; exact mul_le_mul hc h2 (abs_nonneg _) zero_le_one
    have h4 := (abs_le.1 h3).1
    linarith

/-- `s_j`. -/
noncomputable def ss (m : Modes A J) (j : J) : ℝ := (sa ψ m true j + sa ψ m false j).re

/-- **The master inequality for a correlated measurement.** -/
theorem corr_master (hL : Even L) {E₀ : ℝ} (h₀ : IsLowest (H (d := d) (L := L) 0) E₀) (hψ : nrm ψ = 1) (τ : J → ℝ) :
    E₀ + ∑ j, m.l j * (τ j * (M.o * m.occ ψ j + (1 - M.o) * ss ψ m j) - τ j ^ 2 * ss ψ m j / 2 - τ j ^ 2 * M.nu j)
      ≤ M.o * (ev ψ (H A)).re + (1 - M.o) ^ 2 / 2 * Fintype.card (Bond d L) := by
  obtain ⟨I, hI, hE⟩ := M.energy ψ hL true
  let C : Bool → J → ℂ := fun α j => ∑ x, ∑ y, m.u j x * conj (m.u j y) * (ev ψ (sp α x * sp α y)
      + (if x = y then 0 else M.o * (conj (ph α) * ph (!α) * ev ψ (sp α x * sp (!α) y))))
  have hN : ∀ α, HI (fun ξ => (nrm (Kr α M.B ξ *ᵥ ψ) : ℂ)) (nrm ψ) := fun α => by
    have h := e0 α M.B ψ (hRid α) (fun _ => rfl) fun _ => 1
    simpa only [id, ov_self, Complex.ofReal_one, one_mul, Dg_one, mul_one, ev_one] using h
  have hP : ∀ α, 0 ≤ (I α - E₀ * nrm ψ - ∑ j, (m.l j : ℂ) * (2 * (τ j * C α j) - τ j ^ 2 * (sa ψ m α j + M.nu j * nrm ψ))).re := by
    intro α
    have h := ((hI α).sub ((hN α).mul E₀)).sub (HI.sum univ fun j _ => ((((M.cross ψ α j).mul (τ j)).mul 2).sub ((M.noise_mean ψ α j).mul (τ j ^ 2))).mul (m.l j))
    refine HI.nonneg h fun ξ => ?_
    have h1 := m.gd_modes hL h₀ (Kr α M.B ξ *ᵥ ψ) fun j => (τ j : ℂ) * (ph α * M.est j ξ)
    refine h1.trans (le_of_eq (congrArg Complex.re ?_))
    congr 1; refine sum_congr rfl fun j _ => ?_
    simp only [map_mul, Complex.conj_ofReal]; ring
  have h1 := add_nonneg (hP true) (hP false)
  rw [← Complex.add_re, hψ] at h1
  -- the two components together
  have hC : ∀ j, C true j + C false j = M.o * m.occ ψ j + (1 - M.o) * (sa ψ m true j + sa ψ m false j) := by
    intro j
    rw [m.occ_eq hψ]
    simp only [C, sa, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hxy : x = y
    · subst hxy; simp only [if_true, pp_self, hψ]; push_cast; ring
    · have hS : ev ψ ((S x)ᴴ * S y) = ev ψ (sp true x * sp true y) + ev ψ (sp false x * sp false y)
          + conj (ph true) * ph (!true) * ev ψ (sp true x * sp (!true) y) + conj (ph false) * ph (!false) * ev ψ (sp false x * sp (!false) y) := by
        rw [S_ph true x, S_ph true y, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, sp_H, sp_H, add_mul, mul_add, mul_add, RCLike.star_def,
          smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, ph_unit, ph_unit, one_smul, one_smul]
        simp only [ev_add, ev_smul, Bool.not_true, Bool.not_false]; ring
      simp only [if_neg hxy, hS]; ring
  have e : I true - E₀ * ((1 : ℝ) : ℂ) - ∑ j, (m.l j : ℂ) * (2 * (τ j * C true j) - τ j ^ 2 * (sa ψ m true j + M.nu j * ((1 : ℝ) : ℂ)))
      + (I false - E₀ * ((1 : ℝ) : ℂ) - ∑ j, (m.l j : ℂ) * (2 * (τ j * C false j) - τ j ^ 2 * (sa ψ m false j + M.nu j * ((1 : ℝ) : ℂ))))
      = I true + I false - ((2 * E₀ : ℝ) : ℂ) - ∑ j, (((m.l j * (2 * (τ j * (M.o * m.occ ψ j)) - 2 * τ j ^ 2 * M.nu j) : ℝ) : ℂ)
        + ((m.l j * (2 * (τ j * (1 - M.o)) - τ j ^ 2) : ℝ) : ℂ) * (sa ψ m true j + sa ψ m false j)) := by
    have e1 : ∑ j, (((m.l j * (2 * (τ j * (M.o * m.occ ψ j)) - 2 * τ j ^ 2 * M.nu j) : ℝ) : ℂ)
        + ((m.l j * (2 * (τ j * (1 - M.o)) - τ j ^ 2) : ℝ) : ℂ) * (sa ψ m true j + sa ψ m false j))
        = ∑ j, (m.l j : ℂ) * (2 * (τ j * C true j) - τ j ^ 2 * (sa ψ m true j + M.nu j * ((1 : ℝ) : ℂ)))
          + ∑ j, (m.l j : ℂ) * (2 * (τ j * C false j) - τ j ^ 2 * (sa ψ m false j + M.nu j * ((1 : ℝ) : ℂ))) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_
      push_cast; linear_combination (-(2 * (m.l j : ℂ) * τ j)) * hC j
    rw [e1]; push_cast; ring
  rw [e, Complex.sub_re, Complex.sub_re, Complex.ofReal_re, Complex.re_sum] at h1
  simp only [Complex.add_re (((_ : ℝ) : ℂ)), Complex.ofReal_re, Complex.re_ofReal_mul] at h1
  rw [hψ, mul_one] at hE
  have e2 : ∑ j, (m.l j * (2 * (τ j * (M.o * m.occ ψ j)) - 2 * τ j ^ 2 * M.nu j) + m.l j * (2 * (τ j * (1 - M.o)) - τ j ^ 2) * (sa ψ m true j + sa ψ m false j).re)
      = 2 * ∑ j, m.l j * (τ j * (M.o * m.occ ψ j + (1 - M.o) * ss ψ m j) - τ j ^ 2 * ss ψ m j / 2 - τ j ^ 2 * M.nu j) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by unfold ss; ring
  rw [e2] at h1
  linarith
end Meas
end XYT
