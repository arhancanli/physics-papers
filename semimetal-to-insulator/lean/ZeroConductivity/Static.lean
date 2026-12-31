/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Currents

/-!
# The conservation law on the torus

`mm b b'` is the matrix `M` of the paper: the response of the current of the bond `b` to a constant vector potential on the bond `b'`.
`mm_grad`: a gradient gives no response.  So a constant field can be concentrated on one column of bonds (`Q_chi`), and the static
response is a correlation between two distant columns.
-/

open Matrix Finset MeasureTheory
open scoped Kronecker ComplexOrder

namespace ZeroConductivity

variable {L : ℕ} [NeZero L]

/-- `∫_0^β ⟨j_b(τ) j_b'⟩ dτ`. -/
noncomputable def cc (t U β : ℝ) (b b' : Bd L) : ℂ := ∫ τ in (0 : ℝ)..β, corr (ham L t U) β τ (jb b) (jb b')

/-- `⟨D_b⟩`. -/
noncomputable def Dm (t U β : ℝ) (b : Bd L) : ℂ := mean (ham L t U) β (bondD cE dE (aS b.1) (nb b.1 b.2))

open Classical in
/-- The response matrix `M_{bb'} = δ_{bb'} t ⟨D_b⟩ - t² ∫ ⟨j_b(τ) j_b'⟩`. -/
noncomputable def mm (t U β : ℝ) (b b' : Bd L) : ℂ := (if b = b' then (t : ℂ) * Dm t U β b else 0) - (t : ℂ) ^ 2 * cc t U β b b'

/-- The quadratic form of `M`. -/
noncomputable def Q (t U β : ℝ) (f g : Bd L → ℂ) : ℂ := ∑ b, ∑ b', f b * g b' * mm t U β b b'

theorem cc_symm (t U β : ℝ) (b b' : Bd L) : cc t U β b b' = cc t U β b' b := by
  unfold cc
  have h : ∀ τ, corr (ham L t U) β τ (jb b) (jb b') = (fun s => corr (ham L t U) β s (jb b') (jb b)) (β - τ) := fun τ => corr_cyclic _ _ _ _ _
  simp only [h]
  rw [intervalIntegral.integral_comp_sub_left (fun s => corr (ham L t U) β s (jb b') (jb b)) β]; simp

theorem mm_symm (t U β : ℝ) (b b' : Bd L) : mm t U β b b' = mm t U β b' b := by
  classical
  unfold mm
  rw [cc_symm]
  by_cases h : b = b'
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem Q_symm (t U β : ℝ) (f g : Bd L → ℂ) : Q t U β f g = Q t U β g f := by
  unfold Q
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun b' _ => by rw [mm_symm t U β b' b]; ring

theorem Q_sum_left {ι : Type} [Fintype ι] (t U β : ℝ) (r : ι → ℂ) (f : ι → Bd L → ℂ) (g : Bd L → ℂ) :
    Q t U β (fun b => ∑ i, r i * f i b) g = ∑ i, r i * Q t U β (f i) g := by
  unfold Q
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun b' _ => by ring

/-- `[H, ρ_θ]` on the torus. -/
theorem ham_chg (t U : ℝ) (θ : Site L → ℂ) : ham L t U * chg cE dE θ - chg cE dE θ * ham L t U
    = (-Complex.I * t) • ∑ b : Bd L, (θ (aS b.1) - θ (nb b.1 b.2)) • jb b := by
  rw [ham_eq, HK_chg]
  have e1 : ∑ x : Site L, ∑ y : Site L, ((Kh t x y : ℝ) : ℂ) • (θ x - θ y) • (hop cE dE x y : Op L)
      = (t : ℂ) • (∑ x : Site L, ∑ y : Site L, ((adj x y : ℝ) : ℂ) • (θ x - θ y) • hop cE dE x y + ∑ x : Site L, ∑ y : Site L, ((adj y x : ℝ) : ℂ) • (θ x - θ y) • hop cE dE x y) := by
    rw [← sum_add_distrib, smul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib, smul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← add_smul, smul_smul (t : ℂ), Kh]; push_cast; rfl
  have e2 : ∑ b : Bd L, (θ (aS b.1) - θ (nb b.1 b.2)) • jb b = ∑ p : ZMod L × ZMod L, ∑ k, (θ (aS p) - θ (nb p k)) • jb (p, k) :=
    Fintype.sum_prod_type _
  rw [e1, sum_adj (fun x y : Site L => (θ x - θ y) • (hop cE dE x y : Op L)),
    sum_comm (f := fun x y : Site L => ((adj y x : ℝ) : ℂ) • (θ x - θ y) • (hop cE dE x y : Op L)),
    sum_adj (fun x y : Site L => (θ y - θ x) • (hop cE dE y x : Op L)), ← sum_add_distrib, e2,
    show -Complex.I * (t : ℂ) = t * -Complex.I from mul_comm _ _, ← smul_smul]
  congr 1
  rw [smul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_add_distrib, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [jb, cur, smul_smul, smul_smul, show -Complex.I * (θ (aS p) - θ (nb p k)) * Complex.I = θ (aS p) - θ (nb p k) by
    linear_combination -(θ (aS p) - θ (nb p k)) * Complex.I_mul_I, smul_sub, ← neg_sub (θ (aS p)), neg_smul]
  exact (sub_eq_add_neg _ _).symm

/-- **A gradient gives no response.** -/
theorem mm_grad (t U β : ℝ) (θ : Site L → ℂ) (b0 : Bd L) : ∑ b, (θ (aS b.1) - θ (nb b.1 b.2)) * mm t U β b0 b = 0 := by
  classical
  have h := ward (ham L t U) (jb b0) (chg cE dE θ) β
  have hZ : trace (NormedSpace.exp (β • -ham L t U)) ≠ 0 := fun e => by
    have := part_pos (L := L) t U β; rw [e] at this; exact lt_irrefl _ this
  -- the right side
  have r : jb b0 * chg cE dE θ - chg cE dE θ * jb b0 = (-Complex.I * (θ (aS b0.1) - θ (nb b0.1 b0.2))) • bondD cE dE (aS b0.1) (nb b0.1 b0.2) := by
    rw [← neg_sub, ← cm_apply, jb, cur, map_smul, map_sub, chg_hop car, chg_hop car, bondD, ← neg_sub (θ (aS b0.1)), neg_smul, sub_neg_eq_add,
      ← smul_add, smul_smul, ← neg_smul]
    congr 1; ring
  -- the left side
  have l : ∀ τ, cor (ham L t U) β τ (jb b0) (ham L t U * chg cE dE θ - chg cE dE θ * ham L t U) / trace (NormedSpace.exp (β • -ham L t U))
      = -Complex.I * t * ∑ b : Bd L, (θ (aS b.1) - θ (nb b.1 b.2)) * corr (ham L t U) β τ (jb b0) (jb b) := fun τ => by
    rw [ham_chg]
    unfold corr cor
    rw [mul_smul_comm, trace_smul, smul_eq_mul, mul_div_assoc, mul_sum, trace_sum, sum_div]
    congr 1
    exact sum_congr rfl fun b _ => by rw [mul_smul_comm, trace_smul, smul_eq_mul, mul_div_assoc]
  have h1 := congrArg (· / trace (NormedSpace.exp (β • -ham L t U))) h
  simp only [← intervalIntegral.integral_div, l, r] at h1
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum fun b _ =>
    ((corr_continuous (ham L t U) (jb b0) (jb b) β).const_mul _ |>.intervalIntegrable _ _)] at h1
  simp only [intervalIntegral.integral_const_mul] at h1
  rw [mul_smul_comm, trace_smul, smul_eq_mul, mul_div_assoc] at h1
  change -Complex.I * t * ∑ b : Bd L, (θ (aS b.1) - θ (nb b.1 b.2)) * cc t U β b0 b
    = -Complex.I * (θ (aS b0.1) - θ (nb b0.1 b0.2)) * Dm t U β b0 at h1
  have h2 : (t : ℂ) * ∑ b : Bd L, (θ (aS b.1) - θ (nb b.1 b.2)) * cc t U β b0 b = (θ (aS b0.1) - θ (nb b0.1 b0.2)) * Dm t U β b0 := by
    refine mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) ?_
    linear_combination h1
  have h3 : ∑ b, (θ (aS b.1) - θ (nb b.1 b.2)) * mm t U β b0 b = (θ (aS b0.1) - θ (nb b0.1 b0.2)) * (t * Dm t U β b0)
      - (t : ℂ) ^ 2 * ∑ b : Bd L, (θ (aS b.1) - θ (nb b.1 b.2)) * cc t U β b0 b := by
    simp only [mm, mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    · rw [sum_eq_single b0]
      · rw [if_pos rfl]
      · intro b _ hb; rw [if_neg (Ne.symm hb), mul_zero]
      · simp
    · exact sum_congr rfl fun b _ => by ring
  rw [h3]; linear_combination -(t : ℂ) * h2

theorem Q_grad (t U β : ℝ) (f : Bd L → ℂ) (θ : Site L → ℂ) : Q t U β f (fun b => θ (aS b.1) - θ (nb b.1 b.2)) = 0 := by
  unfold Q
  refine sum_eq_zero fun b _ => ?_
  have h := mm_grad t U β θ b
  calc _ = f b * ∑ b' : Bd L, (θ (aS b'.1) - θ (nb b'.1 b'.2)) * mm t U β b b' := by
        rw [mul_sum]; exact sum_congr rfl fun b' _ => by ring
    _ = 0 := by rw [h, mul_zero]

/-! ### Columns -/

/-- The three directions in which the torus is cut into columns: only the bonds of type `k` change the column `col k`. -/
def col (k : Fin 3) (z : Site L) : ZMod L :=
  match k with
  | 0 => if z.sub then -(z.i + z.j) else -(z.i + z.j + 1)
  | 1 => z.j
  | 2 => z.i

theorem col_nb (k k' : Fin 3) (p : ZMod L × ZMod L) : col k (nb p k') = if k' = k then col k (aS p) - 1 else col k (aS p) := by
  fin_cases k <;> fin_cases k' <;> simp [col, nb, aS] <;> ring

/-- All bonds of type `k`. -/
def chi (k : Fin 3) (b : Bd L) : ℂ := if b.2 = k then 1 else 0

/-- The bonds of type `k` with the A-site in the column `c`. -/
def cutf (k : Fin 3) (c : ZMod L) (b : Bd L) : ℂ := if b.2 = k ∧ col k (aS b.1) = c then 1 else 0

/-- A constant field on the bonds of type `k` is a gradient and `L` times the field on one column. -/
theorem grad_col (k : Fin 3) (c : ZMod L) (b : Bd L) :
    (((col k (aS b.1) - c).val : ℂ)) - ((col k (nb b.1 b.2) - c).val : ℂ) = chi k b - L * cutf k c b := by
  obtain ⟨p, k'⟩ := b
  rw [col_nb]
  unfold chi cutf
  dsimp only
  by_cases h : k' = k
  · have e3 : (if k' = k ∧ col k (aS p) = c then (1 : ℂ) else 0) = if col k (aS p) = c then 1 else 0 := by simp [h]
    rw [if_pos h, if_pos h, e3]
    by_cases hc : col k (aS p) = c
    · have h1 := val_neg_one (N := L)
      rw [if_pos hc, hc, sub_self, ZMod.val_zero, show c - 1 - c = -1 by ring]
      have h2 : ((-1 : ZMod L).val : ℂ) + 1 = L := by exact_mod_cast h1
      push_cast; linear_combination -h2
    · rw [if_neg hc]
      have h1 := val_pred (col k (aS p) - c) (sub_ne_zero.2 hc)
      rw [show col k (aS p) - 1 - c = col k (aS p) - c - 1 by ring]
      have h2 : ((col k (aS p) - c - 1).val : ℂ) + 1 = ((col k (aS p) - c).val : ℂ) := by exact_mod_cast h1
      linear_combination -h2
  · simp [h]

theorem Q_chi_right (t U β : ℝ) (f : Bd L → ℂ) (k : Fin 3) (c : ZMod L) : Q t U β f (chi k) = L * Q t U β f (cutf k c) := by
  have h := Q_grad t U β f fun z => ((col k z - c).val : ℂ)
  simp only [grad_col] at h
  have e : Q t U β f (fun b => chi k b - L * cutf k c b) = Q t U β f (chi k) - L * Q t U β f (cutf k c) := by
    unfold Q
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun b _ => sum_congr rfl fun b' _ => by ring
  rw [e] at h
  exact sub_eq_zero.1 h

/-- **The response to a constant field is the response between two columns.** -/
theorem Q_chi (t U β : ℝ) (k : Fin 3) (c : ZMod L) : Q (L := L) t U β (chi k) (chi k) = (L : ℂ) ^ 2 * Q t U β (cutf k 0) (cutf k c) := by
  rw [Q_chi_right t U β (chi k) k c, Q_symm, Q_chi_right t U β _ k 0, Q_symm]; ring

/-- The sum of the three constant fields is the gradient of the sublattice. -/
theorem Q_row (t U β : ℝ) (f : Bd L → ℂ) : Q t U β f (chi 0) + Q t U β f (chi 1) + Q t U β f (chi 2) = 0 := by
  have h := Q_grad t U β f fun z => if z.sub then 1 else 0
  rw [← h]
  unfold Q
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun b' _ => ?_
  obtain ⟨p, k⟩ := b'
  simp only [chi, aS, nb_sub, if_true, Bool.false_eq_true, if_false, sub_zero, mul_one]
  fin_cases k <;> simp

/-- **The static response in all directions** in terms of the three numbers `Q (χ_k, χ_k)`. -/
theorem Q_del {t U β s : ℝ} (hs : ∀ k : Fin 3, ‖Q (L := L) t U β (chi k) (chi k)‖ ≤ s) (l m : Fin 2) :
    ‖Q (L := L) t U β (fun b => ((del b.2 l : ℝ) : ℂ)) (fun b => ((del b.2 m : ℝ) : ℂ))‖ ≤ 15 / 4 * s := by
  set M : Fin 3 → Fin 3 → ℂ := fun k k' => Q (L := L) t U β (chi k) (chi k') with hM
  have e0 : ∀ l : Fin 2, (fun b : Bd L => ((del b.2 l : ℝ) : ℂ)) = fun b => ∑ k, ((del k l : ℝ) : ℂ) * chi k b := fun l => by
    funext b; simp [chi]
  have e1 : Q (L := L) t U β (fun b => ((del b.2 l : ℝ) : ℂ)) (fun b => ((del b.2 m : ℝ) : ℂ))
      = ∑ k, ∑ k', ((del k l : ℝ) : ℂ) * ((del k' m : ℝ) : ℂ) * M k k' := by
    rw [e0 l, e0 m, Q_sum_left]
    refine sum_congr rfl fun k _ => ?_
    rw [Q_symm, Q_sum_left, mul_sum]
    refine sum_congr rfl fun k' _ => ?_
    rw [Q_symm]; ring
  have sy : ∀ k k', M k k' = M k' k := fun k k' => Q_symm _ _ _ _ _
  have r0 := Q_row (L := L) t U β (chi 0)
  have r1 := Q_row (L := L) t U β (chi 1)
  have r2 := Q_row (L := L) t U β (chi 2)
  change M 0 0 + M 0 1 + M 0 2 = 0 at r0
  change M 1 0 + M 1 1 + M 1 2 = 0 at r1
  change M 2 0 + M 2 1 + M 2 2 = 0 at r2
  rw [sy 1 0] at r1
  rw [sy 2 0, sy 2 1] at r2
  have h0 : ‖M 0 0‖ ≤ s := hs 0
  have h1 : ‖M 1 1‖ ≤ s := hs 1
  have h2 : ‖M 2 2‖ ≤ s := hs 2
  have hs0 : 0 ≤ s := (norm_nonneg _).trans h0
  have s3 : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have s3' : √3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have q0 := Real.sqrt_nonneg 3
  have tri : ∀ x y : ℂ, ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le
  rw [e1]
  simp only [Fin.sum_univ_three, sy 1 0, sy 2 0, sy 2 1]
  have off : ‖((3 * √3 / 4 : ℝ) : ℂ) * (M 2 2 - M 1 1)‖ ≤ 15 / 4 * s := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have := (tri (M 2 2) (M 1 1)).trans (add_le_add h2 h1)
    calc _ ≤ 3 * √3 / 4 * (s + s) := mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ _ := by nlinarith
  fin_cases l <;> fin_cases m
  · simp only [del, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    push_cast
    have e : (1 : ℂ) * 1 * M 0 0 + 1 * (-1 / 2) * M 0 1 + 1 * (-1 / 2) * M 0 2 + (-1 / 2 * 1 * M 0 1 + -1 / 2 * (-1 / 2) * M 1 1
        + -1 / 2 * (-1 / 2) * M 1 2) + (-1 / 2 * 1 * M 0 2 + -1 / 2 * (-1 / 2) * M 1 2 + -1 / 2 * (-1 / 2) * M 2 2) = 9 / 4 * M 0 0 := by
      linear_combination (-5 / 4 : ℂ) * r0 + (1 / 4 : ℂ) * r1 + (1 / 4 : ℂ) * r2
    rw [e, norm_mul]
    have : ‖(9 / 4 : ℂ)‖ = 9 / 4 := by simp
    rw [this]; linarith
  · refine le_trans (le_of_eq (congrArg _ ?_)) off
    simp only [del, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    linear_combination ((√3 : ℂ) / 2) * r1 - ((√3 : ℂ) / 2) * r2
  · refine le_trans (le_of_eq (congrArg _ ?_)) off
    simp only [del, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    linear_combination ((√3 : ℂ) / 2) * r1 - ((√3 : ℂ) / 2) * r2
  · simp only [del, Fin.mk_one, Fin.isValue, Matrix.cons_val_one]
    push_cast
    have e : (0 : ℂ) * 0 * M 0 0 + 0 * (√3 / 2) * M 0 1 + 0 * (-√3 / 2) * M 0 2 + (√3 / 2 * 0 * M 0 1 + √3 / 2 * (√3 / 2) * M 1 1
        + √3 / 2 * (-√3 / 2) * M 1 2) + (-√3 / 2 * 0 * M 0 2 + -√3 / 2 * (√3 / 2) * M 1 2 + -√3 / 2 * (-√3 / 2) * M 2 2)
        = 3 / 4 * (2 * M 1 1 + 2 * M 2 2 - M 0 0) := by
      linear_combination ((M 1 1 + M 2 2 - 2 * M 1 2) / 4) * s3 + (3 / 4 : ℂ) * r0 - (3 / 4 : ℂ) * r1 - (3 / 4 : ℂ) * r2
    rw [e, norm_mul]
    have h3 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by simp
    have h4 : ‖2 * M 1 1 + 2 * M 2 2 - M 0 0‖ ≤ 5 * s := by
      refine (tri _ _).trans ?_
      have a := norm_add_le (2 * M 1 1) (2 * M 2 2)
      rw [norm_mul, norm_mul, Complex.norm_ofNat] at a
      linarith
    rw [h3]; linarith

end ZeroConductivity
