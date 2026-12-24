/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYTwist.Final

/-!
# Plane waves: the modes of a constant gauge field

`plane a`: for `A (x, μ) = a μ` the plane waves are a complete set of modes, `l q = ∑_μ (2 - 2 cos (a μ + 2 π q_μ / L))`.
-/

open Matrix Finset
open scoped ComplexConjugate

namespace XYT
variable {d L : ℕ} [NeZero L]

/-- `e^{2πi q·x/L}`. -/
noncomputable def wv (q x : Site d L) : ℂ := ZMod.stdAddChar (∑ μ, q μ * x μ)

theorem wv_symm (q x : Site d L) : wv q x = wv x q := by unfold wv; congr 1; exact sum_congr rfl fun μ _ => mul_comm _ _
theorem wv_zero (q : Site d L) : wv q 0 = 1 := by simp [wv]
theorem wv_add (q x y : Site d L) : wv q (x + y) = wv q x * wv q y := by
  unfold wv; rw [← AddChar.map_add_eq_mul, ← sum_add_distrib]
  congr 1; exact sum_congr rfl fun μ _ => by rw [Pi.add_apply, mul_add]
theorem wv_neg (q x : Site d L) : wv q (-x) = conj (wv q x) := by
  unfold wv; rw [← AddChar.map_neg_eq_conj, ← sum_neg_distrib]
  congr 1; exact sum_congr rfl fun μ _ => by rw [Pi.neg_apply, mul_neg]
theorem wv_single (q : Site d L) (μ : Fin d) : wv q (Pi.single μ 1) = ZMod.stdAddChar (q μ) := by
  unfold wv; congr 1
  rw [sum_eq_single μ (fun ν _ h => by rw [Pi.single_eq_of_ne h, mul_zero]) (by simp), Pi.single_eq_same, mul_one]
theorem wv_unit (q x : Site d L) : conj (wv q x) * wv q x = 1 := by
  rw [← wv_neg, ← wv_add, neg_add_cancel, wv_zero]

theorem wv_sum (q : Site d L) : ∑ x, wv q x = if q = 0 then (Fintype.card (Site d L) : ℂ) else 0 := by
  classical
  by_cases h : q = 0
  · subst h; rw [if_pos rfl]
    calc _ = ∑ x : Site d L, (1 : ℂ) := sum_congr rfl fun x _ => by rw [wv_symm, wv_zero]
      _ = _ := by simp
  · rw [if_neg h]
    obtain ⟨μ, hμ⟩ := Function.ne_iff.1 h
    have h1 : ZMod.stdAddChar (q μ) ≠ 1 := fun e => hμ (ZMod.injective_stdAddChar (e.trans (AddChar.map_zero_eq_one _).symm))
    have h2 : ∑ x, wv q x = (∑ x, wv q x) * ZMod.stdAddChar (q μ) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (Pi.single μ (1 : ZMod L) : Site d L))]
      rw [sum_mul]
      exact sum_congr rfl fun x _ => by rw [Equiv.coe_addRight, wv_add, wv_single]
    have h3 : (∑ x, wv q x) * (ZMod.stdAddChar (q μ) - 1) = 0 := by linear_combination -h2
    exact (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 h1)

/-- `1/√V`. -/
noncomputable def nv (d L : ℕ) [NeZero L] : ℂ := (((Real.sqrt (Fintype.card (Site d L)))⁻¹ : ℝ) : ℂ)
theorem nv_sq : conj (nv d L) * nv d L * (Fintype.card (Site d L) : ℂ) = 1 := by
  have h : (0 : ℝ) < Fintype.card (Site d L) := by exact_mod_cast Fintype.card_pos
  have : (Real.sqrt (Fintype.card (Site d L)))⁻¹ * (Real.sqrt (Fintype.card (Site d L)))⁻¹ * (Fintype.card (Site d L) : ℝ) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt h.le]; exact inv_mul_cancel₀ h.ne'
  unfold nv; rw [Complex.conj_ofReal]; exact_mod_cast this

theorem pw_orth (p q : Site d L) : ∑ x, conj (nv d L * wv p x) * (nv d L * wv q x) = if p = q then 1 else 0 := by
  have h : ∀ x, conj (nv d L * wv p x) * (nv d L * wv q x) = conj (nv d L) * nv d L * wv (q - p) x := fun x => by
    have h0 : wv (q - p) x = wv q x * conj (wv p x) := by
      rw [wv_symm (q - p), sub_eq_add_neg, wv_add, wv_neg, wv_symm x q, wv_symm x p]
    rw [h0, map_mul]; ring
  simp only [h]
  rw [← mul_sum, wv_sum]
  by_cases e : p = q
  · subst e; rw [if_pos (sub_self _), if_pos rfl, nv_sq]
  · rw [if_neg (sub_ne_zero.2 (Ne.symm e)), if_neg e, mul_zero]

theorem pw_comp (x y : Site d L) : ∑ q, nv d L * wv q x * conj (nv d L * wv q y) = if x = y then 1 else 0 := by
  have h := pw_orth y x
  rw [show (if x = y then (1 : ℂ) else 0) = if y = x then 1 else 0 by simp only [eq_comm], ← h]
  exact sum_congr rfl fun q _ => by rw [wv_symm q x, wv_symm q y]; ring

/-- The Fourier coefficient. -/
noncomputable def ft (v : Site d L → ℂ) (q : Site d L) : ℂ := ∑ x, conj (nv d L * wv q x) * v x

theorem parseval (f g : Site d L → ℂ) : ∑ x, conj (f x) * g x = ∑ q, conj (ft f q) * ft g q := by
  unfold ft
  simp only [map_sum, map_mul, Complex.conj_conj, sum_mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  have h : ∀ y, ∑ q, nv d L * wv q x * conj (f x) * (conj (nv d L) * conj (wv q y) * g y) = (if x = y then 1 else 0) * (conj (f x) * g y) := fun y => by
    rw [← pw_comp x y, sum_mul]; exact sum_congr rfl fun q _ => by rw [map_mul]; ring
  simp only [h]; simp

theorem ft_shift (v : Site d L → ℂ) (q : Site d L) (μ : Fin d) :
    ft (fun x => v (x + Pi.single μ 1)) q = ZMod.stdAddChar (q μ) * ft v q := by
  unfold ft
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (Pi.single μ (1 : ZMod L) : Site d L)), mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Equiv.coe_addRight, wv_add, wv_single]
  have h := wv_unit q (Pi.single μ 1)
  rw [wv_single] at h
  simp only [map_mul]
  linear_combination (-(conj (nv d L) * conj (wv q x) * v (x + Pi.single μ 1))) * h

theorem normSq_phase (a : ℝ) (k : ZMod L) :
    Complex.normSq (1 - Complex.exp (Complex.I * a) * ZMod.stdAddChar k) = 2 - 2 * Real.cos (a + 2 * Real.pi * k.val / L) := by
  have h : Complex.exp (Complex.I * a) * ZMod.stdAddChar k = Complex.exp (((a + 2 * Real.pi * k.val / L : ℝ) : ℂ) * Complex.I) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [h, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
  have := Real.sin_sq_add_cos_sq (a + 2 * Real.pi * k.val / L)
  nlinarith

/-- The plane waves. -/
noncomputable def plane (a : Fin d → ℝ) : FullModes (d := d) (L := L) (fun b => a b.2) (Site d L) where
  u q x := nv d L * wv q x
  l q := ∑ μ, (2 - 2 * Real.cos (a μ + 2 * Real.pi * (q μ).val / L))
  orth := pw_orth
  comp := pw_comp
  diag v w := by
    show _ = ∑ q, _ * (conj (ft v q) * ft w q)
    have h1 : ∀ (g : Site d L → ℂ) (μ : Fin d) (q : Site d L),
        ft (fun x => g x - Complex.exp (Complex.I * a μ) * g (x + Pi.single μ 1)) q = (1 - Complex.exp (Complex.I * a μ) * ZMod.stdAddChar (q μ)) * ft g q := by
      intro g μ q
      rw [sub_mul, one_mul, mul_assoc, ← ft_shift]
      unfold ft
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
    rw [Fintype.sum_prod_type, sum_comm]
    calc _ = ∑ μ, ∑ q, ((Complex.normSq (1 - Complex.exp (Complex.I * a μ) * ZMod.stdAddChar (q μ)) : ℝ) : ℂ) * (conj (ft v q) * ft w q) :=
          sum_congr rfl fun μ _ => by
            refine (parseval (fun x => v x - Complex.exp (Complex.I * a μ) * v (x + Pi.single μ 1))
              (fun x => w x - Complex.exp (Complex.I * a μ) * w (x + Pi.single μ 1))).trans ?_
            refine sum_congr rfl fun q _ => ?_
            rw [h1, h1, Complex.normSq_eq_conj_mul_self, map_mul]; ring
      _ = _ := by
            rw [sum_comm]
            refine sum_congr rfl fun q _ => ?_
            rw [← sum_mul, Complex.ofReal_sum]
            congr 1; exact sum_congr rfl fun μ _ => by rw [normSq_phase]
end XYT
