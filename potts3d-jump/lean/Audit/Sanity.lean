/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PTPressure
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Known cases of the definitions of `PTStatement`
one colour, `β = 0`, one site; the statement `WeakJumpStatement` is FALSE for `q = 1`, for `q = 2` (Ising: no jump) and for `δ > 1/2 - 1/q`.
-/

open Finset Filter Topology

namespace Audit
open Potts

/-- One colour: `p = 3 β + ζ`. -/
theorem press_one (L : ℕ) [NeZero L] (β ζ : ℝ) : press 1 L β ζ = 3 * β + ζ := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have h1 : ∀ s : Site L → Fin 1, equalBonds s = 3 * L ^ 3 := fun s => by
    simp [equalBonds, Subsingleton.elim (s _) 0, ZMod.card, mul_comm]
  have h2 : ∀ s : Site L → Fin 1, favoured s = L ^ 3 := fun s => by simp [favoured, ZMod.card]
  simp only [press, Z, h1, h2, sum_const, card_univ, Fintype.card_unique, one_smul, Real.log_exp]
  push_cast; field_simp

theorem density_one {p : ℝ → ℝ → ℝ} {θ : ℝ → ℝ} (hp : IsPressure 1 p) (hθ : IsDensity p θ) {β : ℝ} (hβ : 0 < β) : θ β = 1 := by
  have h : ∀ β ζ, p β ζ = 3 * β + ζ := fun β ζ => tendsto_nhds_unique (hp β ζ) (by simp only [press_one]; exact tendsto_const_nhds)
  refine tendsto_nhds_unique (hθ β hβ) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  have : ζ ≠ 0 := ne_of_gt hζ
  rw [h, h]; field_simp; ring

/-- `β = 0`: independent sites. -/
theorem Z_zero (m L : ℕ) [NeZero L] (ζ : ℝ) : Z (m + 1) L 0 ζ = (m + Real.exp ζ) ^ (L ^ 3) := by
  have h1 : ∑ a : Fin (m + 1), Real.exp (ζ * if (a : ℕ) = 0 then 1 else 0) = m + Real.exp ζ := by
    rw [Fin.sum_univ_succ]; simp [add_comm]
  have h2 : Fintype.card (Site L) = L ^ 3 := by simp [ZMod.card]
  rw [← h1, ← h2, ← card_univ, ← prod_const]
  refine Eq.trans ?_ (Fintype.prod_sum fun (_ : Site L) (a : Fin (m + 1)) => Real.exp (ζ * if (a : ℕ) = 0 then 1 else 0)).symm
  refine sum_congr rfl fun s _ => ?_
  rw [← Real.exp_sum, ← mul_sum, favoured]; push_cast; rw [zero_mul, zero_add]

theorem press_zero (m L : ℕ) [NeZero L] (ζ : ℝ) : press (m + 1) L 0 ζ = Real.log (m + Real.exp ζ) := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  rw [press, Z_zero, Real.log_pow]; push_cast; field_simp

/-- At `β = 0` the density is `1/q`. -/
theorem density_zero {m : ℕ} {p : ℝ → ℝ → ℝ} (hp : IsPressure (m + 1) p) :
    Tendsto (fun ζ => (p 0 ζ - p 0 0) / ζ) (𝓝[>] 0) (𝓝 (1 / ((m + 1 : ℕ) : ℝ))) := by
  have h : ∀ ζ, p 0 ζ = Real.log (m + Real.exp ζ) := fun ζ => tendsto_nhds_unique (hp 0 ζ) (by simp only [press_zero]; exact tendsto_const_nhds)
  have hpos : (m : ℝ) + Real.exp 0 ≠ 0 := by positivity
  have hd : HasDerivAt (fun ζ : ℝ => Real.log (m + Real.exp ζ)) (Real.exp 0 / (m + Real.exp 0)) 0 := ((Real.hasDerivAt_exp 0).const_add (m : ℝ)).log hpos
  have h2 := (hasDerivAt_iff_tendsto_slope_zero.1 hd).mono_left (nhdsWithin_mono 0 (fun x (hx : 0 < x) => ne_of_gt hx))
  simp only [zero_add, smul_eq_mul] at h2
  rw [show (1 : ℝ) / ((m + 1 : ℕ) : ℝ) = Real.exp 0 / (m + Real.exp 0) by rw [Real.exp_zero]; push_cast; rfl]
  refine h2.congr fun ζ => ?_
  rw [h, h, div_eq_inv_mul]

/-- One site (side 1, three loops): `p = 3 β + log (q - 1 + e^ζ)`. -/
theorem press_site (m : ℕ) (β ζ : ℝ) : press (m + 1) 1 β ζ = 3 * β + Real.log (m + Real.exp ζ) := by
  have h1 : ∀ s : Site 1 → Fin (m + 1), equalBonds s = 3 := fun s => by
    have : ∀ x y : Site 1, x = y := fun x y => Subsingleton.elim x y
    simp only [equalBonds, fun x (i : Fin 3) => congrArg s (this (x + Pi.single i 1) x), ite_true]; simp
  have h2 : Z (m + 1) 1 β ζ = Real.exp (3 * β) * Z (m + 1) 1 0 ζ := by
    simp only [Z, h1, mul_sum, ← Real.exp_add]
    exact sum_congr rfl fun s _ => by congr 1; push_cast; ring
  have h3 : (0 : ℝ) < m + Real.exp ζ := by positivity
  rw [press, h2, Z_zero, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]; simp

/-- The statement bounds `δ`: a jump over a forbidden interval larger than allowed by `θ ≥ 1/q` is refuted. -/
theorem delta_le {m : ℕ} {δ : ℝ} (h : WeakJumpStatement (m + 1) δ) : δ ≤ 1 / 2 - 1 / ((m + 1 : ℕ) : ℝ) := by
  obtain ⟨p, θ, hp, hθ, β₀, β₁, h0, _, ha, _, _⟩ := h
  obtain ⟨θ', hθ', hlow⟩ := exists_density hp
  have h1 := hlow β₀ h0
  rw [← hθ.unique hθ' h0] at h1
  linarith

/-- No jump for one colour. -/
theorem not_one {δ : ℝ} (hδ : 0 < δ) : ¬ WeakJumpStatement 1 δ := fun h => by
  have := delta_le (m := 0) h; norm_num at this; linarith

/-- **No jump over 1/2 for two colours (Ising)**: the statement is false for `q = 2` and every `δ > 0`. -/
theorem not_two {δ : ℝ} (hδ : 0 < δ) : ¬ WeakJumpStatement 2 δ := fun h => by
  have := delta_le (m := 1) h; norm_num at this; linarith

/-- The stronger interval `(0.1, 0.9)` is refuted for `q ≤ 9`. -/
theorem not_wide {m : ℕ} (hm : m + 1 ≤ 9) : ¬ WeakJumpStatement (m + 1) (4 / 10) := fun h => by
  have h1 := delta_le h
  have h2 : (1 : ℝ) / 9 ≤ 1 / ((m + 1 : ℕ) : ℝ) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm)
  linarith

end Audit

#print axioms Audit.density_one
#print axioms Audit.density_zero
#print axioms Audit.press_site
#print axioms Audit.not_two
#print axioms Audit.not_wide
