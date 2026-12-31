/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Reflect

/-! # The second bound of (3.5) for coinciding points: `<p_x² (p*_v)²> ≤ G(x,v)²` -/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical Nat

namespace RotatorCurrents

variable {V E₀ : Type*} [Fintype V] [Fintype E₀] {src tgt : E₀ → V} {b : E₀ → ℝ}

/-- `V(x,x;v) ≤ G(x,v) G(v,x)`. -/
theorem V_le_same (hb : ∀ e, 0 ≤ b e) {x v : V} (hxv : x ≠ v) :
    corr src tgt b ((2 : ℤ) • pt x - (2 : ℤ) • pt v) ≤ corr src tgt b (pt x - pt v) * corr src tgt b (pt v - pt x) := by
  have := sum_oo_nonneg (src := src) (tgt := tgt) hb (univ : Finset (Fin 2)) ![1, -1] ![0, (2 : ℤ) • pt x - (2 : ℤ) • pt v]
    ![(2 : ℤ) • pt x - (2 : ℤ) • pt v, (2 : ℤ) • pt x - (2 : ℤ) • pt v] ![pt x - pt v, (2 : ℤ) • pt x - (2 : ℤ) • pt v] ![pt v - pt x, 0]
    (by simp only [mem_univ, forall_true_left, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, two_smul]; constructor <;> abel)
    (by simp only [mem_univ, forall_true_left, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, two_smul]; constructor <;> abel)
    fun n f => by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h : ((orient (posOf src tgt f) ((2 : ℤ) • pt x - (2 : ℤ) • pt v)).card : ℝ) ≤ ((orient (posOf src tgt f) (0 : V → ℤ)).card : ℝ) :=
        Nat.cast_le.2 (orient_double_le hxv)
      have h0 : (0 : ℝ) ≤ ((orient (posOf src tgt f) ((2 : ℤ) • pt x - (2 : ℤ) • pt v)).card : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg (sub_nonneg.2 h) h0]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, corr_zero hb] at this
  linarith

end RotatorCurrents
