/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoChargedOrder.Flow
import NoChargedOrder.Stable

/-!
# Gates

`ZF T`: the trace of `L T` is not zero for every strict `L`.  This property is kept if `T` is multiplied from the left by a good operator
or by a gate `exp (∑ h'_u b*_u) (1 + κ b*_x b_y) exp (∑ h_u b_u)`, `κ ≥ 0`, `Re h, Re h' > 0`: the trace is affine in `h'_x` and `h_y`,
and the factor in the middle is the operation of `lieb_sokal`.
-/

open Matrix Finset NormedSpace
open scoped ComplexConjugate Matrix.Norms.Operator

namespace NoChargedOrder

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {n : Type} [Fintype n] [DecidableEq n] {c d : Λ → Spin → Matrix n n ℂ}

theorem lin_comm_self (a : Λ → Matrix n n ℂ) (h : ∀ x y, a x * a y = a y * a x) (f g : Λ → ℂ) : Commute (lin a f) (lin a g) :=
  lin_commute a a h f g

theorem lin_update (a : Λ → Matrix n n ℂ) (f : Λ → ℂ) (x : Λ) (s : ℂ) :
    lin a (Function.update f x s) = lin a (Function.update f x 0) + s • a x := by
  have : Function.update f x s = Function.update f x 0 + Pi.single x s := by
    ext y; by_cases h : y = x
    · subst h; simp
    · simp [h]
  rw [this, map_add]
  congr 1
  simp [lin_apply, Pi.single_apply]

theorem exp_update (a : Λ → Matrix n n ℂ) (h : ∀ x y, a x * a y = a y * a x) (h2 : ∀ x, a x * a x = 0) (f : Λ → ℂ) (x : Λ) (s : ℂ) :
    exp (lin a (Function.update f x s)) = exp (lin a (Function.update f x 0)) * (1 + s • a x) := by
  have hc : Commute (lin a (Function.update f x 0)) (s • a x) := by
    refine Commute.smul_right ?_ s
    have := lin_comm_self a h (Function.update f x 0) (Pi.single x 1)
    simpa [lin_apply, Pi.single_apply] using this
  rw [lin_update, Matrix.exp_add_of_commute _ _ hc, exp_sq_zero (s • a x) (by rw [smul_mul_smul_comm, h2, smul_zero])]

theorem exp_update' (a : Λ → Matrix n n ℂ) (h : ∀ x y, a x * a y = a y * a x) (h2 : ∀ x, a x * a x = 0) (f : Λ → ℂ) (x : Λ) (s : ℂ) :
    exp (lin a (Function.update f x s)) = (1 + s • a x) * exp (lin a (Function.update f x 0)) := by
  have hc : Commute (lin a (Function.update f x 0)) (s • a x) := by
    refine Commute.smul_right ?_ s
    have := lin_comm_self a h (Function.update f x 0) (Pi.single x 1)
    simpa [lin_apply, Pi.single_apply] using this
  rw [lin_update, add_comm, Matrix.exp_add_of_commute _ _ hc.symm, exp_sq_zero (s • a x) (by rw [smul_mul_smul_comm, h2, smul_zero])]

/-- `exp (∑ h'_u b*_u) (1 + κ b*_x b_y) exp (∑ h_u b_u)`. -/
noncomputable def gate (c d : Λ → Spin → Matrix n n ℂ) (h' h : Λ → ℂ) (κ : ℝ) (x y : Λ) : Matrix n n ℂ :=
  exp (cre d h') * (1 + (κ : ℂ) • (pc d x * pa c y)) * exp (ann c h)

/-- No strict operator on the left makes the trace zero. -/
def ZF (c d : Λ → Spin → Matrix n n ℂ) (T : Matrix n n ℂ) : Prop := ∀ L, Strict c d L → trace (L * T) ≠ 0

section
variable [Nonempty n] (hC : CAR c d)
include hC

theorem ZF.one : ZF c d (1 : Matrix n n ℂ) := fun L hL => by rw [mul_one]; exact strict_trace hC hL

theorem ZF.good {T W : Matrix n n ℂ} (hT : ZF c d T) (hW : Good c d W) : ZF c d (W * T) := fun L hL => by
  rw [← mul_assoc]; exact hT _ (hL.mul_good hC hW)

theorem ZF.gate {T : Matrix n n ℂ} (hT : ZF c d T) (h' h : Λ → ℂ) (hh' : ∀ x, 0 < (h' x).re) (hh : ∀ x, 0 < (h x).re) (κ : ℝ)
    (hκ : 0 ≤ κ) (x y : Λ) : ZF c d (gate c d h' h κ x y * T) := by
  intro L hL
  set E := exp (cre d (Function.update h' x 0)) with hE
  set F := exp (ann c (Function.update h y 0)) with hF
  have e1 : ∀ s, exp (cre d (Function.update h' x s)) = E * (1 + s • pc d x) := fun s => exp_update (pc d) (pc_comm hC) (pc_sq hC) h' x s
  have e2 : ∀ s, exp (ann c (Function.update h y s)) = (1 + s • pa c y) * F := fun s => exp_update' (pa c) (pa_comm hC) (pa_sq hC) h y s
  have key : ∀ s s' : ℂ, 0 < s.re → 0 < s'.re →
      trace (L * (E * F) * T) + trace (L * (E * pa c y * F) * T) * s + trace (L * (E * pc d x * F) * T) * s'
        + trace (L * (E * (pc d x * pa c y) * F) * T) * (s * s') ≠ 0 := by
    intro s s' hs hs'
    have pos : ∀ (g : Λ → ℂ) (z : Λ) (r : ℂ), (∀ u, 0 < (g u).re) → 0 < r.re → ∀ u, 0 < (Function.update g z r u).re := by
      intro g z r hg hr u
      by_cases hu : u = z
      · subst hu; simpa using hr
      · simpa [hu] using hg u
    have h1 := hT _ (hL.mul_good hC (by
      obtain ⟨M, a, b⟩ := strict_src hC (Function.update h' x s') (Function.update h y s) (pos h' x s' hh' hs') (pos h y s hh hs)
      refine ⟨M, a, fun v => ?_⟩
      by_cases hv : v = 0
      · subst hv; simp
      · exact (b v hv).le))
    rw [e1, e2] at h1
    convert h1 using 1
    simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, trace_add, trace_smul, smul_add, smul_smul, smul_eq_mul,
      mul_assoc]
    ring
  have := lieb_sokal _ _ _ _ κ hκ key (h y) (h' x) (hh y) (hh' x)
  convert this using 1
  have u1 : cre d h' = cre d (Function.update h' x (h' x)) := by rw [Function.update_eq_self]
  have u2 : ann c h = ann c (Function.update h y (h y)) := by rw [Function.update_eq_self]
  have b1 : pc d x * (pc d x * pa c y) = 0 := by rw [← mul_assoc, pc_sq hC, zero_mul]
  have b2 : pc d x * pa c y * pa c y = 0 := by rw [mul_assoc, pa_sq hC, mul_zero]
  have mid : (1 + h' x • pc d x) * (1 + (κ : ℂ) • (pc d x * pa c y)) * (1 + h y • pa c y)
      = 1 + h y • pa c y + h' x • pc d x + (h y * h' x + κ) • (pc d x * pa c y) := by
    have : (1 + h' x • pc d x) * (1 + (κ : ℂ) • (pc d x * pa c y)) = 1 + h' x • pc d x + (κ : ℂ) • (pc d x * pa c y) := by
      rw [add_mul, one_mul, smul_mul_assoc, mul_add, mul_one, mul_smul_comm, b1, smul_zero, add_zero]; abel
    rw [this, mul_add, mul_one, add_mul, add_mul, one_mul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, b2, smul_zero,
      smul_zero, add_zero, smul_smul, add_smul]
    abel
  rw [NoChargedOrder.gate, u1, u2, e1, e2]
  have : E * (1 + h' x • pc d x) * (1 + (κ : ℂ) • (pc d x * pa c y)) * ((1 + h y • pa c y) * F)
      = E * ((1 + h' x • pc d x) * (1 + (κ : ℂ) • (pc d x * pa c y)) * (1 + h y • pa c y)) * F := by simp only [mul_assoc]
  rw [this, mid]
  simp only [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc, trace_add, trace_smul, smul_eq_mul, mul_assoc]
  ring

end

end NoChargedOrder
