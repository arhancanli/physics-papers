import Mathlib
import BoseConvex.Heat
import BoseConvex.Sanity

/-!
# Test of the definition of `heat`

On one site `d_N(b) = exp (-b (μ N + U N (N - 1) / 2)) / N!`. For `U = 0` this gives equality in `finite_time`, so the constant `(N + 1) / N` cannot
be improved.
-/

open BoseConvex

namespace BoseHubbard

theorem one_site_heat (t : Unit → Unit → ℝ) (μ U : Unit → ℝ) (N : ℕ) (b : ℝ) :
    heat t μ U N b = Real.exp (-b * (μ () * N + U () * N * (N - 1) / 2)) / (N.factorial : ℝ) := by
  have hv : ∀ n : Conf Unit N, n.1 () = N := fun n => by simpa using n.2
  have hsub : Subsingleton (Conf Unit N) :=
    ⟨fun a b => Subtype.ext (funext fun x => by cases x; rw [hv a, hv b])⟩
  set c := μ () * N + U () * N * (N - 1) / 2 with hc
  have hm : -b • ham t μ U N = Matrix.diagonal fun _ => -b * c := by
    ext i j
    have : i = j := Subsingleton.elim i j
    subst this
    simp [ham, hv i, hc]
  let i0 : Conf Unit N := ⟨fun _ => N, by simp⟩
  have h1 : heat t μ U N b = chi N i0 * NormedSpace.exp (-b • ham t μ U N) i0 i0 * chi N i0 := by
    rw [heat, Fintype.sum_subsingleton _ i0, Fintype.sum_subsingleton _ i0]
  have h2 : chi N i0 * chi N i0 = 1 / (N.factorial : ℝ) := by
    have : chi N i0 = 1 / √(N.factorial : ℝ) := by simp [chi, i0]
    rw [this, div_mul_div_comm, one_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have h3 : NormedSpace.exp (fun _ : Conf Unit N => -b * c) i0 = Real.exp (-b * c) := by rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
  rw [h1, hm, Matrix.exp_diagonal, Matrix.diagonal_apply_eq, h3]
  rw [mul_right_comm, h2]
  ring

/-- Equality in `finite_time` on one site for `U = 0`. -/
theorem finite_time_sharp (μ : Unit → ℝ) (N : ℕ) (b : ℝ) :
    ((N : ℝ) + 2) * (heat (fun _ _ => 0) μ (fun _ => 0) N b * heat (fun _ _ => 0) μ (fun _ => 0) (N + 2) b)
      = (N + 1) * heat (fun _ _ => 0) μ (fun _ => 0) (N + 1) b ^ 2 := by
  rw [one_site_heat, one_site_heat, one_site_heat]
  have e : Real.exp (-b * (μ () * (N : ℕ) + 0 * (N : ℕ) * ((N : ℕ) - 1) / 2)) * Real.exp (-b * (μ () * ((N + 2 : ℕ) : ℝ) + 0 * ((N + 2 : ℕ) : ℝ) * (((N + 2 : ℕ) : ℝ) - 1) / 2))
      = Real.exp (-b * (μ () * ((N + 1 : ℕ) : ℝ) + 0 * ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) - 1) / 2)) ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h0 : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
  rw [div_mul_div_comm, e, div_pow, show N + 2 = (N + 1) + 1 from rfl, Nat.factorial_succ (N + 1), Nat.factorial_succ N]
  push_cast
  rw [show (N : ℝ) + 1 + 1 = N + 2 by ring]
  field_simp

end BoseHubbard
