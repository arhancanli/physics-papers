import Mathlib
import BoseConvex.Heat

/-! `heat t μ U N b` is the number `d_N(b)` of the paper, written as a power series without the exponential of a matrix. -/

open Finset

namespace BoseHubbard

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Matrix.Norms.Operator in
/-- **`heat` is the power series** `∑_k (-b)^k / k! ⟨χ_N, H_N^k χ_N⟩`. -/
theorem heat_series (t : V → V → ℝ) (v U : V → ℝ) (N : ℕ) (b : ℝ) :
    HasSum (fun k : ℕ => (-b) ^ k / (k.factorial : ℝ) * ∑ n : Conf V N, ∑ m : Conf V N,
        1 / √(∏ x, ((n.1 x).factorial : ℝ)) * (BoseHubbard.ham t v U N ^ k) n m * (1 / √(∏ x, ((m.1 x).factorial : ℝ))))
      (BoseHubbard.heat t v U N b) := by
  let L : Matrix (Conf V N) (Conf V N) ℝ →+ ℝ :=
    { toFun := fun A => ∑ n : Conf V N, ∑ m : Conf V N, BoseHubbard.chi N n * A n m * BoseHubbard.chi N m
      map_zero' := by simp
      map_add' := fun A B => by simp only [Matrix.add_apply, mul_add, add_mul, sum_add_distrib] }
  have hL : Continuous L := by
    refine continuous_finset_sum _ fun n _ => continuous_finset_sum _ fun m _ => ?_
    exact (continuous_const.mul (continuous_id.matrix_elem n m)).mul continuous_const
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-b • BoseHubbard.ham t v U N)).map L hL
  refine h1.congr_fun fun k => ?_
  simp only [Function.comp, L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_pow, Matrix.smul_apply, smul_eq_mul, BoseHubbard.chi, mul_sum]
  exact sum_congr rfl fun n _ => sum_congr rfl fun m _ => by ring

end BoseHubbard
