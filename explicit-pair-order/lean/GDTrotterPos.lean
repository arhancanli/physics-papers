import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic

/-! # Continuous time: the trace of `exp` of a real symmetric matrix is positive -/

open Finset

namespace GD

/-- The trace of the exponential of a symmetric matrix is positive. -/
theorem trace_exp_pos {m : Type} [Fintype m] [DecidableEq m] [Nonempty m] {M : Matrix m m ℝ} (hM : M.IsSymm) :
    0 < Matrix.trace (NormedSpace.exp M) := by
  set E := NormedSpace.exp ((1 / 2 : ℝ) • M) with hE
  have hEs : E.transpose = E := (hM.smul (1 / 2 : ℝ)).exp
  have h1 : NormedSpace.exp M = E.transpose * E := by
    rw [hEs, hE, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]; norm_num
  have h2 : Matrix.trace (E.transpose * E) = ∑ j, ∑ i, E i j ^ 2 := by simp [Matrix.trace, Matrix.mul_apply, sq]
  have hne : E ≠ 0 := (Matrix.isUnit_exp _).ne_zero
  obtain ⟨i, j, hij⟩ : ∃ i j, E i j ≠ 0 := by
    by_contra hh
    push_neg at hh
    exact hne (Matrix.ext hh)
  rw [h1, h2]
  exact sum_pos' (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    ⟨j, mem_univ _, sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, by positivity⟩⟩

end GD
