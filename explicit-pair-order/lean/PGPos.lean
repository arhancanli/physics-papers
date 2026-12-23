import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic

/-! # `Tr P e^H > 0` for a symmetric projection `P ≠ 0` and a symmetric matrix `H` -/

open Matrix Finset

namespace PG

theorem trace_proj_exp_pos {m : Type} [Fintype m] [DecidableEq m] {P H : Matrix m m ℝ} (hP : P.IsSymm) (hP2 : P * P = P)
    (h0 : P ≠ 0) (hH : H.IsSymm) : 0 < trace (P * NormedSpace.exp H) := by
  set E : Matrix m m ℝ := NormedSpace.exp ((1 / 2 : ℝ) • H) with hE
  have e1 : NormedSpace.exp H = E * E := by
    rw [hE, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]; norm_num
  have e2 : Eᵀ = E := by
    rw [hE, ← Matrix.exp_transpose, transpose_smul, hH.eq]
  have e3 : IsUnit E := Matrix.isUnit_exp _
  have h1 : trace (P * NormedSpace.exp H) = trace ((P * E) * (P * E)ᵀ) := by
    rw [transpose_mul, e2, hP.eq, e1]
    calc trace (P * (E * E)) = trace (P * P * (E * E)) := by rw [hP2]
      _ = trace (P * (P * (E * E))) := by rw [mul_assoc]
      _ = trace (P * (E * E) * P) := trace_mul_comm _ _
      _ = trace (P * E * (E * P)) := by simp only [mul_assoc]
  have h2 : P * E ≠ 0 := fun h => h0 (by
    obtain ⟨u, hu⟩ := e3
    have := congrArg (· * (↑u⁻¹ : Matrix m m ℝ)) h
    simpa [← hu, mul_assoc] using this)
  rw [h1]
  have h3 : trace ((P * E) * (P * E)ᵀ) = ∑ i, ∑ j, (P * E) i j ^ 2 := by
    simp only [trace, diag_apply, mul_apply (M := P * E), transpose_apply, sq]
  rw [h3]
  obtain ⟨i, j, hij⟩ : ∃ i j, (P * E) i j ≠ 0 := by
    by_contra h; push Not at h; exact h2 (Matrix.ext h)
  exact sum_pos' (fun i _ => sum_nonneg fun j _ => sq_nonneg _)
    ⟨i, mem_univ _, sum_pos' (fun j _ => sq_nonneg _) ⟨j, mem_univ _, by positivity⟩⟩

end PG
