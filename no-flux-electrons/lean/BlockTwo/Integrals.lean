/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pairs.PairWord

/-!
# Small tools for the examples: number operators, evolutions that are numbers, integrals of squares of the correlation functions
-/

open Matrix Finset GD MeasureTheory
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section flat
variable {I : Type} [Fintype I] [LinearOrder I]
/-- The number operator of one mode. -/
theorem num_diag (α : I) : (a α)ᴴ * a α = diagonal fun S : Finset I => if α ∈ S then (1 : ℂ) else 0 := by
  ext S T
  rw [mul_apply, diagonal_apply]
  simp only [conjTranspose_apply, a_ens]
  by_cases hS : α ∈ S
  · rw [sum_eq_single (S.erase α)]
    · rw [if_neg (notMem_erase α S), if_neg (notMem_erase α S), insert_erase hS, if_pos rfl]
      by_cases hST : S = T
      · subst hST; simp [hS, ← mul_pow]
      · simp [hST]
    · intro R _ hR
      by_cases hα : α ∈ R
      · simp [hα]
      · have : insert α R ≠ S := fun e => hR (by rw [← e, erase_insert hα])
        simp [hα, this]
    · intro h; exact absurd (mem_univ _) h
  · rw [sum_eq_zero, if_neg hS, ite_self]
    intro R _
    by_cases hα : α ∈ R
    · simp [hα]
    · have : insert α R ≠ S := fun e => hS (e ▸ mem_insert_self α R)
      simp [hα, this]
theorem ee_scal {n : Type} [Fintype n] [DecidableEq n] (g t : ℝ) : ee ((g : ℂ) • (1 : Matrix n n ℂ)) t = (Real.exp (t * g) : ℂ) • 1 := by
  have h4 := NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := Matrix n n ℂ) ((t * g : ℝ) : ℂ)
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp] at h4
  unfold ee; rw [smul_smul, ← Complex.ofReal_mul]; exact h4.symm
/-- If `X` maps `v` into the eigenspace of the energy `g`, the evolution is a number. -/
theorem ee_eig {n : Type} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ} {v : n → ℂ} {g : ℝ} (h : K *ᵥ v = (g : ℂ) • v) (t : ℝ) : ee K t *ᵥ v = (Real.exp (t * g) : ℂ) • v := by
  by_cases hv : v = 0
  · subst hv; simp
  have h1 : K * kb v v = ((g : ℂ) • 1) * kb v v := by rw [mul_kb, h, smul_mul_assoc, one_mul]; ext i j; simp [kb, vecMulVec_apply, mul_assoc]
  have h2 := ee_congr h1 (by rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]) t
  rw [ee_scal, smul_mul_assoc, one_mul] at h2
  have h3 := congrArg (· *ᵥ v) h2
  simp only [mul_kb, kb_vec, smul_mulVec] at h3
  have hne : star v ⬝ᵥ v ≠ 0 := fun h0 => hv (dotProduct_star_self_eq_zero.1 h0)
  rw [smul_comm] at h3
  exact smul_right_injective _ hne h3
end flat

namespace PB
variable {A J : Type} [Fintype A] [LinearOrder A] [Fintype J] {κ : FreeAlgebra ℝ (A × A)} {ω : J → A → ℝ} (B : PB κ ω)
theorem sqi {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ u, |f u| ≤ qq ω ^ 2 * Real.exp (-(B.g * |u|))) : IntegrableOn (fun u => f u ^ 2) (Set.Ioi 0) := by
  have h0 : IntegrableOn (fun u : ℝ => (qq ω ^ 2) ^ 2 * Real.exp (-(2 * B.g) * u)) (Set.Ioi 0) := (exp_neg_integrableOn_Ioi 0 (by have := B.g_pos; linarith)).const_mul _
  refine h0.mono' (hf.pow 2).aestronglyMeasurable.restrict ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun u hu => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  calc _ ≤ (qq ω ^ 2 * Real.exp (-(B.g * |u|))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h u) 2
    _ = _ := by rw [mul_pow, abs_of_pos hu, ← Real.exp_nat_mul]; congr 2; push_cast; ring
theorem rho_sqi (i j : J) : IntegrableOn (fun u => B.rho i j u ^ 2) (Set.Ioi 0) := B.sqi (B.rho_cont i j) (B.rho_le i j)
theorem xi_sqi (i j : J) : IntegrableOn (fun u => B.xi i j u ^ 2) (Set.Ioi 0) := B.sqi (B.xi_cont i j) (B.xi_le i j)
end PB
end EF
