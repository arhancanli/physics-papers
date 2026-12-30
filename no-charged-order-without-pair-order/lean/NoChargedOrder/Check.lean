/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoChargedOrder.Main

/-!
# Check of the definitions on two sites

The definitions are evaluated on `Λ = Fin 2`.  At infinite temperature in effect (`A = U = J = 0`) one has `G(0,0) = 1/4`, `G(0,1) = 0` and
`⟨b*_0 b*_1 b_1 b_0⟩ = 1/16`.  So the inequality for quartets holds, and the wrong variant with the factor `1/2` in the place of `2` is false (`wrong_quartet`).
The wrong variant of `one_electron` without the square is false too (`wrong_one_electron`): `⟨n_{0↑}⟩ = 1/2 > 1/4 = G(0,0)`.
-/

open Matrix Finset
open scoped ComplexConjugate Kronecker

namespace NoChargedOrder

/-- Annihilation: `c_{0↑} |{0}, ∅⟩ = |∅, ∅⟩`. -/
example : cE (0 : Fin 2) .up (∅, ∅) ({0}, ∅) = 1 := by simp [cE, fa, sg, kroneckerMap_apply]

/-- The sign of the electrons: `c_{1↑} |{0,1}, ∅⟩ = -|{0}, ∅⟩`. -/
example : cE (1 : Fin 2) .up ({0}, ∅) ({0, 1}, ∅) = -1 := by
  have h1 : ({0} : Finset (Fin 2)) = ({0, 1} : Finset (Fin 2)).erase 1 := by decide
  have h2 : (({0, 1} : Finset (Fin 2)).filter (· = 0)).card = 1 := by decide
  simp [cE, fa, sg, kroneckerMap_apply, h1, h2]

/-- Two sites with hopping `-1`, attraction `4` and no pair hopping satisfy the assumptions. -/
example : Attractive (!![0, -1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) (fun _ => 4) (fun _ _ => 0) where
  herm := by ext i j; fin_cases i <;> fin_cases j <;> simp
  U_nonneg _ := by norm_num
  J_nonneg _ _ := le_rfl
  J_symm _ _ := rfl

theorem zero_attr : Attractive (0 : Matrix (Fin 2) (Fin 2) ℂ) (fun _ => 0) (fun _ _ => 0) where
  herm := by simp [IsHermitian]
  U_nonneg _ := le_rfl
  J_nonneg _ _ := le_rfl
  J_symm _ _ := rfl

theorem avg_free (β : ℝ) (X : Matrix (Conf (Fin 2)) (Conf (Fin 2)) ℂ) : avg (rho β 0 (fun _ => 0) (fun _ _ => 0)) X = trace X / 16 := by
  have h1 : Ham (0 : Matrix (Fin 2) (Fin 2) ℂ) (fun _ => 0) (fun _ _ => 0) = 0 := by simp [Ham]
  rw [avg, rho, h1, smul_zero, neg_zero, NormedSpace.exp_zero, one_mul, trace_one]
  congr 1

/-- `b_x* b_x` is the projection on the configurations in which `x` is occupied twice. -/
theorem bb_diag (x : Fin 2) : (b x)ᴴ * b x = diagonal fun S : Conf (Fin 2) => if x ∈ S.1 ∧ x ∈ S.2 then (1 : ℂ) else 0 := by
  rw [← num_num, num_diag, num_diag, diagonal_mul_diagonal]
  congr 1; ext S
  by_cases h1 : x ∈ S.1 <;> by_cases h2 : x ∈ S.2 <;> simp [h1, h2]

theorem G_free_diag (x : Fin 2) (β : ℝ) : G (rho β 0 (fun _ => 0) (fun _ _ => 0)) x x = 1 / 4 := by
  rw [G, avg_free, bb_diag, trace_diagonal]
  have : ∑ S : Conf (Fin 2), (if x ∈ S.1 ∧ x ∈ S.2 then (1 : ℂ) else 0) = 4 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (univ.filter fun S : Conf (Fin 2) => x ∈ S.1 ∧ x ∈ S.2).card = 4 := by fin_cases x <;> decide
    rw [this]; norm_num
  rw [this]; norm_num

theorem quartet_free (β : ℝ) : avg (rho β (0 : Matrix (Fin 2) (Fin 2) ℂ) (fun _ => 0) (fun _ _ => 0)) ((b 0)ᴴ * (b 1)ᴴ * b 1 * b 0) = 1 / 16 := by
  have e : (b (0 : Fin 2))ᴴ * (b 1)ᴴ * b 1 * b 0 = ((b 0)ᴴ * b 0) * ((b 1)ᴴ * b 1) := by
    have h1 : b (0 : Fin 2) * (b 1)ᴴ = (b 1)ᴴ * b 0 := b_bd 0 1 (by decide)
    have h2 : b (0 : Fin 2) * b 1 = b 1 * b 0 := pa_comm car 0 1
    calc _ = (b (0 : Fin 2))ᴴ * (b (1 : Fin 2))ᴴ * (b 1 * b 0) := by simp only [mul_assoc]
      _ = (b (0 : Fin 2))ᴴ * ((b (1 : Fin 2))ᴴ * b 0) * b 1 := by rw [← h2]; simp only [mul_assoc]
      _ = _ := by rw [← h1]; simp only [mul_assoc]
  rw [avg_free, e, bb_diag, bb_diag, diagonal_mul_diagonal, trace_diagonal]
  have : ∑ S : Conf (Fin 2), ((if (0 : Fin 2) ∈ S.1 ∧ (0 : Fin 2) ∈ S.2 then (1 : ℂ) else 0) * if (1 : Fin 2) ∈ S.1 ∧ (1 : Fin 2) ∈ S.2 then 1 else 0) = 1 := by
    have h1 : ∀ S : Conf (Fin 2), ((if (0 : Fin 2) ∈ S.1 ∧ (0 : Fin 2) ∈ S.2 then (1 : ℂ) else 0) * if (1 : Fin 2) ∈ S.1 ∧ (1 : Fin 2) ∈ S.2 then 1 else 0)
        = if S = (univ, univ) then 1 else 0 := by
      intro S
      have : S = (univ, univ) ↔ ((0 : Fin 2) ∈ S.1 ∧ (0 : Fin 2) ∈ S.2) ∧ ((1 : Fin 2) ∈ S.1 ∧ (1 : Fin 2) ∈ S.2) := by revert S; decide
      rw [ite_mul, one_mul, zero_mul, ← ite_and]; simp only [this]
    simp only [h1, Finset.sum_ite_eq', mem_univ, if_true]
  rw [this]

theorem G_free_off (β : ℝ) : G (rho β (0 : Matrix (Fin 2) (Fin 2) ℂ) (fun _ => 0) (fun _ _ => 0)) 0 1 = 0 := by
  have t : trace (fc (0 : Fin 2) * fa 1) = 0 := by
    have h1 : fa (1 : Fin 2) * fc 0 = -(fc 0 * fa 1) := by have := fa_fc (1 : Fin 2) 0; rw [if_neg (by decide)] at this; exact eq_neg_of_add_eq_zero_left this
    have h2 := trace_mul_comm (fa (1 : Fin 2)) (fc 0)
    rw [h1, trace_neg] at h2
    have h3 : (2 : ℂ) * trace (fc (0 : Fin 2) * fa 1) = 0 := by linear_combination -h2
    exact (mul_eq_zero.1 h3).resolve_left two_ne_zero
  rw [G, avg_free, ← pc_dE, ← pa_cE, pcpa_eq, trace_kronecker, t]; simp

theorem one_free (β : ℝ) : avg (rho β (0 : Matrix (Fin 2) (Fin 2) ℂ) (fun _ => 0) (fun _ _ => 0)) ((cE 0 .up)ᴴ * cE 0 .up) = 1 / 2 := by
  have h1 := num_diag (0 : Fin 2) .up
  rw [num] at h1
  rw [avg_free, h1, trace_diagonal]
  have : ∑ S : Conf (Fin 2), (if (0 : Fin 2) ∈ S.1 then (1 : ℂ) else 0) = 8 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (univ.filter fun S : Conf (Fin 2) => (0 : Fin 2) ∈ S.1).card = 8 := by decide
    rw [this]; norm_num
  simp only [this]; norm_num

/-- The inequality `one_electron` without the square is false. -/
theorem wrong_one_electron : ¬ ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (U : Fin 2 → ℝ) (J : Fin 2 → Fin 2 → ℝ), Attractive A U J → ∀ β : ℝ, 0 < β → ∀ y x : Fin 2,
    ‖avg (rho β A U J) ((cE y .up)ᴴ * cE x .up)‖ ≤ G (rho β A U J) y x := by
  intro h
  have := h 0 _ _ zero_attr 1 one_pos 0 0
  rw [one_free, G_free_diag] at this
  norm_num at this

/-- The inequality `quartet` with the factor `1/2` in the place of `2` is false. -/
theorem wrong_quartet : ¬ ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (U : Fin 2 → ℝ) (J : Fin 2 → Fin 2 → ℝ), Attractive A U J → ∀ β : ℝ, 0 < β → ∀ y y' x' x : Fin 2,
    (avg (rho β A U J) ((b y)ᴴ * (b y')ᴴ * b x' * b x)).re ≤ 1 / 2 * (G (rho β A U J) y x * G (rho β A U J) y' x' + G (rho β A U J) y x' * G (rho β A U J) y' x) := by
  intro h
  have := h 0 _ _ zero_attr 1 one_pos 0 1 1 0
  rw [quartet_free, G_free_diag, G_free_diag, G_free_off] at this
  norm_num at this

end NoChargedOrder
