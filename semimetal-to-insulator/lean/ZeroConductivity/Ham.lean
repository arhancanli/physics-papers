/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Site
import ZeroConductivity.Trotter

/-!
# The Hamiltonian as the limit of short time steps

`HK K U = (U/2) ∑_z (n_z - 1)² - ∑_{x,y} K_{xy} ∑_s c*_{xs} c_{ys}`.  The time step `Mst (e^{-Ut/4}) t K` has the derivative `-HK K U` at
`t = 0`.
-/

open Matrix Finset Filter Topology
open scoped Kronecker ComplexOrder Matrix.Norms.Operator

namespace ZeroConductivity

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-- **The Hamiltonian** for a symmetric hopping matrix `K`. -/
noncomputable def HK (K : Λ → Λ → ℝ) (U : ℝ) : Matrix (Conf Λ) (Conf Λ) ℂ :=
  ((U / 2 : ℝ) : ℂ) • ∑ z, (num cE dE z - 1) * (num cE dE z - 1) - Kin K

theorem num_diag (z : Λ) : num cE dE z - 1 = diagonal fun S : Conf Λ => ((qc S z : ℤ) : ℂ) := by
  have h : fc z * fa z = diagonal fun S : Finset Λ => if z ∈ S then (1 : ℂ) else 0 := by
    ext S T
    rw [fc_mul, diagonal_apply]
    by_cases hz : z ∈ S
    · rw [if_pos hz, fa, of_apply]
      by_cases e : S = T
      · subst e; rw [if_pos ⟨hz, rfl⟩, if_pos rfl, if_pos hz, sg_sq]
      · rw [if_neg, mul_zero, if_neg e]
        rintro ⟨h1, h2⟩
        exact e (by rw [← insert_erase hz, h2, insert_erase h1])
    · rw [if_neg hz]; split_ifs <;> rfl
  rw [num, hop_eq, h]
  ext ⟨S1, S2⟩ ⟨T1, T2⟩
  by_cases e1 : S1 = T1 <;> by_cases e2 : S2 = T2 <;>
    simp [kronecker_apply, diagonal_apply, one_apply, e1, e2, qc]

theorem int_diag : ∑ z : Λ, (num cE dE z - 1) * (num cE dE z - 1) = diagonal fun S : Conf Λ => ((nch S : ℕ) : ℂ) := by
  ext S T
  rw [Matrix.sum_apply]
  simp only [num_diag, diagonal_mul_diagonal, diagonal_apply]
  by_cases e : S = T
  · simp only [if_pos e]
    rw [nch, card_filter]
    push_cast
    refine sum_congr rfl fun z _ => ?_
    obtain ⟨h1, h2⟩ := qc_range S z
    have h3 : qc S z = -1 ∨ qc S z = 0 ∨ qc S z = 1 := by omega
    rcases h3 with h | h | h <;> simp [h]
  · simp only [if_neg e, sum_const_zero]

theorem Kin_star {K : Λ → Λ → ℝ} (hKs : ∀ x y, K x y = K y x) : (Kin K)ᴴ = Kin K := by
  have e : ∀ x y : Λ, (hop (cE (Λ := Λ)) dE x y)ᴴ = hop cE dE y x := fun x y => by
    simp only [hop, conjTranspose_add, conjTranspose_mul, dE, conjTranspose_conjTranspose]
  simp only [Kin, conjTranspose_sum, conjTranspose_smul, e, Complex.star_def, Complex.conj_ofReal]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hKs]

theorem Mst_herm (α ε : ℝ) {K : Λ → Λ → ℝ} (hKs : ∀ x y, K x y = K y x) : (Mst α ε K).IsHermitian := by
  rw [Matrix.IsHermitian, Mst, conjTranspose_mul, conjTranspose_mul, Edg_star, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
    Kin_star hKs, Complex.star_def, Complex.conj_ofReal, mul_assoc]

theorem HK_herm {K : Λ → Λ → ℝ} (U : ℝ) (hKs : ∀ x y, K x y = K y x) : (HK K U).IsHermitian := by
  rw [Matrix.IsHermitian, HK, conjTranspose_sub, conjTranspose_smul, Kin_star hKs, int_diag, diagonal_conjTranspose, Complex.star_def,
    Complex.conj_ofReal]
  congr 3; ext S; simp

/-- The generator of the factors for the charges. -/
noncomputable def Xd (U : ℝ) : Matrix (Conf Λ) (Conf Λ) ℂ := diagonal fun S => ((-(U / 4) * nch S : ℝ) : ℂ)

theorem Edg_exp (U t : ℝ) : (Edg (Real.exp (-(U / 4) * t)) : Matrix (Conf Λ) (Conf Λ) ℂ) = NormedSpace.exp (t • Xd U) := by
  have h : t • (Xd U : Matrix (Conf Λ) (Conf Λ) ℂ) = diagonal fun S => ((t * (-(U / 4) * nch S) : ℝ) : ℂ) := by
    ext S T
    rw [Matrix.smul_apply, Xd, diagonal_apply, diagonal_apply]
    split_ifs
    · rw [Complex.real_smul, ← Complex.ofReal_mul]
    · rw [smul_zero]
  rw [h, Matrix.exp_diagonal, Edg]
  congr 1; ext S
  rw [Pi.coe_exp]
  beta_reduce
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, ← Real.exp_nat_mul]
  congr 2; ring

theorem Edg_curve (U : ℝ) : Curve (fun t : ℝ => (Edg (Real.exp (-(U / 4) * t)) : Matrix (Conf Λ) (Conf Λ) ℂ)) (Xd U) := by
  constructor
  · simp only [Edg_exp, zero_smul, NormedSpace.exp_zero]
  · simp only [Edg_exp]; exact hasDerivAt_exp_smul_zero _

/-- **The time step is a curve with the derivative `-H`.** -/
theorem Mst_curve (K : Λ → Λ → ℝ) (U : ℝ) :
    Curve (fun t : ℝ => (Mst (Real.exp (-(U / 4) * t)) t K : Matrix (Conf Λ) (Conf Λ) ℂ)) (-HK K U) := by
  have h := ((Edg_curve (Λ := Λ) U).mul (Curve.linear (Kin K))).mul (Edg_curve U)
  have e1 : (Xd U + Kin K + Xd U : Matrix (Conf Λ) (Conf Λ) ℂ) = -HK K U := by
    rw [HK, int_diag, neg_sub, add_right_comm, add_comm, sub_eq_add_neg]
    congr 1
    ext S T
    rw [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Xd, diagonal_apply, diagonal_apply]
    split_ifs
    · push_cast; rw [smul_eq_mul]; ring
    · simp
  have e2 : ∀ t : ℝ, (t : ℂ) • Kin K = t • (Kin K : Matrix (Conf Λ) (Conf Λ) ℂ) := fun t => by
    ext S T; rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [e1] at h
  simp only [Mst, e2]
  exact h

/-- `Tr e^{-βH} > 0`. -/
theorem trace_exp_pos {H : Matrix (Conf Λ) (Conf Λ) ℂ} (hH : H.IsHermitian) : 0 < (trace (NormedSpace.exp H)).re := by
  have h1 : ((1 / 2 : ℝ) • H).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, hH.eq]; simp
  have h2 : NormedSpace.exp H = (NormedSpace.exp ((1 / 2 : ℝ) • H))ᴴ * NormedSpace.exp ((1 / 2 : ℝ) • H) := by
    rw [← Matrix.exp_conjTranspose, h1.eq, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]; norm_num
  rw [h2, trace_sq]
  have h3 : NormedSpace.exp ((1 / 2 : ℝ) • H) ≠ 0 := (Matrix.isUnit_exp _).ne_zero
  obtain ⟨S, hS⟩ := Function.ne_iff.1 h3
  obtain ⟨T, hT⟩ := Function.ne_iff.1 hS
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨(T, S), mem_univ _, pow_pos (norm_pos_iff.2 hT) 2⟩

end ZeroConductivity
