/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PGCarU
import GDTrotterSymm
import XYTwist.Def

/-!
# Electrons: complex matrices on the Fock space, and a state on all modes as a matrix between two halves

* `a i`: annihilation matrix of the mode `i` on `Finset I → ℂ` (`a_act`: its action, `a_a`, `a_aH`: the canonical anticommutation relations).
* `Folding φ e`: for a splitting `φ : H ⊕ H ≃ I` of the modes into a left half and its mirror image, a unitary map `F` from states to matrices `Ψ`:
  `a_y` acts as `a_y Ψ` for `y` on the left and as `e_y P Ψ P a_y` for the mirror image of `y`, `P = (-1)^N` the parity of the half, `e_y = ±1` any signs.
* `exists_folding`: it exists (from `GD.mirror_CAR` and the uniqueness of the representation, `PG.car_orthogonal`).
-/

open Matrix Finset GD
open scoped ComplexConjugate Kronecker

noncomputable section

namespace EF

/-- A real matrix read as a complex one. -/
def cx {m : Type} [Fintype m] [DecidableEq m] : Matrix m m ℝ →+* Matrix m m ℂ := Complex.ofRealHom.mapMatrix

section cx
variable {m : Type} [Fintype m] [DecidableEq m]
theorem cx_apply (X : Matrix m m ℝ) (i j : m) : cx X i j = (X i j : ℂ) := rfl
theorem cx_H (X : Matrix m m ℝ) : (cx X)ᴴ = cx Xᵀ := by
  ext i j; rw [conjTranspose_apply, cx_apply, cx_apply, transpose_apply, RCLike.star_def, Complex.conj_ofReal]
theorem cx_smul (r : ℝ) (X : Matrix m m ℝ) : cx (r • X) = (r : ℂ) • cx X := by
  ext i j; rw [cx_apply, Matrix.smul_apply, Matrix.smul_apply, cx_apply, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul]
end cx

/-- Complex matrices on the Fock space of the modes `I`: the basis vectors are the finite sets of occupied modes. -/
abbrev Mat (I : Type) := Matrix (Finset I) (Finset I) ℂ

section ops
variable {I : Type} [Fintype I] [LinearOrder I]

theorem cM_transpose (y : I) : (cM y)ᵀ = dM y := by
  unfold cM dM; rw [← toM_cr_transpose, transpose_transpose]
theorem dM_transpose (y : I) : (dM y)ᵀ = cM y := by rw [← cM_transpose, transpose_transpose]
theorem PM_transpose : (PM : Matrix (Finset I) (Finset I) ℝ)ᵀ = PM := by
  have h : ∀ i j : Finset I, (PM : Matrix (Finset I) (Finset I) ℝ) i j = (-1) ^ i.card * (if i = j then 1 else 0) := fun i j => by
    unfold PM toM
    rw [LinearMap.toMatrixAlgEquiv'_apply]
    show (-1) ^ i.card * (Pi.single j (1 : ℝ) : Finset I → ℝ) i = _
    rw [Pi.single_apply]
  ext i j
  rw [transpose_apply, h, h]
  by_cases e : i = j
  · subst e; rfl
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e), mul_zero, mul_zero]

/-- The annihilation matrix of the mode `i`; the creation matrix is `(a i)ᴴ`. -/
def a (i : I) : Mat I := cx (cM i)
/-- The parity `(-1)^N`. -/
def P : Mat I := cx PM

theorem a_H (i : I) : (a i)ᴴ = cx (dM i) := by unfold a; rw [cx_H, cM_transpose]
theorem P_H : (P : Mat I)ᴴ = P := by unfold P; rw [cx_H, PM_transpose]
theorem P_sq : (P : Mat I) * P = 1 := by unfold P; rw [← map_mul, PM_sq, map_one]
theorem P_a (i : I) : P * a i = -(a i * P) := by unfold P a; rw [← map_mul, ← map_mul, PM_c, map_neg]
theorem P_aH (i : I) : P * (a i)ᴴ = -((a i)ᴴ * P) := by rw [a_H]; unfold P; rw [← map_mul, ← map_mul, PM_d, map_neg]

/-- **What `a i` does**: it removes the particle `i`, with the sign `(-1)^(number of occupied modes before i)`; it is `0` if `i` is empty. -/
theorem a_act (i : I) (ψ : Finset I → ℂ) (ξ : Finset I) :
    (a i *ᵥ ψ) ξ = if i ∈ ξ then 0 else (-1) ^ (ξ.filter (· < i)).card * ψ (insert i ξ) := by
  have h : ∀ η : Finset I, a i ξ η = if i ∈ ξ then 0 else (((-1) ^ (ξ.filter (· < i)).card * (if insert i ξ = η then 1 else 0) : ℝ) : ℂ) := fun η => by
    unfold a; rw [cx_apply]; unfold cM toM
    rw [LinearMap.toMatrixAlgEquiv'_apply, an_apply]
    split_ifs <;> simp_all [sg, below]
  simp only [mulVec, dotProduct, h]
  split_ifs with hi
  · simp
  · rw [sum_eq_single (insert i ξ)]
    · simp
    · intro η _ hη; rw [ite_eq_right (Ne.symm hη)]; simp
    · intro h2; exact absurd (mem_univ _) h2

/-- `a_i a_j + a_j a_i = 0`. -/
theorem a_a (i j : I) : a i * a j = -(a j * a i) := by
  unfold a; rw [← map_mul, ← map_mul, ← map_neg]; exact congrArg cx (eq_neg_of_add_eq_zero_left (CAR_M.cc i j))
/-- `a_i a_j* + a_j* a_i = δ_ij`. -/
theorem a_aH (i j : I) : a i * (a j)ᴴ = (if i = j then 1 else 0) - (a j)ᴴ * a i := by
  rw [a_H]; unfold a; rw [← map_mul, ← map_mul, eq_sub_iff_add_eq, ← map_add, CAR_M.cd]
  split_ifs
  · exact map_one _
  · exact map_zero _
end ops

/-- `⟨ψ, X ψ⟩`. -/
def ev {m : Type} [Fintype m] (ψ : m → ℂ) (X : Matrix m m ℂ) : ℂ := star ψ ⬝ᵥ (X *ᵥ ψ)

/-- A state on all modes as a matrix between the two halves. -/
structure Folding {H I : Type} [Fintype H] [LinearOrder H] [Fintype I] [LinearOrder I] (φ : H ⊕ H ≃ I) (e : H → ℝ) where
  F : (Finset I → ℂ) →ₗ[ℂ] Mat H
  G : Mat H → (Finset I → ℂ)
  FG : ∀ Ψ, F (G Ψ) = Ψ
  inner : ∀ ψ χ, star ψ ⬝ᵥ χ = trace ((F ψ)ᴴ * F χ)
  l : ∀ y ψ, F (a (φ (.inl y)) *ᵥ ψ) = a y * F ψ
  r : ∀ y ψ, F (a (φ (.inr y)) *ᵥ ψ) = (e y : ℂ) • (P * F ψ * (P * a y))
  rH : ∀ y ψ, F ((a (φ (.inr y)))ᴴ *ᵥ ψ) = (e y : ℂ) • (P * F ψ * ((a y)ᴴ * P))

section exist
variable {H I : Type} [Fintype H] [LinearOrder H] [Fintype I] [LinearOrder I]

theorem kron_act (κ : Finset I ≃ Finset H × Finset H) (A B : Matrix (Finset H) (Finset H) ℝ) (g : Finset I → ℂ) (u v : Finset H) :
    (cx ((A ⊗ₖ B).submatrix κ κ) *ᵥ g) (κ.symm (u, v)) = (cx A * (Matrix.of fun u v => g (κ.symm (u, v))) * cx Bᵀ) u v := by
  simp only [mulVec, dotProduct, mul_apply, of_apply]
  rw [← Equiv.sum_comp κ.symm, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun v' _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun u' _ => ?_
  rw [cx_apply, cx_apply, cx_apply, submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, kroneckerMap_apply, transpose_apply,
    Complex.ofReal_mul]
  ring

theorem exists_folding (φ : H ⊕ H ≃ I) (e : H → ℝ) (he : ∀ y, e y * e y = 1) : Nonempty (Folding φ e) := by
  classical
  have hcard : Fintype.card (Finset I) = Fintype.card (Finset H × Finset H) := by
    rw [Fintype.card_finset, Fintype.card_prod, Fintype.card_finset, ← Fintype.card_congr φ, Fintype.card_sum, pow_add]
  let κ : Finset I ≃ Finset H × Finset H := Fintype.equivOfCardEq hcard
  let C : I → Matrix (Finset I) (Finset I) ℝ := fun i => (mc cM dM PM e (φ.symm i)).submatrix κ κ
  let D : I → Matrix (Finset I) (Finset I) ℝ := fun i => (md cM dM PM e (φ.symm i)).submatrix κ κ
  have h0 := mirror_CAR (CAR_M (L := H)) PM_sq PM_c PM_d he
  have hm : ∀ X Y : Matrix (Finset H × Finset H) (Finset H × Finset H) ℝ, X.submatrix κ κ * Y.submatrix κ κ = (X * Y).submatrix κ κ :=
    fun X Y => submatrix_mul_equiv X Y κ κ κ
  have hcar : CAR C D := by
    refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
    · show (mc cM dM PM e (φ.symm x)).submatrix κ κ * (mc cM dM PM e (φ.symm y)).submatrix κ κ
        + (mc cM dM PM e (φ.symm y)).submatrix κ κ * (mc cM dM PM e (φ.symm x)).submatrix κ κ = 0
      rw [hm, hm]
      ext i j; exact congrFun (congrFun (h0.cc (φ.symm x) (φ.symm y)) (κ i)) (κ j)
    · show (md cM dM PM e (φ.symm x)).submatrix κ κ * (md cM dM PM e (φ.symm y)).submatrix κ κ
        + (md cM dM PM e (φ.symm y)).submatrix κ κ * (md cM dM PM e (φ.symm x)).submatrix κ κ = 0
      rw [hm, hm]
      ext i j; exact congrFun (congrFun (h0.dd (φ.symm x) (φ.symm y)) (κ i)) (κ j)
    · show (mc cM dM PM e (φ.symm x)).submatrix κ κ * (md cM dM PM e (φ.symm y)).submatrix κ κ
        + (md cM dM PM e (φ.symm y)).submatrix κ κ * (mc cM dM PM e (φ.symm x)).submatrix κ κ = _
      rw [hm, hm]
      have h1 := h0.cd (φ.symm x) (φ.symm y)
      by_cases hxy : x = y
      · rw [ite_eq_left hxy]; rw [ite_eq_left (congrArg _ hxy)] at h1
        rw [← submatrix_one_equiv κ, ← h1]; rfl
      · rw [ite_eq_right hxy]; rw [ite_eq_right (fun h => hxy (φ.symm.injective h))] at h1
        ext i j; exact congrFun (congrFun h1 (κ i)) (κ j)
  have ht0 : ∀ z, (mc cM dM PM e z)ᵀ = md cM dM PM e z := by
    rintro (y | y)
    · show (cM y ⊗ₖ (1 : Matrix (Finset H) (Finset H) ℝ))ᵀ = dM y ⊗ₖ 1
      rw [← kroneckerMap_transpose, cM_transpose, transpose_one]
    · show (e y • (PM ⊗ₖ (dM y * PM)))ᵀ = e y • (PM ⊗ₖ (PM * cM y))
      rw [transpose_smul, ← kroneckerMap_transpose, transpose_mul, dM_transpose, PM_transpose]
  have ht : ∀ i, (C i)ᵀ = D i := fun i => by
    show ((mc cM dM PM e (φ.symm i)).submatrix κ κ)ᵀ = _
    rw [transpose_submatrix, ht0]
  obtain ⟨U, hU1, hU2, hUc, hUd⟩ := PG.car_orthogonal hcar ht cM_transpose
  have hUU : cx Uᵀ * cx U = 1 := by rw [← map_mul, hU2, map_one]
  have hUU' : cx U * cx Uᵀ = 1 := by rw [← map_mul, hU1, map_one]
  have hc : ∀ i (ψ : Finset I → ℂ), cx U *ᵥ (a i *ᵥ ψ) = cx (C i) *ᵥ (cx U *ᵥ ψ) := fun i ψ => by
    rw [mulVec_mulVec, mulVec_mulVec]; unfold a; rw [← map_mul, ← map_mul, hUc]
  have hd : ∀ i (ψ : Finset I → ℂ), cx U *ᵥ ((a i)ᴴ *ᵥ ψ) = cx (D i) *ᵥ (cx U *ᵥ ψ) := fun i ψ => by
    rw [mulVec_mulVec, mulVec_mulVec, a_H, ← map_mul, ← map_mul, hUd]
  let F : (Finset I → ℂ) →ₗ[ℂ] Mat H :=
    { toFun := fun ψ => Matrix.of fun u v => (cx U *ᵥ ψ) (κ.symm (u, v))
      map_add' := fun ψ χ => by ext u v; simp only [mulVec_add, of_apply, Pi.add_apply, Matrix.add_apply]
      map_smul' := fun z ψ => by ext u v; simp only [mulVec_smul, of_apply, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply] }
  refine ⟨⟨F, fun Ψ => cx Uᵀ *ᵥ fun ξ => Ψ (κ ξ).1 (κ ξ).2, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro Ψ; ext u v
    show (cx U *ᵥ (cx Uᵀ *ᵥ fun ξ => Ψ (κ ξ).1 (κ ξ).2)) (κ.symm (u, v)) = _
    rw [mulVec_mulVec, hUU', one_mulVec, Equiv.apply_symm_apply]
  · intro ψ χ
    have h1 : star ψ ⬝ᵥ χ = star (cx U *ᵥ ψ) ⬝ᵥ (cx U *ᵥ χ) := by
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, cx_H, hUU, vecMul_one]
    rw [h1]
    simp only [dotProduct, trace, diag_apply, mul_apply, conjTranspose_apply, Pi.star_apply]
    rw [← Equiv.sum_comp κ.symm, Fintype.sum_prod_type, sum_comm]; rfl
  · intro y ψ; ext u v
    show (cx U *ᵥ (a (φ (.inl y)) *ᵥ ψ)) (κ.symm (u, v)) = _
    have e1 : C (φ (.inl y)) = (cM y ⊗ₖ (1 : Matrix (Finset H) (Finset H) ℝ)).submatrix κ κ := by
      show (mc cM dM PM e (φ.symm (φ (.inl y)))).submatrix κ κ = _
      rw [Equiv.symm_apply_apply]; rfl
    rw [hc, e1, kron_act, transpose_one, map_one, mul_one]; rfl
  · intro y ψ; ext u v
    show (cx U *ᵥ (a (φ (.inr y)) *ᵥ ψ)) (κ.symm (u, v)) = _
    have e1 : C (φ (.inr y)) = e y • (PM ⊗ₖ (dM y * PM)).submatrix κ κ := by
      show (mc cM dM PM e (φ.symm (φ (.inr y)))).submatrix κ κ = _
      rw [Equiv.symm_apply_apply]; rfl
    rw [hc, e1, cx_smul, smul_mulVec, Pi.smul_apply, kron_act, transpose_mul, dM_transpose, PM_transpose, map_mul, Matrix.smul_apply]; rfl
  · intro y ψ; ext u v
    show (cx U *ᵥ ((a (φ (.inr y)))ᴴ *ᵥ ψ)) (κ.symm (u, v)) = _
    have e1 : D (φ (.inr y)) = e y • (PM ⊗ₖ (PM * cM y)).submatrix κ κ := by
      show (md cM dM PM e (φ.symm (φ (.inr y)))).submatrix κ κ = _
      rw [Equiv.symm_apply_apply]; rfl
    rw [hd, e1, cx_smul, smul_mulVec, Pi.smul_apply, kron_act, transpose_mul, cM_transpose, PM_transpose, map_mul, Matrix.smul_apply, a_H]; rfl
end exist
end EF
