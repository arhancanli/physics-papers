/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.OneOrbital

/-!
# General blocks: the energy without field is the lowest one (T = 0, every hopping strength)

Every site `x` carries a block with the modes `A` (orbital and spin).  `κ`: any real polynomial in the bilinears `c*_α c_β` of one block (hopping,
interactions of any kind, number conserving).  `orb ω x σ = ∑_α ω_σ(α) c_{x,α}`: the contact orbitals.  Hypotheses on ONE block, as in
Section 2.2 of the paper: `Herm κ`; `PHsym R κ`: the orthogonal matrix `R` carries `κ` to its particle-hole image; `R` fixes the contact orbitals.
`block_ground_min`: with any phases on the bonds between the blocks the lowest energy is at least the one with the reference signs only.
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder

-- one decidable equality on `Λ ×ₗ A` (the one of the linear order)
attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

/-- The canonical anticommutation relations for a family of matrices, `c*` the adjoint. -/
structure CARf {A m : Type} [DecidableEq A] [Fintype m] [DecidableEq m] (c : A → Matrix m m ℂ) : Prop where
  cc : ∀ α β, c α * c β = -(c β * c α)
  cd : ∀ α β, c α * (c β)ᴴ + (c β)ᴴ * c α = if α = β then 1 else 0

/-- The block operator `κ` in a representation: the letter `(α, β)` stands for `c*_α c_β`. -/
def blk {A m : Type} [Fintype m] [DecidableEq m] (c : A → Matrix m m ℂ) : FreeAlgebra ℝ (A × A) →ₐ[ℝ] Matrix m m ℂ :=
  FreeAlgebra.lift ℝ fun p => (c p.1)ᴴ * c p.2

/-- `κ` is Hermitian. -/
def Herm {A : Type} [DecidableEq A] (κ : FreeAlgebra ℝ (A × A)) : Prop :=
  ∀ (m : Type) [Fintype m] [DecidableEq m] (c : A → Matrix m m ℂ), CARf c → (blk c κ)ᴴ = blk c κ
/-- **The particle-hole symmetry of the block**: `κ` does not change under `c_α ↦ ∑_β R_αβ c*_β`. -/
def PHsym {A : Type} [Fintype A] [DecidableEq A] (R : Matrix A A ℝ) (κ : FreeAlgebra ℝ (A × A)) : Prop :=
  ∀ (m : Type) [Fintype m] [DecidableEq m] (c : A → Matrix m m ℂ), CARf c → blk (fun α => ∑ β, (R α β : ℂ) • (c β)ᴴ) κ = blk c κ

section defs
variable {Λ A σ : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A] [LinearOrder A] [Fintype σ]

/-- `c_{x,α}`. -/
def cB (x : Λ) (α : A) : Mat (Λ ×ₗ A) := a (toLex (x, α))
/-- The contact orbital `∑_α ω_σ(α) c_{x,α}`. -/
def orb (ω : σ → A → ℝ) (x : Λ) (τ : σ) : Mat (Λ ×ₗ A) := ∑ α, (ω τ α : ℂ) • cB x α
/-- `∑_σ J_σ a*_{x,σ} a_{y,σ}`. -/
def hB (ω : σ → A → ℝ) (J : σ → ℝ) (x y : Λ) : Mat (Λ ×ₗ A) := ∑ τ, (J τ : ℂ) • ((orb ω x τ)ᴴ * orb ω y τ)
/-- The hopping on one bond with the phase `u`. -/
def Kb (ω : σ → A → ℝ) (J : σ → ℝ) (x y : Λ) (s : ℝ) (u : ℂ) : Mat (Λ ×ₗ A) := -((s : ℂ) • (u • hB ω J x y + (u • hB ω J x y)ᴴ))

theorem car_cB (x : Λ) : CARf (cB x : A → Mat (Λ ×ₗ A)) where
  cc _ _ := a_a _ _
  cd α β := by
    unfold cB; rw [a_aH]
    by_cases h : α = β
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; abel
    · rw [ite_eq_right h, ite_eq_right fun e => h (congrArg Prod.snd (toLex.injective e))]; abel

omit [Fintype σ] in
theorem orb_anti (ω : σ → A → ℝ) {x y : Λ} (h : x ≠ y) (τ τ' : σ) : orb ω y τ' * (orb ω x τ)ᴴ = -((orb ω x τ)ᴴ * orb ω y τ') := by
  unfold orb
  rw [conjTranspose_sum, sum_mul_sum, sum_mul_sum, sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun α _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun β _ => ?_
  have h1 : cB y β * (cB x α)ᴴ = -((cB x α)ᴴ * cB y β) := by
    unfold cB; rw [a_aH, ite_eq_right (fun e => h (congrArg Prod.fst (toLex.injective e)).symm), zero_sub]
  rw [conjTranspose_smul, smul_mul_smul_comm, smul_mul_smul_comm, h1, smul_neg, mul_comm]
theorem hB_H (ω : σ → A → ℝ) (J : σ → ℝ) (x y : Λ) : (hB ω J x y)ᴴ = hB ω J y x := by
  unfold hB; rw [conjTranspose_sum]
  exact sum_congr rfl fun τ _ => by
    rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, RCLike.star_def, Complex.conj_ofReal]
theorem Kb_flip (ω : σ → A → ℝ) (J : σ → ℝ) (x y : Λ) (s : ℝ) (u : ℂ) : Kb ω J y x s (conj u) = Kb ω J x y s u := by
  unfold Kb; rw [conjTranspose_smul, conjTranspose_smul, hB_H, hB_H, RCLike.star_def, Complex.conj_conj, add_comm]
theorem Kb_H (ω : σ → A → ℝ) (J : σ → ℝ) (x y : Λ) (s : ℝ) (u : ℂ) : (Kb ω J x y s u)ᴴ = Kb ω J x y s u := by
  unfold Kb; rw [conjTranspose_neg, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, RCLike.star_def, Complex.conj_ofReal, add_comm]
end defs

/-! ### Halves -/

/-- A state as a matrix between two halves of the blocks; the modes of the right half are renamed by `R`. -/
structure Fb (Λ Λ' A : Type) [Fintype Λ] [LinearOrder Λ] [Fintype Λ'] [LinearOrder Λ'] [Fintype A] [LinearOrder A] (r : Λ → Λ) (e : Λ → ℝ)
    (R : Matrix A A ℝ) where
  ι : Λ' → Λ
  F : (Finset (Λ ×ₗ A) → ℂ) →ₗ[ℂ] Mat (Λ' ×ₗ A)
  G : Mat (Λ' ×ₗ A) → (Finset (Λ ×ₗ A) → ℂ)
  FG : ∀ Ψ, F (G Ψ) = Ψ
  inner : ∀ ψ χ, star ψ ⬝ᵥ χ = trace ((F ψ)ᴴ * F χ)
  fl : ∀ x α ψ, F (cB (ι x) α *ᵥ ψ) = cB x α * F ψ
  fr : ∀ x α ψ, F (cB (r (ι x)) α *ᵥ ψ) = (e (ι x) : ℂ) • (P * F ψ * (P * ∑ β, (R α β : ℂ) • cB x β))

/-- An orthogonal matrix of the modes is carried by a unitary matrix on the Fock space. -/
theorem car_unitary {I : Type} [Fintype I] [LinearOrder I] {O : Matrix I I ℝ} (hO : O * Oᵀ = 1) : ∃ U : Mat I, (∀ ψ, Uᴴ *ᵥ (U *ᵥ ψ) = ψ) ∧
    (∀ ψ, U *ᵥ (Uᴴ *ᵥ ψ) = ψ) ∧ ∀ i, U * a i = (∑ j, (O i j : ℂ) • a j) * U := by
  let C : I → Matrix (Finset I) (Finset I) ℝ := fun i => ∑ j, O i j • GD.cM j
  let D : I → Matrix (Finset I) (Finset I) ℝ := fun i => ∑ j, O i j • GD.dM j
  have bil : ∀ (X Y : I → Matrix (Finset I) (Finset I) ℝ) (i i' : I), (∑ j, O i j • X j) * (∑ k, O i' k • Y k) + (∑ k, O i' k • Y k) * (∑ j, O i j • X j)
      = ∑ j, ∑ k, (O i j * O i' k) • (X j * Y k + Y k * X j) := fun X Y i i' => by
    rw [sum_mul_sum, sum_mul_sum, sum_comm (s := univ) (t := univ) (f := fun k j => (O i' k • Y k) * (O i j • X j)), ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (O i' k), smul_add]
  have h2 : ∀ i i', (∑ j, O i j * O i' j) = if i = i' then 1 else 0 := fun i i' => by
    have := congrFun (congrFun hO i) i'
    rw [mul_apply, one_apply] at this; exact this
  have hcar : GD.CAR C D := by
    refine ⟨fun i i' => ?_, fun i i' => ?_, fun i i' => ?_⟩
    · refine (bil GD.cM GD.cM i i').trans (sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_)
      rw [GD.CAR_M.cc, smul_zero]
    · refine (bil GD.dM GD.dM i i').trans (sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_)
      rw [GD.CAR_M.dd, smul_zero]
    · refine (bil GD.cM GD.dM i i').trans ?_
      have e1 : ∀ j, ∑ k, (O i j * O i' k) • (GD.cM j * GD.dM k + GD.dM k * GD.cM j) = (O i j * O i' j) • (1 : Matrix (Finset I) (Finset I) ℝ) := fun j => by
        rw [sum_eq_single j]
        · rw [GD.CAR_M.cd, ite_eq_left rfl]
        · intro k _ hk; rw [GD.CAR_M.cd, ite_eq_right (Ne.symm hk), smul_zero]
        · intro h; exact absurd (mem_univ _) h
      rw [sum_congr rfl fun j _ => e1 j, ← sum_smul, h2]
      split_ifs
      · exact one_smul _ _
      · exact zero_smul _ _
  have ht : ∀ i, (C i)ᵀ = D i := fun i => by
    show (∑ j, O i j • GD.cM j)ᵀ = ∑ j, O i j • GD.dM j
    rw [transpose_sum]; exact sum_congr rfl fun j _ => by rw [transpose_smul, cM_transpose]
  obtain ⟨U, hU1, hU2, hUc, -⟩ := PG.car_orthogonal hcar ht cM_transpose
  have k1 : (cx U)ᴴ * cx U = 1 := by rw [cx_H, ← map_mul, hU2, map_one]
  have k2 : cx U * (cx U)ᴴ = 1 := by rw [cx_H, ← map_mul, hU1, map_one]
  refine ⟨cx U, fun ψ => by rw [mulVec_mulVec, k1, one_mulVec], fun ψ => by rw [mulVec_mulVec, k2, one_mulVec], fun i => ?_⟩
  have h1 : cx (C i) = ∑ j, (O i j : ℂ) • a j := by
    show cx (∑ j, O i j • GD.cM j) = _
    rw [map_sum]; exact sum_congr rfl fun j _ => by rw [cx_smul]; rfl
  rw [← h1]; unfold a; rw [← map_mul, ← map_mul, hUc]

section exist
variable {Λ A : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A] [LinearOrder A]

/-- New modes on the right half: a unitary matrix on the Fock space. -/
theorem exists_rename (left : Λ → Bool) {R : Matrix A A ℝ} (hR : R * Rᵀ = 1) : ∃ U : Mat (Λ ×ₗ A), (∀ ψ, Uᴴ *ᵥ (U *ᵥ ψ) = ψ) ∧
    (∀ ψ, U *ᵥ (Uᴴ *ᵥ ψ) = ψ) ∧ ∀ x α, U * cB x α = (if left x = true then cB x α else ∑ β, (R α β : ℂ) • cB x β) * U := by
  let T : Λ → Matrix A A ℝ := fun x => if left x = true then 1 else R
  have hT : ∀ x, T x * (T x)ᵀ = 1 := fun x => by
    show (if left x = true then 1 else R) * (if left x = true then 1 else R)ᵀ = 1
    split_ifs
    · rw [transpose_one, one_mul]
    · exact hR
  let O : Matrix (Λ ×ₗ A) (Λ ×ₗ A) ℝ := Matrix.of fun i j => if (ofLex i).1 = (ofLex j).1 then T (ofLex i).1 (ofLex i).2 (ofLex j).2 else 0
  have hO : O * Oᵀ = 1 := by
    ext i j
    rw [mul_apply, one_apply, ← Equiv.sum_comp (toLex : Λ × A ≃ Λ ×ₗ A), Fintype.sum_prod_type]
    show ∑ y, ∑ β, (if (ofLex i).1 = y then T (ofLex i).1 (ofLex i).2 β else 0) * (if (ofLex j).1 = y then T (ofLex j).1 (ofLex j).2 β else 0) = _
    rw [sum_eq_single (ofLex i).1]
    · by_cases h : (ofLex j).1 = (ofLex i).1
      · have h1 : ∑ β, T (ofLex i).1 (ofLex i).2 β * T (ofLex i).1 (ofLex j).2 β = if (ofLex i).2 = (ofLex j).2 then 1 else 0 := by
          have := congrFun (congrFun (hT (ofLex i).1) (ofLex i).2) (ofLex j).2
          rw [mul_apply, one_apply] at this; exact this
        have h3 : ∀ β, (if (ofLex i).1 = (ofLex i).1 then T (ofLex i).1 (ofLex i).2 β else 0) * (if (ofLex j).1 = (ofLex i).1 then T (ofLex j).1 (ofLex j).2 β else 0)
            = T (ofLex i).1 (ofLex i).2 β * T (ofLex i).1 (ofLex j).2 β := fun β => by rw [ite_eq_left rfl, ite_eq_left h, h]
        rw [sum_congr rfl fun β _ => h3 β, h1]
        by_cases h4 : (ofLex i).2 = (ofLex j).2
        · rw [ite_eq_left h4, ite_eq_left (ofLex.injective (Prod.ext h.symm h4))]
        · rw [ite_eq_right h4, ite_eq_right fun e => h4 (by rw [e])]
      · rw [ite_eq_right fun e => h (by rw [e])]
        exact sum_eq_zero fun β _ => by rw [ite_eq_right h, mul_zero]
    · intro y _ hy; exact sum_eq_zero fun β _ => by rw [ite_eq_right (Ne.symm hy), zero_mul]
    · intro h; exact absurd (mem_univ _) h
  obtain ⟨U, hU1, hU2, hU⟩ := car_unitary hO
  refine ⟨U, hU1, hU2, fun x α => ?_⟩
  have h1 : ∑ j, (O (toLex (x, α)) j : ℂ) • a j = if left x = true then cB x α else ∑ β, (R α β : ℂ) • cB x β := by
    rw [← Equiv.sum_comp (toLex : Λ × A ≃ Λ ×ₗ A), Fintype.sum_prod_type, sum_eq_single x]
    · have h2 : ∀ β, (O (toLex (x, α)) (toLex (x, β)) : ℂ) • a (toLex (x, β)) = (T x α β : ℂ) • cB x β := fun β => by
        have : O (toLex (x, α)) (toLex (x, β)) = T x α β := by
          show (if x = x then T x α β else 0) = _
          rw [ite_eq_left rfl]
        rw [this]; rfl
      rw [sum_congr rfl fun β _ => h2 β]
      show ∑ β, ((((if left x = true then (1 : Matrix A A ℝ) else R) α β : ℝ)) : ℂ) • cB x β = _
      split_ifs
      · rw [sum_eq_single α]
        · rw [one_apply_eq, Complex.ofReal_one, one_smul]
        · intro β _ hβ; rw [one_apply_ne (Ne.symm hβ), Complex.ofReal_zero, zero_smul]
        · intro h; exact absurd (mem_univ _) h
      · rfl
    · intro y _ hy
      refine sum_eq_zero fun β _ => ?_
      have : O (toLex (x, α)) (toLex (y, β)) = 0 := by
        show (if x = y then T x α β else 0) = _
        rw [ite_eq_right (Ne.symm hy)]
      rw [this, Complex.ofReal_zero, zero_smul]
    · intro h; exact absurd (mem_univ _) h
  rw [← h1]; exact hU (toLex (x, α))

/-- All modes are the modes of the left blocks and their mirror images. -/
def φB (S : SRefl Λ) : S.HS ×ₗ A ⊕ S.HS ×ₗ A ≃ Λ ×ₗ A where
  toFun
    | .inl y => toLex ((ofLex y).1.1, (ofLex y).2)
    | .inr y => toLex (S.r (ofLex y).1.1, (ofLex y).2)
  invFun i := if h : S.left (ofLex i).1 = true then .inl (toLex (⟨(ofLex i).1, h⟩, (ofLex i).2))
    else .inr (toLex (⟨S.r (ofLex i).1, S.r_left h⟩, (ofLex i).2))
  left_inv := by
    rintro (y | y)
    · have h1 := (ofLex y).1.2
      simp [h1]
    · have h1 := (ofLex y).1.2
      have h2 : ¬ S.left (S.r (ofLex y).1.1) = true := by rw [S.left_r, h1]; simp
      simp [h2, S.rr]
  right_inv := by
    intro i
    by_cases h : S.left (ofLex i).1 = true
    · simp [h]
    · simp [h, S.rr]

theorem exists_fb (S : SRefl Λ) (e : Λ → ℝ) (he : ∀ x, e x * e x = 1) {R : Matrix A A ℝ} (hR : R * Rᵀ = 1) :
    ∃ (Λ' : Type) (_ : Fintype Λ') (_ : LinearOrder Λ') (W : Fb Λ Λ' A S.r e R), ∀ x, S.left x = true ↔ ∃ x', W.ι x' = x := by
  obtain ⟨W⟩ := exists_folding (φB (A := A) S) (fun y : S.HS ×ₗ A => e (ofLex y).1.1) (fun y => he _)
  obtain ⟨U, hU1, hU2, hU⟩ := exists_rename (A := A) S.left hR
  refine ⟨S.HS, inferInstance, inferInstance, ⟨fun x => x.1, W.F ∘ₗ Matrix.mulVecLin U, fun Ψ => Uᴴ *ᵥ W.G Ψ, fun Ψ => ?_, fun ψ χ => ?_, fun x α ψ => ?_,
    fun x α ψ => ?_⟩, fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨x', h⟩; rw [← h]; exact x'.2⟩⟩
  · show W.F (U *ᵥ (Uᴴ *ᵥ W.G Ψ)) = Ψ
    rw [hU2, W.FG]
  · show star ψ ⬝ᵥ χ = trace ((W.F (U *ᵥ ψ))ᴴ * W.F (U *ᵥ χ))
    rw [← W.inner, star_mulVec, ← dotProduct_mulVec, hU1]
  · show W.F (U *ᵥ (cB x.1 α *ᵥ ψ)) = cB x α * W.F (U *ᵥ ψ)
    rw [mulVec_mulVec, hU, ite_eq_left x.2, ← mulVec_mulVec]
    exact W.l (toLex (x, α)) _
  · show W.F (U *ᵥ (cB (S.r x.1) α *ᵥ ψ)) = _ • (P * W.F (U *ᵥ ψ) * _)
    have hl : ¬ S.left (S.r x.1) = true := by rw [S.left_r, x.2]; simp
    rw [mulVec_mulVec, hU, ite_eq_right hl, ← mulVec_mulVec, sum_mulVec, map_sum, mul_sum, mul_sum, smul_sum]
    refine sum_congr rfl fun β _ => ?_
    rw [smul_mulVec, map_smul, mul_smul_comm, mul_smul_comm, smul_comm]
    congr 1
    exact W.r (toLex (x, β)) _
end exist
end EF
