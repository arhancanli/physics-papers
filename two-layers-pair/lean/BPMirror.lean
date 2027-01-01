/-
Copyright (c) 2027 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BPAbstract
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# From vectors of the tensor product to matrices

A vector `ψ` on `m × m` is written as `ψ (i, j) = (M Θ*) i j` with a unitary `Θ` (time reversal).  Then
`<ψ, (A ⊗ B) ψ> = tr M* A M (tw B)`, `tw B = Θ* Bᵀ Θ`.  If `tw h = h` and `tw O_i = ε_i O_i`, then the Hamiltonian
`h ⊗ 1 + 1 ⊗ h + ∑ g_i O_i ⊗ O_i` has the energy functional of `BPAbstract` with `c_i = - g_i ε_i`.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

namespace Bilayer

/-- The real part of `<ψ, H ψ>`. -/
def quad {n : Type*} [Fintype n] (H : Matrix n n ℂ) (ψ : n → ℂ) : ℝ := (star ψ ⬝ᵥ (H *ᵥ ψ)).re

/-- The lowest energy of `H` in a set of states. -/
noncomputable def lowest {n : Type*} [Fintype n] (H : Matrix n n ℂ) (S : Set (n → ℂ)) : ℝ := sInf (quad H '' S)

section
variable {n : Type*} [Fintype n]
theorem quad_add (A B : Matrix n n ℂ) (ψ : n → ℂ) : quad (A + B) ψ = quad A ψ + quad B ψ := by
  simp [quad, add_mulVec, dotProduct_add]
theorem quad_smul (t : ℝ) (A : Matrix n n ℂ) (ψ : n → ℂ) : quad ((t : ℂ) • A) ψ = t * quad A ψ := by
  simp [quad, smul_mulVec, dotProduct_smul]
theorem quad_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix n n ℂ) (ψ : n → ℂ) : quad (∑ i ∈ s, A i) ψ = ∑ i ∈ s, quad (A i) ψ := by
  simp [quad, sum_mulVec, dotProduct_sum]
end

variable {m : Type*} [Fintype m]

/-- The vector with the entries of a matrix. -/
def vc (Z : Matrix m m ℂ) : m × m → ℂ := fun p => Z p.1 p.2

omit [Fintype m] in
theorem vc_eq_zero {Z : Matrix m m ℂ} : vc Z = 0 ↔ Z = 0 :=
  ⟨fun h => Matrix.ext fun i j => congrFun h (i, j), fun h => by rw [h]; rfl⟩

theorem kron_vc (A B Z : Matrix m m ℂ) : (A ⊗ₖ B) *ᵥ vc Z = vc (A * Z * Bᵀ) := by
  ext ⟨i, j⟩
  simp only [vc, mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, mul_apply, transpose_apply, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem dot_vc (Y Z : Matrix m m ℂ) : star (vc Y) ⬝ᵥ vc Z = trace (Yᴴ * Z) := by
  simp only [vc, dotProduct, trace, diag_apply, mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Pi.star_apply]
  rw [sum_comm]

/-- Time reversal of an operator, as an antiautomorphism. -/
def tw (Θ B : Matrix m m ℂ) : Matrix m m ℂ := Θᴴ * Bᵀ * Θ

/-- The vector that belongs to the matrix `M`. -/
def phi (Θ M : Matrix m m ℂ) : m × m → ℂ := vc (M * Θᴴ)

theorem quad_kron (Θ A B M : Matrix m m ℂ) : quad (A ⊗ₖ B) (phi Θ M) = rtr (Mᴴ * A * M * tw Θ B) := by
  rw [quad, phi, kron_vc, dot_vc, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc Θ, trace_mul_comm, rtr, tw]
  simp only [mul_assoc]

variable [DecidableEq m] {ι : Type*} [Fintype ι] {κ : Type*}

/-- Two equal systems with Hamiltonian `h`, coupled by `∑ g_i O_i ⊗ O_i`. -/
def H2 (h : Matrix m m ℂ) (g : ι → ℝ) (O : ι → Matrix m m ℂ) : Matrix (m × m) (m × m) ℂ :=
  h ⊗ₖ 1 + 1 ⊗ₖ h + ∑ i, (g i : ℂ) • (O i ⊗ₖ O i)

/-- Normalised vectors annihilated by all `X k ⊗ 1` and all `1 ⊗ Y k`. -/
def VSec (X Y : κ → Matrix m m ℂ) : Set (m × m → ℂ) :=
  {ψ | (∀ k, (X k ⊗ₖ (1 : Matrix m m ℂ)) *ᵥ ψ = 0) ∧ (∀ k, ((1 : Matrix m m ℂ) ⊗ₖ Y k) *ᵥ ψ = 0) ∧ star ψ ⬝ᵥ ψ = 1}

theorem tw_one {Θ : Matrix m m ℂ} (hΘ : Θᴴ * Θ = 1) : tw Θ 1 = 1 := by rw [tw, transpose_one, mul_one, hΘ]

theorem quad_H2 {Θ : Matrix m m ℂ} (hΘ : Θᴴ * Θ = 1) {h : Matrix m m ℂ} (hh : tw Θ h = h) (g ε : ι → ℝ)
    {O : ι → Matrix m m ℂ} (hε : ∀ i, tw Θ (O i) = (ε i : ℂ) • O i) (M : Matrix m m ℂ) :
    quad (H2 h g O) (phi Θ M) = en h (fun i => -(g i * ε i)) O M := by
  rw [H2, quad_add, quad_add, quad_sum, quad_kron, quad_kron, tw_one hΘ, hh, mul_one, mul_one, en, sub_eq_add_neg, ← sum_neg_distrib]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [quad_smul, quad_kron, hε, mul_smul_comm, rtr_smul]; ring

theorem phi_mem {Θ : Matrix m m ℂ} (hΘ : Θᴴ * Θ = 1) {X Y : κ → Matrix m m ℂ} (hY : ∀ k, tw Θ (Y k) = Y k) (M : Matrix m m ℂ) :
    phi Θ M ∈ VSec X Y ↔ M ∈ Sec X Y := by
  have cancel : ∀ Z : Matrix m m ℂ, Z * Θᴴ = 0 ↔ Z = 0 := fun Z =>
    ⟨fun h => by rw [← mul_one Z, ← hΘ, ← mul_assoc, h, zero_mul], fun h => by rw [h, zero_mul]⟩
  have cancel' : ∀ Z : Matrix m m ℂ, Z * Θ = 0 ↔ Z = 0 := fun Z =>
    ⟨fun h => by rw [← mul_one Z, ← mul_eq_one_comm.mp hΘ, ← mul_assoc, h, zero_mul], fun h => by rw [h, zero_mul]⟩
  have a : ∀ k, (X k ⊗ₖ (1 : Matrix m m ℂ)) *ᵥ phi Θ M = 0 ↔ X k * M = 0 := fun k => by
    rw [phi, kron_vc, vc_eq_zero, transpose_one, mul_one, ← mul_assoc, cancel]
  have b : ∀ k, ((1 : Matrix m m ℂ) ⊗ₖ Y k) *ᵥ phi Θ M = 0 ↔ M * Y k = 0 := fun k => by
    rw [phi, kron_vc, vc_eq_zero, one_mul, ← cancel', mul_assoc, mul_assoc, ← mul_assoc Θᴴ]
    change M * tw Θ (Y k) = 0 ↔ _
    rw [hY]
  have c : star (phi Θ M) ⬝ᵥ phi Θ M = 1 ↔ rtr (Mᴴ * M) = 1 := by
    rw [phi, dot_vc, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc, hΘ, mul_one,
      trace_eq_rtr, Complex.ofReal_eq_one]
  simp only [VSec, Sec, Set.mem_setOf_eq, a, b, c]

theorem image_eq {Θ : Matrix m m ℂ} (hΘ : Θᴴ * Θ = 1) {h : Matrix m m ℂ} (hh : tw Θ h = h) (g ε : ι → ℝ)
    {O : ι → Matrix m m ℂ} (hε : ∀ i, tw Θ (O i) = (ε i : ℂ) • O i) {X Y : κ → Matrix m m ℂ} (hY : ∀ k, tw Θ (Y k) = Y k) :
    quad (H2 h g O) '' VSec X Y = en h (fun i => -(g i * ε i)) O '' Sec X Y := by
  ext e
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    have hs : ψ = phi Θ (of (fun i j => ψ (i, j)) * Θ) := by
      rw [phi, mul_assoc, mul_eq_one_comm.mp hΘ, mul_one]; rfl
    rw [hs] at hψ ⊢
    exact ⟨_, (phi_mem hΘ hY _).mp hψ, (quad_H2 hΘ hh g ε hε _).symm⟩
  · rintro ⟨M, hM, rfl⟩
    exact ⟨_, (phi_mem hΘ hY M).mpr hM, quad_H2 hΘ hh g ε hε M⟩

/-- The pairing inequality for two equal systems with a time reversal `Θ`, with a remainder `δ`. -/
theorem lowest_ineq {Θ : Matrix m m ℂ} (hΘ : Θᴴ * Θ = 1) {h : Matrix m m ℂ} (hh : tw Θ h = h) (g ε : ι → ℝ)
    {O : ι → Matrix m m ℂ} (hε : ∀ i, tw Θ (O i) = (ε i : ℂ) • O i) (hO : ∀ i, (O i)ᴴ = O i) (hg : ∀ i, g i * ε i ≤ 0)
    {X Y : κ → Matrix m m ℂ} (tX : ∀ k, tw Θ (X k) = X k) (tY : ∀ k, tw Θ (Y k) = Y k) (hX : ∀ k, (X k)ᴴ = X k)
    (hY : ∀ k, (Y k)ᴴ = Y k) (hne : (VSec X Y).Nonempty) (δ : ℝ)
    (hδ : ∀ M ∈ Sec X Y, δ ≤ ∑ i, -(g i * ε i) * (rtr (O i * (M * Mᴴ)) - rtr (O i * (Mᴴ * M))) ^ 2) :
    lowest (H2 h g O) (VSec X X) + lowest (H2 h g O) (VSec Y Y) + δ ≤ 2 * lowest (H2 h g O) (VSec X Y) := by
  have hne' : (Sec X Y).Nonempty := by
    have := hne.image (quad (H2 h g O))
    rw [image_eq hΘ hh g ε hε tY] at this
    exact Set.image_nonempty.mp this
  simp only [lowest, image_eq hΘ hh g ε hε tX, image_eq hΘ hh g ε hε tY]
  exact Emin_ineq h _ O hO (fun i => by linarith [hg i]) hX hY hne' δ hδ

end Bilayer
