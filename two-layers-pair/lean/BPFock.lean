/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The Fock space of electrons on a finite set of sites

Taken over unchanged (only the imports are smaller) from the public paper `no-charged-order-without-pair-order` (files `Car.lean`, first definitions, and `Fock.lean`).
`fa x` removes a particle from the site `x`, with the sign `(-1)^(number of occupied sites before x)`.  The electrons live on pairs
`(S↑, S↓)` of sets of sites: `c_{x↑} = a_x ⊗ 1`, `c_{x↓} = P ⊗ a_x`, `P = (-1)^(number of particles)`.  `car`: the canonical
anticommutation relations.
-/

open Matrix Finset
open scoped ComplexConjugate Kronecker

namespace NoChargedOrder

/-- The two spin states of an electron. -/
inductive Spin | up | dn
  deriving DecidableEq

instance : Fintype Spin := ⟨{.up, .dn}, fun x => by cases x <;> simp⟩

section
variable {Λ : Type} [DecidableEq Λ] {n : Type} [Fintype n] [DecidableEq n]

/-- The canonical anticommutation relations: `c x s` annihilates, `d x s` creates an electron. -/
structure CAR (c d : Λ → Spin → Matrix n n ℂ) : Prop where
  cc : ∀ x s y t, c x s * c y t + c y t * c x s = 0
  dd : ∀ x s y t, d x s * d y t + d y t * d x s = 0
  cd : ∀ x s y t, c x s * d y t + d y t * c x s = if x = y ∧ s = t then 1 else 0
end

variable {Λ : Type} [LinearOrder Λ]

/-- `(-1)^(number of occupied sites before u)`. -/
def sg (u : Λ) (S : Finset Λ) : ℂ := (-1) ^ (S.filter (· < u)).card

theorem sg_sq (u : Λ) (S : Finset Λ) : sg u S * sg u S = 1 := by
  unfold sg; rw [← mul_pow]; norm_num

theorem sg_conj (u : Λ) (S : Finset Λ) : conj (sg u S) = sg u S := by simp [sg]

theorem sg_insert {u v : Λ} {S : Finset Λ} (h : v ∉ S) : sg u (insert v S) = if v < u then - sg u S else sg u S := by
  unfold sg
  rw [filter_insert]
  split_ifs with h1
  · rw [card_insert_of_notMem (by simp [h]), pow_succ]; ring
  · rfl

theorem sg_erase {u v : Λ} {S : Finset Λ} (h : v ∈ S) : sg u (S.erase v) = if v < u then - sg u S else sg u S := by
  have h1 := sg_insert (u := u) (notMem_erase v S)
  rw [insert_erase h] at h1
  split_ifs at h1 ⊢
  · rw [h1, neg_neg]
  · exact h1.symm

/-- `a_u`: the particle at `u` is removed; `0` if there is none. -/
def fa (u : Λ) : Matrix (Finset Λ) (Finset Λ) ℂ := of fun S T => if u ∈ T ∧ S = T.erase u then sg u T else 0

/-- `a*_u`: a particle is put at `u`; `0` if there is one. -/
def fc (u : Λ) : Matrix (Finset Λ) (Finset Λ) ℂ := of fun S T => if u ∉ T ∧ S = insert u T then sg u T else 0

/-- `(-1)^(number of particles)`. -/
def par : Matrix (Finset Λ) (Finset Λ) ℂ := diagonal fun S => (-1) ^ S.card

theorem fa_star (u : Λ) : (fa u)ᴴ = fc u := by
  ext S T
  simp only [conjTranspose_apply, fa, fc, of_apply]
  by_cases h : u ∈ S ∧ T = S.erase u
  · obtain ⟨h1, rfl⟩ := h
    rw [if_pos ⟨h1, rfl⟩, if_pos ⟨by simp, by rw [insert_erase h1]⟩, sg_erase h1, if_neg (lt_irrefl u)]
    exact sg_conj u S
  · rw [if_neg h, if_neg, star_zero]
    rintro ⟨h1, rfl⟩
    exact h ⟨by simp, by rw [erase_insert h1]⟩

theorem fc_star (u : Λ) : (fc u)ᴴ = fa u := by rw [← fa_star, conjTranspose_conjTranspose]

theorem fa_real (u : Λ) : (fa u).map conj = fa u := by
  ext S T; simp only [map_apply, fa, of_apply]; split_ifs
  · exact sg_conj u T
  · simp

theorem fc_real (u : Λ) : (fc u).map conj = fc u := by
  ext S T; simp only [map_apply, fc, of_apply]; split_ifs
  · exact sg_conj u T
  · simp

variable [Fintype Λ]

theorem fa_mul (u : Λ) (M : Matrix (Finset Λ) (Finset Λ) ℂ) (S T : Finset Λ) :
    (fa u * M) S T = if u ∈ S then 0 else sg u S * M (insert u S) T := by
  rw [mul_apply]
  split_ifs with h
  · refine sum_eq_zero fun R _ => ?_
    rw [fa, of_apply, if_neg, zero_mul]
    rintro ⟨_, rfl⟩
    simp at h
  · rw [sum_eq_single (insert u S)]
    · rw [fa, of_apply, if_pos ⟨by simp, by rw [erase_insert h]⟩, sg_insert h, if_neg (lt_irrefl u)]
    · intro R _ hR
      rw [fa, of_apply, if_neg, zero_mul]
      rintro ⟨h1, rfl⟩
      exact hR (by rw [insert_erase h1])
    · simp

theorem fc_mul (u : Λ) (M : Matrix (Finset Λ) (Finset Λ) ℂ) (S T : Finset Λ) :
    (fc u * M) S T = if u ∈ S then sg u S * M (S.erase u) T else 0 := by
  rw [mul_apply]
  split_ifs with h
  · rw [sum_eq_single (S.erase u)]
    · rw [fc, of_apply, if_pos ⟨by simp, by rw [insert_erase h]⟩, sg_erase h, if_neg (lt_irrefl u)]
    · intro R _ hR
      rw [fc, of_apply, if_neg, zero_mul]
      rintro ⟨h1, rfl⟩
      exact hR (by rw [erase_insert h1])
    · simp
  · refine sum_eq_zero fun R _ => ?_
    rw [fc, of_apply, if_neg, zero_mul]
    rintro ⟨_, rfl⟩
    simp at h

/-- Entries of the unit matrix, as a function. -/
def dl (S T : Finset Λ) : ℂ := (1 : Matrix (Finset Λ) (Finset Λ) ℂ) S T

theorem fa_entry (u : Λ) (S T : Finset Λ) : fa u S T = if u ∈ S then 0 else sg u S * dl (insert u S) T := by
  rw [dl, ← fa_mul, mul_one]

theorem fc_entry (u : Λ) (S T : Finset Λ) : fc u S T = if u ∈ S then sg u S * dl (S.erase u) T else 0 := by
  rw [dl, ← fc_mul, mul_one]

theorem fc_fc (u v : Λ) : fc u * fc v + fc v * fc u = 0 := by
  ext S T
  simp only [Matrix.add_apply, fc_mul, fc_entry, Matrix.zero_apply]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · rcases lt_trichotomy u v with h | rfl | h
    · simp [hu, hv, h.ne, h.ne', sg_erase, h, h.not_gt, erase_right_comm (a := u) (b := v)]; ring
    · simp
    · simp [hu, hv, h.ne, h.ne', sg_erase, h, h.not_gt, erase_right_comm (a := u) (b := v)]; ring
  · simp [hv]
  · simp [hu]
  · simp [hu, hv]

theorem fa_fa (u v : Λ) : fa u * fa v + fa v * fa u = 0 := by
  have := congrArg conjTranspose (fc_fc v u)
  simpa [conjTranspose_add, conjTranspose_mul, fc_star] using this

theorem fa_fc (u v : Λ) : fa u * fc v + fc v * fa u = if u = v then 1 else 0 := by
  ext S T
  rcases eq_or_ne u v with rfl | huv
  · simp only [Matrix.add_apply, fa_mul, fc_mul, fa_entry, fc_entry, ite_true]
    change _ = dl S T
    by_cases hu : u ∈ S
    · have h1 : sg u S * (sg u S * dl S T) = dl S T := by rw [← mul_assoc, sg_sq, one_mul]
      simp [hu, sg_erase, h1]
    · have h1 : sg u S * (sg u S * dl S T) = dl S T := by rw [← mul_assoc, sg_sq, one_mul]
      simp [hu, sg_insert, h1]
  · simp only [Matrix.add_apply, fa_mul, fc_mul, fa_entry, fc_entry, if_neg huv, Matrix.zero_apply]
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S <;> simp [hu, hv, huv]
    · by_cases hv : v ∈ S
      · have h1 : (insert u S).erase v = insert u (S.erase v) := erase_insert_of_ne huv
        rcases lt_or_gt_of_ne huv with h | h
        · simp [hu, hv, huv, huv.symm, h1, sg_insert, sg_erase, h, h.not_gt]; ring
        · simp [hu, hv, huv, huv.symm, h1, sg_insert, sg_erase, h, h.not_gt]; ring
      · simp [hu, hv, huv.symm]

theorem par_sq : (par : Matrix (Finset Λ) (Finset Λ) ℂ) * par = 1 := by
  rw [par, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext S; rw [← mul_pow]; norm_num

omit [Fintype Λ] in
theorem par_star : (par : Matrix (Finset Λ) (Finset Λ) ℂ)ᴴ = par := by
  rw [par, diagonal_conjTranspose]; congr 1; ext S; simp

theorem par_fa (u : Λ) : par * fa u + fa u * par = 0 := by
  ext S T
  rw [Matrix.add_apply, par, diagonal_mul, mul_diagonal, fa, of_apply, Matrix.zero_apply]
  split_ifs with h
  · obtain ⟨h1, rfl⟩ := h
    rw [← card_erase_add_one h1, pow_succ]; ring
  · simp

theorem par_fc (u : Λ) : par * fc u + fc u * par = 0 := by
  have := congrArg conjTranspose (par_fa u)
  rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, par_star, fa_star, conjTranspose_zero, add_comm] at this
  exact this

/-- The configurations of the electrons: the sites occupied by up and by down electrons. -/
abbrev Conf (Λ : Type) := Finset Λ × Finset Λ

/-- `c_{xσ}` annihilates an electron with spin `σ` at the site `x`. -/
def cE (x : Λ) : Spin → Matrix (Conf Λ) (Conf Λ) ℂ
  | .up => fa x ⊗ₖ 1
  | .dn => par ⊗ₖ fa x

/-- `c*_{xσ}` creates it. -/
def dE (x : Λ) (s : Spin) : Matrix (Conf Λ) (Conf Λ) ℂ := (cE x s)ᴴ

omit [Fintype Λ] in
theorem dE_up (x : Λ) : dE x .up = fc x ⊗ₖ 1 := by rw [dE, cE, conjTranspose_kronecker, fa_star, conjTranspose_one]

omit [Fintype Λ] in
theorem dE_dn (x : Λ) : dE x .dn = par ⊗ₖ fc x := by rw [dE, cE, conjTranspose_kronecker, fa_star, par_star]

theorem kron_anti {a b : Matrix (Finset Λ) (Finset Λ) ℂ} (h : a * par + par * a = 0) :
    (a ⊗ₖ (1 : Matrix (Finset Λ) (Finset Λ) ℂ)) * (par ⊗ₖ b) + (par ⊗ₖ b) * (a ⊗ₖ 1) = 0 := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, ← add_kronecker, h, zero_kronecker]

/-- **The canonical anticommutation relations.** -/
theorem car : CAR (cE : Λ → Spin → Matrix (Conf Λ) (Conf Λ) ℂ) dE where
  cc x s y t := by
    cases s <;> cases t
    · rw [cE, cE, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, ← add_kronecker, fa_fa, zero_kronecker]
    · exact kron_anti (by rw [add_comm]; exact par_fa x)
    · rw [add_comm]; exact kron_anti (by rw [add_comm]; exact par_fa y)
    · rw [cE, cE, ← mul_kronecker_mul, ← mul_kronecker_mul, par_sq, ← kronecker_add, fa_fa, kronecker_zero]
  dd x s y t := by
    cases s <;> cases t
    · rw [dE_up, dE_up, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, ← add_kronecker, fc_fc, zero_kronecker]
    · rw [dE_up, dE_dn]; exact kron_anti (by rw [add_comm]; exact par_fc x)
    · rw [dE_up, dE_dn, add_comm]; exact kron_anti (by rw [add_comm]; exact par_fc y)
    · rw [dE_dn, dE_dn, ← mul_kronecker_mul, ← mul_kronecker_mul, par_sq, ← kronecker_add, fc_fc, kronecker_zero]
  cd x s y t := by
    cases s <;> cases t
    · rw [cE, dE_up, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, ← add_kronecker, fa_fc]
      by_cases h : x = y <;> simp [h]
    · rw [cE, dE_dn, kron_anti (by rw [add_comm]; exact par_fa x)]; simp
    · rw [cE, dE_up, add_comm, kron_anti (by rw [add_comm]; exact par_fc y)]; simp
    · rw [cE, dE_dn, ← mul_kronecker_mul, ← mul_kronecker_mul, par_sq, ← kronecker_add, fa_fc]
      by_cases h : x = y <;> simp [h]

end NoChargedOrder
