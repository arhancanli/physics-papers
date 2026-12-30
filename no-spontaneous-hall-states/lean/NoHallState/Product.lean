/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.Lattice

/-!
# The product density matrix of independent electrons

`rhoA q = ∏ q^(number of electrons) / (1 + q)^(2|Λ|)`; its relations with the creation and annihilation operators.
-/

open Matrix Finset Filter Topology
open NormedSpace (exp)
open scoped ComplexConjugate ComplexOrder Kronecker

namespace NoHallState

/-! ### The product state -/

section Atomic
variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-- `q^(number of particles)`, one species. -/
def dq (q : ℝ) : Matrix (Finset Λ) (Finset Λ) ℂ := diagonal fun S => (q : ℂ) ^ S.card

theorem fa_dq (q : ℝ) (x : Λ) : fa x * dq q = (q : ℂ) • (dq q * fa x) := by
  ext S T
  rw [dq, mul_diagonal, Matrix.smul_apply, diagonal_mul, fa, of_apply]
  split_ifs with h
  · obtain ⟨h1, rfl⟩ := h
    rw [← card_erase_add_one h1, pow_succ, smul_eq_mul]; ring
  · simp

theorem dq_fc (q : ℝ) (x : Λ) : dq q * fc x = (q : ℂ) • (fc x * dq q) := by
  ext S T
  rw [dq, Matrix.smul_apply, mul_diagonal, diagonal_mul, fc, of_apply]
  split_ifs with h
  · obtain ⟨h1, rfl⟩ := h
    rw [card_insert_of_notMem h1, pow_succ, smul_eq_mul]; ring
  · simp

theorem dq_par (q : ℝ) : (dq q : Matrix (Finset Λ) (Finset Λ) ℂ) * par = par * dq q := by
  rw [dq, par, diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; ext S; ring

/-- `∏ q^(numbers of electrons)`, divided by the partition function. -/
noncomputable def rhoA (q : ℝ) : Matrix (Conf Λ) (Conf Λ) ℂ := (((1 + q) ^ (2 * Fintype.card Λ))⁻¹ : ℝ) • (dq q ⊗ₖ dq q)

theorem rhoA_diag (q : ℝ) : rhoA (Λ := Λ) q = diagonal fun C : Conf Λ => ((((1 + q) ^ (2 * Fintype.card Λ))⁻¹ * q ^ (C.1.card + C.2.card) : ℝ) : ℂ) := by
  rw [rhoA, dq, diagonal_kronecker_diagonal]
  ext C C'
  rw [Matrix.smul_apply, diagonal_apply, diagonal_apply]
  split_ifs
  · rw [Complex.real_smul]; push_cast; ring
  · simp

theorem sum_conf (q : ℝ) : ∑ C : Conf Λ, q ^ (C.1.card + C.2.card) = (1 + q) ^ (2 * Fintype.card Λ) := by
  have h : ∑ S : Finset Λ, q ^ S.card = (1 + q) ^ Fintype.card Λ := by
    have := Fintype.sum_pow_mul_eq_add_pow Λ q 1
    simpa [add_comm] using this
  rw [Fintype.sum_prod_type]
  simp only [pow_add, ← mul_sum, ← sum_mul]
  rw [h, two_mul, pow_add]

theorem rhoA_trace {q : ℝ} (hq : 0 < q) : trace (rhoA (Λ := Λ) q) = 1 := by
  rw [rhoA_diag, trace_diagonal, ← Complex.ofReal_sum, ← mul_sum, sum_conf, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]

/-- One operator as a matrix. -/
def let1 (x : Λ) (s : Spin) (b : Bool) : Matrix (Conf Λ) (Conf Λ) ℂ := if b then (cE x s)ᴴ else cE x s

theorem let1_anti (x y : Λ) (s t : Spin) (b c : Bool) :
    let1 x s b * let1 y t c + let1 y t c * let1 x s b = if x = y ∧ s = t ∧ b ≠ c then 1 else 0 := by
  have hc := car (Λ := Λ)
  cases b <;> cases c <;> simp only [let1, if_true, if_false, Bool.false_eq_true, ne_eq, not_true, and_false, not_false_iff, reduceCtorEq, and_true]
  · exact hc.cc (x, s) (y, t)
  · have := hc.cd (x, s) (y, t); simp only [Prod.mk.injEq] at this; exact this
  · have := hc.cd (y, t) (x, s); simp only [Prod.mk.injEq] at this
    rw [add_comm, this]; exact if_congr (by constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩) rfl rfl
  · exact hc.dd (x, s) (y, t)

/-- Moving an operator through the density matrix. -/
theorem let1_rho (q : ℝ) (x : Λ) (s : Spin) (b : Bool) :
    ((if b then 1 else q : ℝ) : ℂ) • (rhoA q * let1 x s b) = ((if b then q else 1 : ℝ) : ℂ) • (let1 x s b * rhoA q) := by
  cases b <;> cases s <;> simp only [let1, if_true, if_false, Bool.false_eq_true, rhoA, Matrix.smul_mul, Matrix.mul_smul, Complex.ofReal_one, one_smul]
  · rw [cE, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, fa_dq, smul_kronecker, smul_comm]
  · rw [cE, ← mul_kronecker_mul, ← mul_kronecker_mul, fa_dq, kronecker_smul, dq_par, smul_comm]
  · rw [dE_up, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, dq_fc, smul_kronecker, smul_comm]
  · rw [dE_dn, ← mul_kronecker_mul, ← mul_kronecker_mul, dq_fc, kronecker_smul, dq_par, smul_comm]

/-- The total parity. -/
theorem let1_par (x : Λ) (s : Spin) (b : Bool) : (par ⊗ₖ par) * let1 x s b = -(let1 x s b * (par ⊗ₖ par)) := by
  have h1 := eq_neg_of_add_eq_zero_left (par_fa x)
  have h2 := eq_neg_of_add_eq_zero_left (par_fc x)
  have n1 : ∀ A B : Matrix (Finset Λ) (Finset Λ) ℂ, (-A) ⊗ₖ B = -(A ⊗ₖ B) := fun A B => by ext i j; simp [kroneckerMap_apply]
  have n2 : ∀ A B : Matrix (Finset Λ) (Finset Λ) ℂ, A ⊗ₖ (-B) = -(A ⊗ₖ B) := fun A B => by ext i j; simp [kroneckerMap_apply]
  cases b <;> cases s <;> simp only [let1, if_true, if_false, Bool.false_eq_true]
  · rw [cE, ← mul_kronecker_mul, ← mul_kronecker_mul, h1, n1, Matrix.one_mul, Matrix.mul_one]
  · rw [cE, ← mul_kronecker_mul, ← mul_kronecker_mul, h1, n2]
  · rw [dE_up, ← mul_kronecker_mul, ← mul_kronecker_mul, h2, n1, Matrix.one_mul, Matrix.mul_one]
  · rw [dE_dn, ← mul_kronecker_mul, ← mul_kronecker_mul, h2, n2]

end Atomic

end NoHallState
