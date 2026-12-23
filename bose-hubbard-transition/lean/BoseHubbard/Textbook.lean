/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.Condensate

/-!
# The objects in the theorem are the textbook objects

This file is for the reader and is not used in the proof. `fock_space`: the operators `cF x` and `dF x` satisfy the canonical commutation relations, `dF x`
is the adjoint of `cF x`, there is a normalised state without particles that every `cF x` maps to zero, and the creation operators generate the whole
space from it. These properties determine the Fock space up to a unitary map. `mem_particles_iff`: `particles N` is the eigenspace of `∑_x a_x^* a_x`
for the eigenvalue `N`. `ev_spec`: `ev j` is the `j`-th unit vector.
-/

namespace BoseHubbard
open Finset
open scoped ComplexConjugate InnerProductSpace

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A polynomial read as a state. -/
def toF (p : MvPolynomial ι ℂ) : Fock ι := p
/-- The empty state (no particles): the constant polynomial 1. -/
noncomputable def empt (ι : Type*) : Fock ι := toF 1

theorem co_empt (m : ι →₀ ℕ) : co m (empt ι) = if 0 = m then 1 else 0 := MvPolynomial.coeff_one m

/-- `ψ` has `N` particles if and only if `∑_x a_x^* a_x ψ = N ψ`. -/
theorem mem_particles_iff (N : ℕ) (f : Fock ι) : f ∈ particles ι N ↔ (∑ x, dF x * cF x : Module.End ℂ (Fock ι)) f = (N : ℂ) • f := by
  have h : ∀ m, co m ((∑ x, dF x * cF x : Module.End ℂ (Fock ι)) f) = ((∑ i, m i : ℕ) : ℂ) * co m f := fun m => by
    rw [LinearMap.sum_apply, map_sum, Nat.cast_sum, sum_mul]
    exact sum_congr rfl fun i _ => co_n i m f
  constructor
  · intro hf
    refine ext_co fun m => ?_
    rw [h, map_smul, smul_eq_mul]
    by_cases hm : ∑ i, m i = N
    · rw [hm]
    · rw [show co m f = 0 from hf m hm, mul_zero, mul_zero]
  · intro hf m hm
    have h1 := h m
    rw [hf, map_smul, smul_eq_mul] at h1
    by_contra h0
    exact hm (by exact_mod_cast (mul_right_cancel₀ h0 h1).symm)

/-- **The Fock space**: canonical commutation relations, `a_x^*` is the adjoint of `a_x`, a normalised vacuum killed by every `a_x`, and
every state is a polynomial of creation operators applied to the vacuum. -/
theorem fock_space :
    (∀ x y, cF x * dF y - dF y * cF x = if x = y then (1 : Module.End ℂ (Fock ι)) else 0)
    ∧ (∀ x y, cF x * cF y = (cF y * cF x : Module.End ℂ (Fock ι)))
    ∧ (∀ x (f g : Fock ι), ⟪cF x f, g⟫_ℂ = ⟪f, dF x g⟫_ℂ)
    ∧ (∀ x, cF x (empt ι) = 0) ∧ ‖empt ι‖ = 1
    ∧ ∀ S : Submodule ℂ (Fock ι), empt ι ∈ S → (∀ x, ∀ f ∈ S, dF x f ∈ S) → S = ⊤ := by
  refine ⟨fun x y => by rw [fock_ccr.cd]; abel, fock_ccr.cc, adj_c, fun x => ?_, ?_, fun S h0 hS => ?_⟩
  · refine ext_co fun m => ?_
    rw [co_c, co_empt, if_neg, mul_zero, map_zero]
    intro h
    have := DFunLike.congr_fun h x
    simp at this
  · have h := normsq_eq (empt ι) (s := {0}) fun m hm => by
      rw [co_empt, if_neg]; exact fun h => hm (mem_singleton.mpr h.symm)
    rw [sum_singleton, co_empt, if_pos rfl] at h
    have h2 : ‖empt ι‖ ^ 2 = 1 := by rw [h]; simp [wt]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  · refine (Submodule.eq_top_iff').mpr fun f => ?_
    refine MvPolynomial.induction_on (motive := fun p => toF p ∈ S) f (fun a => ?_) (fun p q hp hq => S.add_mem hp hq)
      (fun p n hp => ?_)
    · have h1 : toF (MvPolynomial.C a) = a • empt ι := by
        refine ext_co fun m => ?_
        rw [map_smul, co_empt, smul_eq_mul]
        refine (MvPolynomial.coeff_C m a).trans ?_
        split_ifs <;> simp
      rw [h1]; exact S.smul_mem a h0
    · have h1 : dF n (toF p) = toF (p * MvPolynomial.X n) := mul_comm (MvPolynomial.X n) p
      exact Eq.mp (congrArg (fun g => g ∈ S) h1) (hS n _ hp)
end

/-- The hopping term of `Hbh` runs over the `3 L³` bonds `x, x + e_j`: `e_j` is the unit vector `(0,..,1,..,0)`. -/
theorem ev_spec {L : ℕ} (j k : Fin 3) : (ev j : Tor 3 L) k = if k = j then 1 else 0 := by rw [ev, Pi.single_apply]
end BoseHubbard
