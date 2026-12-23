import Mathlib
import Laws.Odd

/-!
# Law 2: every excitation at a fixed number of particles costs more than the charge gap

`ψ ⊗ φ - φ ⊗ ψ` lies in the odd sector and has the same number of particles in both copies.
-/

namespace BoseHubbard
open Finset Sum
open scoped ComplexConjugate InnerProductSpace

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (M : BH Λ)

/-- **Law 2** in the notation of the library. -/
theorem BH.law2 [Nonempty Λ] (hu : ∃ x, 0 < M.u x) {K : ℕ} {φ : Fock Λ} (hφ : φ ∈ particles Λ (K + 1)) (h0 : φ ≠ 0) {e : ℝ}
    (hE : M.H φ = (e : ℂ) • φ) (hne : e ≠ M.E (K + 1)) : M.E (K + 2) + M.E K - 2 * M.E (K + 1) < e - M.E (K + 1) := by
  obtain ⟨x0, hx0⟩ := hu
  obtain ⟨ψ, hψ, hψ0, hψe⟩ := (M.E_least (K + 1)).1
  -- different eigenvalues, orthogonal eigenvectors
  have ho : ⟪ψ, φ⟫_ℂ = 0 := by
    have h1 := (M.inv (K + 1)).sym ψ φ
    rw [hψe, hE, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
    have h2 : ((M.E (K + 1) : ℂ) - e) * ⟪ψ, φ⟫_ℂ = 0 := by linear_combination h1
    refine (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr ?_)
    exact_mod_cast hne.symm
  set F := tens ψ φ - tens φ ψ with hF
  have hF0 : F ≠ 0 := by
    intro h
    have h1 : ⟪tens ψ φ, F⟫_ℂ = ⟪ψ, ψ⟫_ℂ * ⟪φ, φ⟫_ℂ := by
      rw [hF, inner_sub_right, tens_inner, tens_inner, ho]; ring
    rw [h, inner_zero_right] at h1
    rcases mul_eq_zero.mp h1.symm with h2 | h2
    · exact hψ0 (inner_self_eq_zero.mp h2)
    · exact h0 (inner_self_eq_zero.mp h2)
  have hbi : F ∈ sec (bi (K + 1) (K + 1)) := (sec _).sub_mem (tens_mem hψ hφ) (tens_mem hφ hψ)
  have hsw : sw F = -F := by rw [hF, map_sub, sw_tens, sw_tens, neg_sub]
  have hS : rot F ∈ sec (So (K + 1)) := fun m hm => by
    by_cases h1 : Even (nR m)
    · exact rot_odd hsw m h1
    · exact rot_T2 (bi_T2 hbi) m fun h2 => hm ⟨h2, Nat.not_even_iff_odd.mp h1⟩
  have hKF : M.K F = ((M.E (K + 1) + e : ℝ) : ℂ) • F := by
    rw [hF, map_sub, M.K_tens, M.K_tens, hψe, hE]
    simp only [tens, map_smul, LinearMap.smul_apply]
    push_cast
    module
  have hKG : M.Kz (fun _ _ => 1) (rot F) = ((M.E (K + 1) + e : ℝ) : ℂ) • rot F := by rw [← M.rot_K, hKF, map_smul]
  have hD : Num sD F = 0 := by
    have : F ∈ sec {m | ch (sD : Λ ⊕ Λ → ℤ) m = 0} := fun m hm => hbi m fun h => hm (by
      rw [Set.mem_setOf_eq, sD, ch_elim, h.1, h.2]; ring)
    rw [mem_iff_Num.mp this]; simp
  by_contra hcon
  have hle : M.E (K + 1) + e ≤ M.E (K + 2) + M.E K := by linarith [not_lt.mp hcon]
  have h1 := M.odd_main hx0 K (rot F) hS (by rw [en_eig hKG]; exact mul_le_mul_of_nonneg_right hle (sq_nonneg _))
  rw [← rot_D, hD, map_zero, map_zero] at h1
  exact hF0 (rot_inj ((smul_eq_zero.mp h1.symm).resolve_left (by norm_num)))

end BoseHubbard
