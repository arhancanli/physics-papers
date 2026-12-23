/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.Insulator

/-!
# The gap at fixed particle number on a finite graph

With one particle per site every eigenvalue other than the lowest one lies at least `U - 28.224 κ` above it, for the same `U ≥ 78 κ` as the charge gap (`gap_fixed`).
The argument is that of `ChargeGap`, applied to the part of an eigenvector away from the reference state, where `∑_z (m_z - 1)² ≥ 2`.
-/

namespace BoseHubbard.Mott
open Finset
open scoped ENNReal ComplexConjugate InnerProductSpace

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- A neutral configuration different from the vacuum has `∑ (m_z - 1)² ≥ 2`. -/
theorem two_le_lsq {m : Λ → ℕ} (hN : ∑ z, m z = Fintype.card Λ) (hm : m ≠ 1) : 2 ≤ lsq m := by
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hm
  by_contra h
  have h1 : lsq m = 1 := le_antisymm (by omega) (one_le_lsq hz)
  have h2 := add_sum_erase univ (fun z => sq (m z)) (mem_univ z)
  have h3 := one_le_sq hz
  have h4 : ∑ w ∈ univ.erase z, sq (m w) = 0 := by rw [lsq] at h1; omega
  have h5 : ∀ w ∈ univ.erase z, m w = 1 := fun w hw => by
    by_contra h6; have := (sum_eq_zero_iff.mp h4) w hw; have := one_le_sq h6; omega
  have h6 := add_sum_erase univ m (mem_univ z)
  rw [sum_congr rfl h5, sum_const, card_erase_of_mem (mem_univ z), smul_eq_mul, mul_one, hN, card_univ] at h6
  have : 0 < Fintype.card Λ := Fintype.card_pos_iff.mpr ⟨z⟩
  exact hz (show m z = 1 by omega)

variable {t : Λ → Λ → NNReal} {U : ℝ} {κ : NNReal} {v : Alg Λ}

/-- The eigenvalue equation is needed off the vacuum only. -/
theorem gap_neutral (hd : ∀ x, t x x = 0) (h1 : ∀ x, ∑ y, t x y ≤ κ) (h2 : ∀ y, ∑ x, t x y ≤ κ) (hU : 14112 / 1000 * (κ : ℝ) ≤ U / 2)
    (h : Bd (1 / 5 : NNReal) (fun m => ‖v m‖ₑ)) {φ : Alg Λ} (h0 : φ ≠ 0) (hvac : φ 1 = 0) (hN : Neu (Fintype.card Λ) φ)
    (hfin : S (fun m => (lsq m : ℝ≥0∞) * ‖φ m‖ₑ) ≠ ∞) {s : ℂ} (hpt : ∀ m, m ≠ 1 → Rm t v φ m = (eD U m - s) * φ m) :
    U - 28224 / 1000 * κ ≤ s.re := by
  by_contra hlt
  push Not at hlt
  have hne : ∀ m, φ m ≠ 0 → m ≠ 1 := fun m hm => by rintro rfl; exact hm hvac
  have hbig : ∀ m, φ m ≠ 0 → 14112 / 1000 * (κ : ℝ) * lsq m < ‖eD U m - s‖ := fun m hm => by
    have h3 : (2 : ℝ) ≤ lsq m := by exact_mod_cast two_le_lsq (hN m hm) (hne m hm)
    have h4 : (eD U m - s).re = U / 2 * lsq m - s.re := by rw [Complex.sub_re, eD, Complex.ofReal_re]
    have h5 := Complex.re_le_norm (eD U m - s)
    rw [h4] at h5
    nlinarith [mul_nonneg (sub_nonneg.mpr hU) (sub_nonneg.mpr h3)]
  have hle : ∀ m, ((14112 / 1000 * κ * lsq m : NNReal) : ℝ≥0∞) * ‖φ m‖ₑ ≤ ‖Rm t v φ m‖ₑ := fun m => by
    by_cases hm : φ m = 0
    · simp [hm]
    · rw [hpt m (hne m hm), enorm_mul, enorm_eq_nnnorm (eD U m - _)]
      gcongr
      rw [← NNReal.coe_le_coe]; push_cast; exact (hbig m hm).le
  obtain ⟨m, hm⟩ := Function.ne_iff.mp h0
  have hm' : φ m ≠ 0 := hm
  have hlt' : ((14112 / 1000 * κ * lsq m : NNReal) : ℝ≥0∞) * ‖φ m‖ₑ < ‖Rm t v φ m‖ₑ := by
    refine lt_of_le_of_ne (hle m) fun he => ?_
    rw [hpt m (hne m hm'), enorm_mul, enorm_eq_nnnorm (eD U m - _), enorm_eq_nnnorm (φ m), ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_inj,
      ← NNReal.coe_inj] at he
    push_cast at he
    exact absurd (mul_right_cancel₀ (norm_ne_zero_iff.mpr hm') he) (hbig m hm').ne
  refine absurd (Rm_bd hd h1 h2 h φ) (not_le.mpr (ENNReal.tsum_lt_tsum ?_ hle hlt'))
  have e : ∀ m, ((14112 / 1000 * κ * lsq m : NNReal) : ℝ≥0∞) * ‖φ m‖ₑ = ((14112 / 1000 * κ : NNReal) : ℝ≥0∞) * ((lsq m : ℝ≥0∞) * ‖φ m‖ₑ) := fun m => by
    push_cast; ring
  simp only [e]
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top hfin

section Model
variable {M : BH Λ} (hM : Unif M U κ)
include hM

/-- **Gap at fixed particle number**: with as many particles as sites and `U ≥ 78 κ`, every eigenvalue of `H` other than the lowest one lies at least
`U - 28.224 κ` above it. -/
theorem gap_fixed [Nonempty Λ] (hU : 78 * (κ : ℝ) ≤ U) (hU0 : 0 < U) {f : Fock Λ} (hf : f ∈ particles Λ (Fintype.card Λ)) (hf0 : f ≠ 0) {e : ℝ}
    (hE : M.H f = (e : ℂ) • f) (hne : e ≠ M.E (Fintype.card Λ)) : M.E (Fintype.card Λ) + (U - 28224 / 1000 * κ) ≤ e := by
  obtain ⟨v, A⟩ := ansatz hM hU hU0
  have hEV := energy hM A
  have hκ : (0 : ℝ) ≤ κ := κ.2
  -- every eigenstate is `e^v` up to a factor, or has a high energy
  have alt : ∀ {f : Fock Λ} {e : ℝ}, f ∈ particles Λ (Fintype.card Λ) → f ≠ 0 → M.H f = (e : ℂ) • f →
      e = -(F (tN M) v 1).re ∨ U - 28224 / 1000 * κ ≤ e + (F (tN M) v 1).re := fun {f e} hf hf0 hE => by
    obtain ⟨φ, -, hφN, h0, hfin, hE2⟩ := pull hM A hf hf0 hE
    rw [sub_self, mul_zero, sub_zero, conj_H A.hd A.hv A.hF, ← Alg.mul_smul'] at hE2
    have hE' : Alg.dg (eD U) φ - (F (tN M) v 1) • φ - Rm (tN M) v φ = (e : ℂ) • φ := by
      have := congrArg (fun w => IsNilpotent.exp (-v) * w) hE2
      simpa only [← mul_assoc, IsNilpotent.exp_neg_mul_exp_self ⟨_, Alg.nil A.hv⟩, one_mul] using this
    let ψ : Alg Λ := fun m => if m = 1 then 0 else φ m
    have hR : Rm (tN M) v φ = Rm (tN M) v ψ := by
      have h1 : φ = ψ + (φ 1) • (1 : Alg Λ) := by
        funext m; show φ m = ψ m + φ 1 * dl m
        by_cases hm : m = 1
        · subst hm; simp [ψ, dl]
        · simp [ψ, dl, hm]
      have h2 : ∀ x y, Alg.cj x y v ((φ 1) • (1 : Alg Λ)) = (φ 1) • Alg.cj x y v 1 := fun x y => by
        rw [Alg.cj, Alg.cj, Alg.mul_smul', map_smul, Alg.mul_smul']
      conv_lhs => rw [h1]
      simp only [Rm, Alg.cj_add, h2, mul_add, Alg.mul_smul', mul_one, add_sub_add_right_eq_sub]
    have hpt : ∀ m, m ≠ 1 → Rm (tN M) v ψ m = (eD U m - (e + F (tN M) v 1)) * ψ m := fun m hm => by
      have h3 : eD U m * φ m - F (tN M) v 1 * φ m - Rm (tN M) v φ m = e * φ m := congrFun hE' m
      rw [← hR, show ψ m = φ m from if_neg hm]
      linear_combination (-1 : ℂ) * h3
    by_cases hψ : ψ = 0
    · left
      have h1 : φ 1 ≠ 0 := fun h => h0 (funext fun m => by
        by_cases hm : m = 1
        · subst hm; exact h
        · have := congrFun hψ m; rwa [show ψ m = φ m from if_neg hm] at this)
      have h3 : eD U 1 * φ 1 - F (tN M) v 1 * φ 1 - Rm (tN M) v φ 1 = e * φ 1 := congrFun hE' 1
      have h4 : Rm (tN M) v φ 1 = 0 := by
        rw [hR, hψ]
        have : Rm (tN M) v (0 : Alg Λ) = 0 := by simp only [Rm, Alg.cj, mul_zero, map_zero, sub_self, smul_zero, sum_const_zero]
        rw [this]; rfl
      have h5 : eD U (1 : Λ → ℕ) = 0 := by simp [eD, lsq, sq]
      rw [h4, h5] at h3
      have h6 : (e : ℂ) = -(F (tN M) v 1) := mul_right_cancel₀ h1 (by linear_combination -h3)
      have := congrArg Complex.re h6
      simpa using this
    · right
      have h1 : ∀ m, ‖ψ m‖ₑ ≤ ‖φ m‖ₑ := fun m => by simp only [ψ]; split_ifs <;> simp
      have := gap_neutral A.hd A.ho A.hi (by linarith) A.hbd hψ (if_pos rfl) (fun m hm => hφN m fun h => hm (by simp only [ψ]; split_ifs; exacts [rfl, h]))
        (ne_top_of_le_ne_top hfin (S_mono fun m => by gcongr; exact h1 m)) hpt
      simpa using this
  have h1 : M.E (Fintype.card Λ) = -(F (tN M) v 1).re := by
    obtain ⟨g, hg, hg0, hgE⟩ := (M.E_least (Fintype.card Λ)).1
    rcases alt hg hg0 hgE with h | h
    · exact h
    · linarith
  rcases alt hf hf0 hE with h | h
  · exact absurd (h.trans h1.symm) hne
  · linarith
end Model
end BoseHubbard.Mott
