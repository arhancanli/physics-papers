/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Weight
import ZeroConductivity.Density

/-!
# Examples: the hypotheses can be met

* `threshold_15`, `gap_15`, `zero_at_15`: `U = 15 t` is above the threshold, there `2Δ = 3 t` exactly, and the conductivity is zero.
* `small_torus`: part (a) for a torus with 8 sites, `U = 15`, `β = 2π`, `p = 1`.
* `matsubara`: every frequency belongs to arbitrarily low temperatures.
* `ground_exists`, `two_sites`: ground states exist; for two sites joined by a bond, any hopping and any `U > 0`, the hypotheses of the
  selection rule hold.
-/

open Matrix Finset Filter Topology
open scoped ComplexOrder

namespace ZeroConductivity

/-- `U = 15 t` is above the threshold `6 (1 + √2) t = 14.48... t`. -/
theorem threshold_15 : 6 * (1 + √2) * (1 : ℝ) < 15 := by
  have : √2 < 1.5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- `U = 14.4 t` is below it. -/
theorem below_144 : ¬ 6 * (1 + √2) * (1 : ℝ) < 14.4 := by
  have : 1.41 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- `2Δ = 3 t` at `U = 15 t`. -/
theorem gap_15 : 2 * Dl 15 (3 * 1) = 3 := by
  rw [Dl, show ((15 : ℝ) / 2 - 3 * 1) ^ 2 - 2 * (3 * 1) ^ 2 = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- The conductivity at `U = 15 t`, in units of `e²`. -/
theorem zero_at_15 : ∀ ε > 0, ∃ p0 > 0, ∀ p, 0 < p → p < p0 → ∃ β0, ∀ β ≥ β0, β ∈ Mats p → ∃ L0, ∀ L ≥ L0, ∀ [NeZero L], ∀ l m,
    ‖sigma L 1 1 15 β p l m‖ ≤ ε := conductivity_eps 1 one_pos threshold_15

/-- Part (a) for the torus with 8 sites. -/
theorem small_torus (l m : Fin 2) : ‖sigma 2 1 1 15 (2 * Real.pi) 1 l m‖ ≤ 1 ^ 2 / (1 - Real.exp (-Dl 15 (3 * 1 * Real.exp 0) * (2 * Real.pi))) ^ 2
      * (8 * √3 * (1 ^ 2 * Cw 15 (3 * 1) ^ 2 / Dl 15 (3 * 1) ^ 3) * 1
        + 24 * √3 * (1 ^ 2 * Cw 15 (3 * 1 * Real.exp 0) ^ 2 / Dl 15 (3 * 1 * Real.exp 0)) * ((2 : ℕ) * Real.exp (-(2 * 0 * ((2 : ℕ) - 1))) / 1)) :=
  sigma_bound (L := 2) le_rfl one_pos le_rfl (by positivity) one_pos ⟨1, by push_cast; ring⟩
    (by have := threshold_15; rw [Real.exp_zero]; linarith) l m

/-- Arbitrarily large inverse temperatures belong to the frequency `p`. -/
theorem matsubara {p : ℝ} (hp : 0 < p) (b : ℝ) : ∃ β ≥ b, β ∈ Mats p := by
  obtain ⟨j, hj⟩ := exists_nat_ge (b * p / (2 * Real.pi))
  refine ⟨2 * Real.pi * j / p, ?_, ⟨j, by push_cast; field_simp⟩⟩
  rw [ge_iff_le, le_div_iff₀ hp]
  rw [div_le_iff₀ (by positivity)] at hj
  linarith

section Rule
variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-- **Ground states exist**: if there is a vector with `N` electrons, the lowest energy with `N` electrons belongs to an eigenvector. -/
theorem ground_exists (A : Finset Λ) (t : Λ → Λ → ℝ) (U : Λ → ℝ) {N : ℕ} {w : Conf Λ → ℂ} (h0 : w ≠ 0) (hw : Ntot *ᵥ w = (N : ℂ) • w) :
    ∃ Ω, IsState (hubbard A t U) N (lowest (hubbard A t U) N) Ω := by
  have fin : Set.Finite {E : ℝ | ∃ ψ, IsState (hubbard A t U) N E ψ} := by
    have h1 : Set.Finite {μ : ℂ | Module.End.HasEigenvalue (Matrix.toLin' (hubbard A t U)) μ} := Module.End.finite_hasEigenvalue _
    refine (h1.preimage Complex.ofReal_injective.injOn).subset fun E hE => ?_
    obtain ⟨ψ, h2, _, h3⟩ := hE
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := ψ)
      ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply]; exact h3), h2⟩
  have ne : Set.Nonempty {E : ℝ | ∃ ψ, IsState (hubbard A t U) N E ψ} := by
    by_contra hc
    have hc' : ∀ E ψ, ¬ IsState (hubbard A t U) N E ψ := fun E ψ h => hc ⟨E, ψ, h⟩
    have hp : 0 < (star w ⬝ᵥ w).re := by
      have h1 : 0 < star w ⬝ᵥ w := dotProduct_star_self_pos_iff.2 h0
      exact (Complex.pos_iff.1 h1).1
    have h2 := sector_bound (hubbard A t U) Ntot (hubbard_herm A t U) (sub_eq_zero.1 (Ntot_hubbard A t U)) (N : ℂ)
      (((star w ⬝ᵥ (hubbard A t U *ᵥ w)).re + 1) / (star w ⬝ᵥ w).re) (fun ψ E a b c => absurd ⟨a, b, c⟩ (hc' E ψ)) w hw
    rw [div_mul_cancel₀ _ hp.ne'] at h2
    linarith
  exact ne.csInf_mem fin

theorem num_vec (z : Λ) (S : Conf Λ) : (num cE dE z - 1) *ᵥ (Pi.single S 1 : Conf Λ → ℂ) = ((qc S z : ℤ) : ℂ) • Pi.single S 1 := by
  rw [num_diag]
  ext T
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases h : T = S
  · subst h; rfl
  · simp [Pi.single_eq_of_ne h]

theorem Ntot_vec (S : Conf Λ) (φ : Conf Λ → ℂ) : (Ntot *ᵥ φ) S = (∑ z, (((qc S z : ℤ) : ℂ) + 1)) * φ S := by
  have h : (Ntot : Matrix (Conf Λ) (Conf Λ) ℂ) = diagonal fun S : Conf Λ => ∑ z, (((qc S z : ℤ) : ℂ) + 1) := by
    have h1 : ∀ z : Λ, (num cE dE z : Matrix (Conf Λ) (Conf Λ) ℂ) = diagonal fun S : Conf Λ => ((qc S z : ℤ) : ℂ) + 1 := fun z => by
      rw [← sub_add_cancel (num cE dE z) 1, num_diag, ← diagonal_one, diagonal_add]
    ext S T
    rw [Ntot, Matrix.sum_apply]
    simp only [h1, diagonal_apply]
    split_ifs <;> simp
  rw [h, mulVec_diagonal]

/-- A hop into an occupied site gives zero. -/
theorem hop_vec {x y : Λ} (hxy : x ≠ y) {S : Conf Λ} (h1 : x ∈ S.1) (h2 : x ∈ S.2 ∨ S.2 = ∅) :
    hop cE dE x y *ᵥ (Pi.single S 1 : Conf Λ → ℂ) = 0 := by
  ext T
  rw [mulVec_single_one, Pi.zero_apply, col_apply]
  by_contra h
  obtain ⟨s, hs⟩ := hop_ne h
  have key : ∀ P R : Finset Λ, mv x y P R → x ∈ R → False := fun P R hm hx => by
    have h3 : x ∈ R.erase y := mem_erase.2 ⟨hxy, hx⟩
    rw [← hm.2.2] at h3
    exact notMem_erase x P h3
  cases s with
  | up => exact key _ _ hs.1 h1
  | dn =>
    rcases h2 with h2 | h2
    · exact key _ _ hs.2 h2
    · have h4 : y ∈ S.2 := hs.2.2.1
      rw [h2] at h4; exact notMem_empty _ h4
end Rule

/-- Two sites joined by a bond with the hopping `s`, and the repulsion `u` on both. -/
noncomputable abbrev H2 (s u : ℝ) : Matrix (Conf (Fin 2)) (Conf (Fin 2)) ℂ := hubbard {0} (fun _ _ => s) (fun _ => u)

theorem H2_vec (s u : ℝ) {S : Conf (Fin 2)} (h1 : S.1 = univ) (h2 : S.2 = univ ∨ S.2 = ∅) :
    H2 s u *ᵥ (Pi.single S 1) = (∑ z, ((u / 2 : ℝ) : ℂ) * (((qc S z : ℤ) : ℂ) * ((qc S z : ℤ) : ℂ))) • (Pi.single S 1 : Conf (Fin 2) → ℂ) := by
  have hb : ∀ x y : Fin 2, x ≠ y → bondD cE dE x y *ᵥ (Pi.single S 1 : Conf (Fin 2) → ℂ) = 0 := fun x y hxy => by
    have hx : ∀ z : Fin 2, z ∈ S.1 := fun z => by rw [h1]; exact mem_univ z
    have hx' : ∀ z : Fin 2, z ∈ S.2 ∨ S.2 = ∅ := fun z => h2.imp (fun h => by rw [h]; exact mem_univ z) id
    rw [bondD, add_mulVec, hop_vec hxy (hx x) (hx' x), hop_vec (Ne.symm hxy) (hx y) (hx' y), add_zero]
  rw [H2, hubbard, sub_mulVec, sum_mulVec, sum_mulVec, sum_smul, sub_eq_self.2]
  · refine sum_congr rfl fun z _ => ?_
    rw [smul_mulVec, ← mulVec_mulVec, num_vec, mulVec_smul, num_vec, smul_smul, smul_smul, mul_assoc]
  · refine sum_eq_zero fun x hx => ?_
    rw [sum_mulVec]
    refine sum_eq_zero fun y hy => ?_
    rw [smul_mulVec, hb x y (fun e => by subst e; exact (mem_compl.1 hy) hx), smul_zero]

/-- **The hypotheses of the selection rule hold for two sites**, for every hopping and every `u > 0`. -/
theorem two_sites (s : ℝ) {u : ℝ} (hu : 0 < u) :
    (∃ Ω, IsState (H2 s u) (Fintype.card (Fin 2)) (lowest (H2 s u) (Fintype.card (Fin 2))) Ω) ∧
      lowest (H2 s u) (Fintype.card (Fin 2)) < lowest (H2 s u) (Fintype.card (Fin 2) + 2) := by
  rw [Fintype.card_fin]
  have ne : ∀ S : Conf (Fin 2), (Pi.single S 1 : Conf (Fin 2) → ℂ) ≠ 0 := fun S h => by simpa using congrFun h S
  have nt : ∀ S : Conf (Fin 2), Ntot *ᵥ (Pi.single S 1 : Conf (Fin 2) → ℂ) = (∑ z, (((qc S z : ℤ) : ℂ) + 1)) • Pi.single S 1 := fun S => by
    ext T
    rw [Ntot_vec, Pi.smul_apply, smul_eq_mul]
    by_cases h : T = S
    · subst h; rfl
    · simp [Pi.single_eq_of_ne h]
  have a1 : IsState (H2 s u) 2 0 (Pi.single (univ, ∅) 1) := by
    refine ⟨ne _, ?_, ?_⟩
    · rw [nt]; congr 1; simp [qc]
    · rw [H2_vec s u rfl (Or.inr rfl)]; simp [qc]
  have a2 : IsState (H2 s u) 4 u (Pi.single (univ, univ) 1) := by
    refine ⟨ne _, ?_, ?_⟩
    · rw [nt]; congr 1; simp [qc] <;> norm_num
    · rw [H2_vec s u rfl (Or.inl rfl)]; congr 1; rw [Fin.sum_univ_two]; simp [qc] <;> ring
  have a3 : u ≤ lowest (H2 s u) 4 := by
    refine le_csInf ⟨u, _, a2⟩ ?_
    rintro E ⟨φ, h0, h1, h2⟩
    have full : ∀ S : Conf (Fin 2), φ S ≠ 0 → S = (univ, univ) := fun S hS => by
      have h3 := congrFun h1 S
      rw [Ntot_vec, Pi.smul_apply, smul_eq_mul] at h3
      have h4 := mul_right_cancel₀ hS h3
      have h5 : ∑ z, (qc S z + 1) = 4 := by exact_mod_cast h4
      have m : ∀ z : Fin 2, qc S z + 1 ≤ 2 ∧ (qc S z + 1 = 2 → z ∈ S.1 ∧ z ∈ S.2) := fun z => by
        unfold qc; split_ifs with a b b <;> simp [a, b]
      rw [Fin.sum_univ_two] at h5
      have m0 := (m 0).2 (by linarith [(m 0).1, (m 1).1])
      have m1 := (m 1).2 (by linarith [(m 0).1, (m 1).1])
      refine Prod.ext (eq_univ_iff_forall.2 fun z => ?_) (eq_univ_iff_forall.2 fun z => ?_) <;> fin_cases z
      exacts [m0.1, m1.1, m0.2, m1.2]
    obtain ⟨S, hS⟩ := Function.ne_iff.1 h0
    have hS' := full S hS
    subst hS'
    have h6 : star (Pi.single (univ, univ) 1 : Conf (Fin 2) → ℂ) ⬝ᵥ (H2 s u *ᵥ φ) = star (H2 s u *ᵥ Pi.single (univ, univ) 1) ⬝ᵥ φ := by
      rw [ip_adj, (hubbard_herm _ _ _).eq]
    have hst : star (Pi.single (univ, univ) 1 : Conf (Fin 2) → ℂ) = Pi.single (univ, univ) 1 := by
      ext T; rw [Pi.star_apply]; by_cases h : T = (univ, univ)
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    rw [h2, a2.2.2, star_smul, hst, dotProduct_smul, smul_dotProduct, single_one_dotProduct, smul_eq_mul, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal] at h6
    exact le_of_eq (by exact_mod_cast (mul_right_cancel₀ hS h6).symm)
  exact ⟨ground_exists _ _ _ a1.1 a1.2.1, (lowest_le a1).trans_lt (hu.trans_le a3)⟩

/-- The selection rule for two sites: a ground state with two electrons, and what the current does to it. -/
theorem two_sites_rule (s : ℝ) {u : ℝ} (hu : 0 < u) : ∃ Ω, IsState (H2 s u) 2 (lowest (H2 s u) 2) Ω ∧
    ∀ (E : ℝ) (φ : Conf (Fin 2) → ℂ), IsState (H2 s u) 2 E φ → E < lowest (H2 s u) 4 → star φ ⬝ᵥ (cur cE dE 0 1 *ᵥ Ω) = 0 := by
  obtain ⟨⟨Ω, h1⟩, h2⟩ := two_sites s hu
  have h5 := fun E φ => (selection_rule h1 h2).2.1 (fun _ _ => 1) 0 E φ
  rw [Fintype.card_fin] at h1 h5
  refine ⟨Ω, h1, fun E φ h3 h4 => ?_⟩
  have h7 := h5 E φ h3 h4
  have e : obs ({0} : Finset (Fin 2)) (fun _ _ => 1) 0 = cur cE dE 0 1 := by
    have h6 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
    rw [obs, h6, sum_singleton, sum_singleton]; simp
  rwa [e] at h7

end ZeroConductivity
