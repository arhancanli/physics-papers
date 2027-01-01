/-
Copyright (c) 2027 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BPMain

/-!
# The energies are eigenvalues

The electron numbers of both layers commute with the Hamiltonian (`Ham_number`), so the minimum `energy p N₁ N₂` is the lowest eigenvalue
of `Ham p` among the states with `N₁` and `N₂` electrons (`energy_eigenvalue`).
-/

open Matrix Finset
open scoped ComplexConjugate Kronecker

namespace Bilayer
open NoChargedOrder

section variation
variable {n : Type} [Fintype n]

theorem star_dot_self (φ : n → ℂ) : star φ ⬝ᵥ φ = ((∑ i, ‖φ i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

theorem quad_smul_vec (H : Matrix n n ℂ) (t : ℝ) (φ : n → ℂ) : quad H ((t : ℂ) • φ) = t ^ 2 * quad H φ := by
  have h : star ((t : ℂ) • φ) = (t : ℂ) • star φ := by rw [star_smul, Complex.star_def, Complex.conj_ofReal]
  rw [quad, h, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    quad]
  ring

variable [DecidableEq n]

/-- A minimiser of `<ψ, H ψ>` in an invariant linear set of states is an eigenvector. -/
theorem eigen_of_min {H : Matrix n n ℂ} (hH : Hᴴ = H) (V : Set (n → ℂ)) (hadd : ∀ φ ∈ V, ∀ χ ∈ V, φ + χ ∈ V)
    (hsmul : ∀ (c : ℂ), ∀ φ ∈ V, c • φ ∈ V) (hinv : ∀ φ ∈ V, H *ᵥ φ ∈ V) (e : ℝ)
    (hmin : ∀ φ ∈ V, star φ ⬝ᵥ φ = 1 → e ≤ quad H φ) {ψ : n → ℂ} (hψ : ψ ∈ V) (h1 : star ψ ⬝ᵥ ψ = 1) (he : quad H ψ = e) :
    H *ᵥ ψ = (e : ℂ) • ψ := by
  have key : ∀ φ ∈ V, e * ∑ i, ‖φ i‖ ^ 2 ≤ quad H φ := by
    intro φ hφ
    set s := ∑ i, ‖φ i‖ ^ 2 with hs
    have s0 : 0 ≤ s := sum_nonneg fun i _ => by positivity
    rcases s0.eq_or_lt with h0 | h0
    · have : φ = 0 := by
        funext i
        have := (sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp (hs.symm.trans h0.symm) i (mem_univ i)
        simpa using this
      rw [← h0, this]; simp [quad]
    · have a := hmin (((Real.sqrt s)⁻¹ : ℝ) • φ : n → ℂ) (by
        have := hsmul (((Real.sqrt s)⁻¹ : ℝ) : ℂ) φ hφ
        simpa only [Complex.coe_smul] using this) (by
        rw [star_dot_self]
        have : ∀ i, ‖(((Real.sqrt s)⁻¹ : ℝ) • φ : n → ℂ) i‖ ^ 2 = s⁻¹ * ‖φ i‖ ^ 2 := fun i => by
          rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt s0]
        rw [sum_congr rfl fun i _ => this i, ← mul_sum, ← hs, inv_mul_cancel₀ h0.ne', Complex.ofReal_one])
      have b : quad H (((Real.sqrt s)⁻¹ : ℝ) • φ : n → ℂ) = s⁻¹ * quad H φ := by
        have := quad_smul_vec H (Real.sqrt s)⁻¹ φ
        rw [inv_pow, Real.sq_sqrt s0] at this
        simpa only [Complex.coe_smul] using this
      rw [b, inv_mul_eq_div, le_div_iff₀ h0] at a
      exact a
  set A : Matrix n n ℂ := H - (e : ℂ) • 1 with hA
  have Astar : Aᴴ = A := by
    rw [hA, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hH, Complex.star_def, Complex.conj_ofReal]
  have Avec : ∀ φ : n → ℂ, A *ᵥ φ = H *ᵥ φ + (-(e : ℂ)) • φ := fun φ => by
    rw [hA, sub_mulVec, smul_mulVec, one_mulVec, neg_smul, sub_eq_add_neg]
  have Aquad : ∀ φ : n → ℂ, quad A φ = quad H φ - e * ∑ i, ‖φ i‖ ^ 2 := fun φ => by
    rw [quad, Avec, dotProduct_add, dotProduct_smul, star_dot_self, quad, Complex.add_re, smul_eq_mul, ← Complex.ofReal_neg,
      Complex.re_ofReal_mul, Complex.ofReal_re]
    ring
  set r := A *ᵥ ψ with hr
  have rV : r ∈ V := by rw [hr, Avec]; exact hadd _ (hinv ψ hψ) _ (hsmul _ ψ hψ)
  have h2 : star ψ ⬝ᵥ (A *ᵥ r) = star r ⬝ᵥ r := by
    rw [dotProduct_mulVec, hr, star_mulVec, Astar]
  have hq0 : quad A ψ = 0 := by
    have := star_dot_self ψ
    rw [h1] at this
    have h3 : ∑ i, ‖ψ i‖ ^ 2 = 1 := by exact_mod_cast this.symm
    rw [Aquad, he, h3]; ring
  have expand : ∀ t : ℝ, quad A (ψ + (t : ℂ) • r) = quad A r * (t * t) + (2 * ∑ i, ‖r i‖ ^ 2) * t + 0 := by
    intro t
    have h : star ((t : ℂ) • r) = (t : ℂ) • star r := by rw [star_smul, Complex.star_def, Complex.conj_ofReal]
    have hz : (star ψ ⬝ᵥ r).re = 0 := hq0
    rw [quad, mulVec_add, mulVec_smul, star_add, h, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, h2, ← hr, star_dot_self]
    simp only [smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, hz, Complex.ofReal_re, quad]
    ring
  have disc := discrim_le_zero (a := quad A r) (b := 2 * ∑ i, ‖r i‖ ^ 2) (c := 0) fun t => by
    rw [← expand t, Aquad]
    linarith [key (ψ + (t : ℂ) • r) (hadd _ hψ _ (hsmul _ r rV))]
  have r0 : ∑ i, ‖r i‖ ^ 2 = 0 := by
    rw [discrim] at disc
    have : (∑ i, ‖r i‖ ^ 2) ^ 2 ≤ 0 := by nlinarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg _))
  have hz : r = 0 := by
    funext i
    have := (sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp r0 i (mem_univ i)
    simpa using this
  rw [hr, Avec, neg_smul, add_neg_eq_zero] at hz
  exact hz

end variation

section commute
variable {Λ n : Type} [Fintype Λ] [Fintype n] {K : Matrix n n ℂ} {B : Bil Λ n}

omit [Fintype Λ] in
theorem comm_dens (hB : ∀ x s y t, Commute K (B x s y t)) (x : Λ) : Commute K (dens B x) :=
  Commute.sum_right _ _ _ fun _ _ => hB _ _ _ _
omit [Fintype Λ] in
theorem comm_spin (hB : ∀ x s y t, Commute K (B x s y t)) (a : Fin 3) (x : Λ) : Commute K (spin B a x) :=
  (Commute.sum_right _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ => (hB _ _ _ _).smul_right _).smul_right _
theorem comm_layerHam (hB : ∀ x s y t, Commute K (B x s y t)) (p : Params Λ) : Commute K (layerHam p B) :=
  (((Commute.sum_right _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
      (Commute.sum_right _ _ _ fun _ _ => hB _ _ _ _).smul_right _).add_right
    (Commute.sum_right _ _ _ fun _ _ => ((hB _ _ _ _).mul_right (hB _ _ _ _)).smul_right _)).add_right
    (Commute.sum_right _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
      (Commute.sum_right _ _ _ fun _ _ => (comm_spin hB _ _).mul_right (comm_spin hB _ _)).smul_right _)).add_right
    (Commute.sum_right _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
      ((comm_dens hB _).mul_right (comm_dens hB _)).smul_right _)

end commute

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

omit [Fintype Λ] in
theorem cE_card {x : Λ} {s : Spin} {p q : Conf Λ} (h : cE x s p q ≠ 0) :
    q.1.card + q.2.card = p.1.card + p.2.card + 1 := by
  cases s
  · rw [cE, kroneckerMap_apply] at h
    have a := fa_card (left_ne_zero_of_mul h)
    have b : p.2 = q.2 := by by_contra e; exact right_ne_zero_of_mul h (one_apply_ne e)
    rw [a, b]; omega
  · rw [cE, kroneckerMap_apply] at h
    have a := fa_card (right_ne_zero_of_mul h)
    have b : p.1 = q.1 := by by_contra e; exact left_ne_zero_of_mul h (diagonal_apply_ne _ e)
    rw [a, b]; omega

theorem num_cE (x : Λ) (s : Spin) : num * cE x s + cE x s = cE x s * num := by
  rw [num_diag]; ext p q
  rw [Matrix.add_apply, diagonal_mul, mul_diagonal]
  by_cases h : cE x s p q = 0
  · rw [h]; simp
  · rw [cE_card h]; push_cast; ring

theorem num_star : (num : Matrix (Conf Λ) (Conf Λ) ℂ)ᴴ = num := by rw [num, conjTranspose_sum]; simp only [dens_star]

theorem num_bil (x : Λ) (s : Spin) (y : Λ) (t : Spin) : Commute num (bil cE x s y t) := by
  have h := congrArg conjTranspose (num_cE x s)
  rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, num_star] at h
  change num * ((cE x s)ᴴ * cE y t) = (cE x s)ᴴ * cE y t * num
  rw [← mul_assoc, ← h, add_mul, mul_assoc, mul_assoc, ← num_cE, mul_add]

/-- **The electron numbers of both layers are conserved.** -/
theorem Ham_number (p : Params Λ) (l : Layer) : Commute (number l) (Ham p) := by
  have hl := comm_layerHam (num_bil (Λ := Λ)) p
  have ho : ∀ i, Commute num (cOp (Λ := Λ) i) := by
    rintro ⟨x, _ | a⟩
    · exact comm_dens num_bil x
    · exact comm_spin num_bil a x
  have lr : ∀ a b : Matrix (Conf Λ) (Conf Λ) ℂ, Commute (kl a) (kr b) := fun a b => by
    change kl a * kr b = kr b * kl a
    rw [kl_mul_kr, kl_apply, kr_apply, ← mul_kronecker_mul, one_mul, mul_one]
  have e : Ham p = kl (layerHam p (bil cE)) + kr (layerHam p (bil cE)) + ∑ i, (cConst p i : ℂ) • (kl (cOp i) * kr (cOp i)) := by
    rw [Ham_eq, H2]; simp only [kl_mul_kr]; rfl
  rw [e]
  cases l
  · rw [show (number .one : Matrix (Conf Λ × Conf Λ) _ ℂ) = kl num from number_one]
    exact ((hl.map kl).add_right (lr _ _)).add_right
      (Commute.sum_right _ _ _ fun i _ => (((ho i).map kl).mul_right (lr _ _)).smul_right _)
  · rw [show (number .two : Matrix (Conf Λ × Conf Λ) _ ℂ) = kr num from number_two]
    exact ((lr _ _).symm.add_right (hl.map kr)).add_right
      (Commute.sum_right _ _ _ fun i _ => ((lr _ _).symm.mul_right ((ho i).map kr)).smul_right _)

/-- **`energy p N₁ N₂` is the lowest eigenvalue of the Hamiltonian** among the states with `N₁` and `N₂` electrons. -/
theorem energy_eigenvalue {p : Params Λ} (hp : p.Good) {N₁ N₂ : ℕ} (h₁ : N₁ ≤ 2 * Fintype.card Λ) (h₂ : N₂ ≤ 2 * Fintype.card Λ) :
    (∃ ψ ∈ Sector Λ N₁ N₂, Ham p *ᵥ ψ = (energy p N₁ N₂ : ℂ) • ψ) ∧
      ∀ (e : ℝ), ∀ ψ ∈ Sector Λ N₁ N₂, Ham p *ᵥ ψ = (e : ℂ) • ψ → energy p N₁ N₂ ≤ e := by
  obtain ⟨⟨ψ, hψ, he⟩, hmin⟩ := energy_attained hp h₁ h₂
  have inv : ∀ (l : Layer) (N : ℕ) (φ : Conf Λ × Conf Λ → ℂ), number l *ᵥ φ = (N : ℂ) • φ →
      number l *ᵥ (Ham p *ᵥ φ) = (N : ℂ) • (Ham p *ᵥ φ) := fun l N φ h => by
    rw [mulVec_mulVec, (Ham_number p l).eq, ← mulVec_mulVec, h, mulVec_smul]
  refine ⟨⟨ψ, hψ, ?_⟩, fun e φ hφ h => ?_⟩
  · refine eigen_of_min (Ham_isHermitian hp) {φ | number .one *ᵥ φ = (N₁ : ℂ) • φ ∧ number .two *ᵥ φ = (N₂ : ℂ) • φ} ?_ ?_ ?_ _ ?_
      (show ψ ∈ _ from ⟨hψ.1, hψ.2.1⟩) hψ.2.2 he
    · rintro φ ⟨a, b⟩ χ ⟨c, d⟩
      exact ⟨by rw [mulVec_add, a, c, smul_add], by rw [mulVec_add, b, d, smul_add]⟩
    · rintro c φ ⟨a, b⟩
      exact ⟨by rw [mulVec_smul, a, smul_comm], by rw [mulVec_smul, b, smul_comm]⟩
    · rintro φ ⟨a, b⟩
      exact ⟨inv _ _ _ a, inv _ _ _ b⟩
    · rintro φ ⟨a, b⟩ c
      exact hmin ⟨φ, ⟨a, b, c⟩, rfl⟩
  · have := hmin ⟨φ, hφ, rfl⟩
    rwa [quad, h, dotProduct_smul, hφ.2.2, smul_eq_mul, mul_one, Complex.ofReal_re] at this

end Bilayer

#print axioms Bilayer.Ham_number
#print axioms Bilayer.energy_eigenvalue
