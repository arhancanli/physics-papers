/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.Textbook

/-!
# The theorem with Mathlib notions only

`condensate_plain` is the theorem `condensate`, written without any definition of the other files. A state is a polynomial `ψ` over `ℂ` in variables `X_x`,
`x ∈ (ℤ/L)³`; `Plain.IP` is the inner product `∑_m conj(f_m) g_m ∏_x m_x!`; `Plain.Ham` is the Hamiltonian with `a_x = ∂/∂X_x` and `a_x^* = X_x`. The hypotheses
say: `ψ` contains only monomials of degree `L³` (that is, `L³` bosons), it has norm 1, and no other such polynomial has a smaller energy. To know what
has been proved it is enough to read `Plain.Site`, `Plain.unit`, `Plain.IP`, `Plain.Ham` and the statement of `condensate_plain`.

Further, for the reader: a ground state is an eigenvector (`ground_eig`), any two ground states differ by a phase (`ground_unique_phase`), and `γ_0 ≤ N`
(`gamma0_le`), so `γ_0/N` is indeed a fraction.
-/
open Finset
open scoped ComplexConjugate InnerProductSpace

namespace Plain
abbrev Site (L : ℕ) := Fin 3 → ZMod L
def unit {L : ℕ} (j : Fin 3) : Site L := fun k => if k = j then 1 else 0
/-- `⟨f, g⟩ = ∑_m conj(f_m) g_m ∏_x m_x!` -/
noncomputable def IP {L : ℕ} [NeZero L] (f g : MvPolynomial (Site L) ℂ) : ℂ :=
  ∑ m ∈ f.support, conj (f.coeff m) * g.coeff m * ((∏ x : Site L, (m x).factorial : ℕ) : ℂ)
/-- `H f = -∑_{x,j} (X_x ∂_{x+e_j} f + X_{x+e_j} ∂_x f) + (U/2) ∑_x X_x² ∂_x² f` -/
noncomputable def Ham (L : ℕ) [NeZero L] (U : ℝ) (f : MvPolynomial (Site L) ℂ) : MvPolynomial (Site L) ℂ :=
  -(∑ x : Site L, ∑ j : Fin 3, (MvPolynomial.X x * MvPolynomial.pderiv (x + unit j) f + MvPolynomial.X (x + unit j) * MvPolynomial.pderiv x f))
    + MvPolynomial.C ((U : ℂ) / 2) * ∑ x : Site L, MvPolynomial.X x * (MvPolynomial.X x * MvPolynomial.pderiv x (MvPolynomial.pderiv x f))
end Plain

open BoseHubbard

theorem unit_eq {L : ℕ} (j : Fin 3) : (ev j : Tor 3 L) = Plain.unit j := by
  funext k; rw [ev_spec, Plain.unit]

theorem ip_plain {L : ℕ} [NeZero L] (f g : Fock (Tor 3 L)) : ⟪f, g⟫_ℂ = Plain.IP (L := L) f g := by
  change ip (ι := Tor 3 L) f g = _
  unfold ip Plain.IP wt
  refine sum_congr rfl fun m _ => ?_
  push_cast; rfl

theorem ham_plain {L : ℕ} [NeZero L] (U : ℝ) (f : Fock (Tor 3 L)) : Hbh L U f = Plain.Ham L U f := by
  rw [Hbh]
  simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]
  unfold Plain.Ham
  simp only [← unit_eq]
  rw [show (U : ℂ) / 2 = ((U / 2 : ℝ) : ℂ) by push_cast; rfl, MvPolynomial.C_mul']
  rfl

theorem norm_plain {L : ℕ} [NeZero L] (f : Fock (Tor 3 L)) : ‖f‖ ^ 2 = (Plain.IP (L := L) f f).re := by
  rw [← ip_plain, inner_self_eq_norm_sq_to_K]; norm_cast

theorem one_plain {L : ℕ} [NeZero L] (f : Fock (Tor 3 L)) : ‖f‖ = 1 ↔ Plain.IP (L := L) f f = 1 := by
  constructor
  · intro h; rw [← ip_plain, inner_self_eq_norm_sq_to_K, h]; norm_num
  · intro h
    have : ‖f‖ ^ 2 = 1 := by rw [norm_plain, h, Complex.one_re]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this

theorem mem_plain {L : ℕ} [NeZero L] (N : ℕ) (f : Fock (Tor 3 L)) :
    f ∈ particles (Tor 3 L) N ↔ ∀ m, (show MvPolynomial (Plain.Site L) ℂ from f).coeff m ≠ 0 → ∑ x, m x = N := by
  constructor
  · intro h m hm; by_contra h1; exact hm (h m h1)
  · intro h m hm; by_contra h1; exact hm (h m h1)

/-- **Condensation, `d = 3`, one particle per site**, with Mathlib notions only. -/
theorem condensate_plain (L : ℕ) [NeZero L] (hL : 30000 ≤ L) (U : ℝ) (hU : 0 < U) (hU0 : U ≤ 5.5) (ψ : MvPolynomial (Plain.Site L) ℂ)
    (hN : ∀ m, ψ.coeff m ≠ 0 → ∑ x, m x = L ^ 3) (h1 : Plain.IP ψ ψ = 1)
    (hmin : ∀ φ : MvPolynomial (Plain.Site L) ℂ, (∀ m, φ.coeff m ≠ 0 → ∑ x, m x = L ^ 3) → Plain.IP φ φ = 1 →
      (Plain.IP ψ (Plain.Ham L U ψ)).re ≤ (Plain.IP φ (Plain.Ham L U φ)).re) :
    0.30 * (L : ℝ) ^ 3 < (Plain.IP (∑ x, MvPolynomial.pderiv x ψ) (∑ x, MvPolynomial.pderiv x ψ)).re / (L : ℝ) ^ 3 := by
  let ψ' : Fock (Tor 3 L) := ψ
  have hψ : IsGround L U (L ^ 3) ψ' :=
    ⟨(mem_plain _ _).mpr hN, (one_plain _).mpr h1, fun φ hφ hn => by
      have h2 := hmin φ ((mem_plain _ _).mp hφ) ((one_plain _).mp hn)
      rw [ip_plain, ip_plain, ham_plain, ham_plain]; exact h2⟩
  have h := condensate hL hU (by norm_num at hU0 ⊢; linarith) hψ
  have hp : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (by exact_mod_cast NeZero.pos L) 3
  rw [lt_div_iff₀ hp, gamma0, norm_plain] at h
  norm_num at h ⊢; exact h

/-- Ground states in the sense of `IsGround` are eigenvectors for the least energy, and any two differ by a phase. -/
theorem ground_eig {L : ℕ} [NeZero L] {U : ℝ} (hU : 0 ≤ U) {N : ℕ} {ψ : Fock (Tor 3 L)} (h : IsGround L U N ψ) :
    ∃ E : ℝ, Hbh L U ψ = (E : ℂ) • ψ ∧ ⟪ψ, Hbh L U ψ⟫_ℂ = (E : ℂ) := by
  obtain ⟨χ, hχ⟩ := (torus 3 L U hU).exists_gs N
  obtain ⟨r, hr, rfl⟩ := ground_gs h hχ
  have e : Hbh L U (r • χ) = (((torus 3 L U hU).E N : ℝ) : ℂ) • (r • χ) := by
    rw [map_smul, smul_comm]; congr 1; have := hχ.eig; rw [torus_H hU] at this; exact this
  refine ⟨_, e, ?_⟩
  rw [e, inner_smul_right, inner_self_eq_norm_sq_to_K, h.norm]; norm_num

theorem ground_unique_phase {L : ℕ} [NeZero L] {U : ℝ} (hU : 0 ≤ U) {N : ℕ} {ψ φ : Fock (Tor 3 L)} (h : IsGround L U N ψ) (h' : IsGround L U N φ) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ ψ = r • φ := by
  obtain ⟨χ, hχ⟩ := (torus 3 L U hU).exists_gs N
  obtain ⟨r, hr, h1⟩ := ground_gs h hχ
  obtain ⟨s, hs, h2⟩ := ground_gs h' hχ
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  exact ⟨r * s⁻¹, by rw [norm_mul, norm_inv, hr, hs]; norm_num, by rw [h1, h2, smul_smul, inv_mul_cancel_right₀ hs0]⟩

/-- The fraction is a fraction: `γ_0 ≤ N`. -/
theorem gamma0_le {L : ℕ} [NeZero L] {U : ℝ} (hU : 0 ≤ U) {N : ℕ} {ψ : Fock (Tor 3 L)} (h : IsGround L U N ψ) : gamma0 ψ ≤ N := by
  obtain ⟨χ, hχ⟩ := (torus 3 L U hU).exists_gs N
  obtain ⟨r, hr, rfl⟩ := ground_gs h hχ
  rw [gamma0_eq, show gam (r • χ) 0 = gam χ 0 by rw [gam, gam, map_smul, norm_smul, hr, one_mul], ← sum_gam hχ]
  exact single_le_sum (f := fun p => gam χ p) (fun p _ => sq_nonneg _) (mem_univ 0)
