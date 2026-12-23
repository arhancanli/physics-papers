/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.AnyState

/-!
# The theorem with Mathlib notions only

`explicit_plain` and `two_phases_plain`, near the end of this file, are the theorem of the paper, written without any definition of the other files. A state is a
polynomial `ψ` over `ℂ` in variables `X_x`, one for each site `x ∈ (ℤ/L)³`; the monomial `∏ X_x^(m_x)` is the state with `m_x` bosons at the site `x`.

* `Plain.IP` is the inner product `∑_m conj(f_m) g_m ∏_x m_x!`;
* `Plain.Ham` is the Hamiltonian, with `a_x = ∂/∂X_x` and `a_x^* =` multiplication by `X_x`; `Plain.En U f = ⟨f, H f⟩`;
* `Plain.Has N f`: only monomials of degree `N` occur in `f`, that is, `f` is a state with `N` bosons;
* `Plain.Ground U N ψ`: `ψ` is a state with `N` bosons and norm 1, and no other such state has a smaller energy;
* `Plain.zero ψ` is the number of particles with momentum zero, `Plain.ann w ψ = ∑_x w_x a_x ψ`, and `Plain.rho ψ` is the one-particle density matrix.

To know what has been proved it is enough to read `Plain.Site`, `Plain.unit` and these definitions, and the statements. `explicit_plain` contains all the numbers;
`two_phases_plain` has the form "there is a fraction `s > 0` ... ; for every `ε > 0` ..."; `density_matrix_plain` says that every eigenvalue of the
one-particle density matrix lies between 0 and 2 for `U ≥ 468`.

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

namespace Plain
variable {L : ℕ} [NeZero L]
/-- `f` has exactly `N` particles: only monomials of degree `N`. -/
def Has (N : ℕ) (f : MvPolynomial (Site L) ℂ) : Prop := ∀ m, f.coeff m ≠ 0 → ∑ x, m x = N
/-- `⟨f, H f⟩` -/
noncomputable def En (U : ℝ) (f : MvPolynomial (Site L) ℂ) : ℝ := (IP f (Ham L U f)).re
/-- normalised minimiser of the energy among all normalised states with `N` particles -/
def Ground (U : ℝ) (N : ℕ) (ψ : MvPolynomial (Site L) ℂ) : Prop :=
  Has N ψ ∧ IP ψ ψ = 1 ∧ ∀ φ : MvPolynomial (Site L) ℂ, Has N φ → IP φ φ = 1 → En U ψ ≤ En U φ
/-- `∑_x w_x ∂_x ψ`: one particle in the one-particle state `conj w` removed -/
noncomputable def ann (w : Site L → ℂ) (ψ : MvPolynomial (Site L) ℂ) : MvPolynomial (Site L) ℂ := ∑ x, MvPolynomial.C (w x) * MvPolynomial.pderiv x ψ
/-- the number of particles with momentum zero, `‖L^{-3/2} ∑_x ∂_x ψ‖²` -/
noncomputable def zero (ψ : MvPolynomial (Site L) ℂ) : ℝ := (IP (∑ x, MvPolynomial.pderiv x ψ) (∑ x, MvPolynomial.pderiv x ψ)).re / (L : ℝ) ^ 3
/-- the one-particle density matrix `ρ_xy = ⟨∂_x ψ, ∂_y ψ⟩ = ⟨ψ, a_x^* a_y ψ⟩` -/
noncomputable def rho (ψ : MvPolynomial (Site L) ℂ) : Matrix (Site L) (Site L) ℂ := fun x y => IP (MvPolynomial.pderiv x ψ) (MvPolynomial.pderiv y ψ)
end Plain

section Bridge
variable {L : ℕ} [NeZero L] {U : ℝ}

theorem en_plain (f : Fock (Tor 3 L)) : (⟪f, Hbh L U f⟫_ℂ).re = Plain.En (L := L) U f := by
  rw [ip_plain, ham_plain]; rfl

theorem ground_plain (N : ℕ) (f : Fock (Tor 3 L)) : IsGround L U N f ↔ Plain.Ground (L := L) U N f := by
  constructor
  · intro h
    exact ⟨(mem_plain N f).mp h.mem, (one_plain f).mp h.norm, fun (φ : Fock (Tor 3 L)) h1 h2 => by
      have h3 := h.least φ ((mem_plain N φ).mpr h1) ((one_plain φ).mpr h2)
      rw [en_plain, en_plain] at h3; exact h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(mem_plain N f).mpr h1, (one_plain f).mpr h2, fun φ h4 h5 => ?_⟩
    rw [en_plain, en_plain]; exact h3 φ ((mem_plain N φ).mp h4) ((one_plain φ).mp h5)

theorem zero_plain (f : Fock (Tor 3 L)) : gamma0 f = Plain.zero (L := L) f := by
  rw [gamma0, norm_plain]; rfl

theorem ann_plain (w : Tor 3 L → ℂ) (f : Fock (Tor 3 L)) : ∑ x, w x • cF x f = Plain.ann (L := L) w f := by
  unfold Plain.ann; simp only [MvPolynomial.C_mul']; rfl
end Bridge

section Gap
variable {L : ℕ} [NeZero L] {U : ℝ}

theorem inv_H (hU : 0 ≤ U) (N : ℕ) : Inv (Hbh L U) (particles (Tor 3 L) N) := by
  rw [Hbh, ← torus_H hU]; exact (torus 3 L U hU).inv N

/-- **The gap in the usual sense**: every state with `L³` particles that is orthogonal to the ground state has energy at least `E + U - 170`.  (From
`neutral_gap`, the uniqueness of the ground state up to a phase, and the variational principle on the orthogonal complement.) -/
theorem gap_perp (hL : 2 ≤ L) (hU : 468 ≤ U) {ψ φ : Fock (Tor 3 L)} (h0 : IsGround L U (L ^ 3) ψ) (hφ : φ ∈ particles (Tor 3 L) (L ^ 3))
    (ho : ⟪ψ, φ⟫_ℂ = 0) : ((⟪ψ, Hbh L U ψ⟫_ℂ).re + (U - 170)) * ‖φ‖ ^ 2 ≤ (⟪φ, Hbh L U φ⟫_ℂ).re := by
  have hU0 : 0 ≤ U := by linarith
  have I := inv_H (L := L) hU0 (L ^ 3)
  obtain ⟨E, hE, -⟩ := ground_eig hU0 h0
  by_cases hz : φ = 0
  · subst hz; simp
  let V : Submodule ℂ (Fock (Tor 3 L)) := particles (Tor 3 L) (L ^ 3) ⊓ Submodule.orthogonal (Submodule.span ℂ {ψ})
  have hV : ∀ f, f ∈ V ↔ f ∈ particles (Tor 3 L) (L ^ 3) ∧ ⟪ψ, f⟫_ℂ = 0 := fun f => by
    rw [Submodule.mem_inf, Submodule.mem_orthogonal_singleton_iff_inner_right]
  haveI := I.fin
  have J : Inv (Hbh L U) V := ⟨I.sym, fun f hf => by
      obtain ⟨h1, h2⟩ := (hV f).mp hf
      refine (hV _).mpr ⟨I.inv f h1, ?_⟩
      rw [← I.sym, hE, inner_smul_left, h2, mul_zero], Submodule.finiteDimensional_of_le inf_le_left⟩
  obtain ⟨e, ⟨f, hf, hf0, hfe⟩, hmin⟩ := J.exists_min ⟨φ, (hV φ).mpr ⟨hφ, ho⟩, hz⟩
  obtain ⟨h1, h2⟩ := (hV f).mp hf
  have hne : e ≠ (⟪ψ, Hbh L U ψ⟫_ℂ).re := fun he => by
    have hn : ‖f‖ ≠ 0 := norm_ne_zero_iff.mpr hf0
    obtain ⟨g, hg⟩ : ∃ g, g = ((‖f‖⁻¹ : ℝ) : ℂ) • f := ⟨_, rfl⟩
    have g1 : ‖g‖ = 1 := by rw [hg, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have g2 : Hbh L U g = (e : ℂ) • g := by rw [hg, map_smul, hfe, smul_comm]
    have g3 : IsGround L U (L ^ 3) g := ⟨by rw [hg]; exact Submodule.smul_mem _ _ h1, g1, fun χ hχ hχ1 => by
      have h3 := en_eig g2
      rw [g1, one_pow, mul_one, he] at h3
      change en _ g ≤ _
      rw [h3]; exact h0.least χ hχ hχ1⟩
    obtain ⟨r, hr, h4⟩ := ground_unique_phase hU0 g3 h0
    have h5 : ⟪ψ, g⟫_ℂ = 0 := by rw [hg, inner_smul_right, h2, mul_zero]
    rw [h4, inner_smul_right, inner_self_eq_norm_sq_to_K, h0.norm] at h5
    have h6 : r = 0 := by simpa using h5
    rw [h6, norm_zero] at hr; exact zero_ne_one hr
  have h6 := neutral_gap hL hU h0 h1 hf0 hfe hne
  have h7 := hmin φ ((hV φ).mpr ⟨hφ, ho⟩)
  exact (mul_le_mul_of_nonneg_right h6 (sq_nonneg _)).trans h7
end Gap

/-- **Two phases, Mathlib notions only**, with the quantifiers of `two_phases`. -/
theorem two_phases_plain :
    (∃ s > (0 : ℝ), ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ U : ℝ, 0 < U → U ≤ 5.5 →
      (∃ ψ : MvPolynomial (Plain.Site L) ℂ, Plain.Ground U (L ^ 3) ψ)
        ∧ ∀ ψ : MvPolynomial (Plain.Site L) ℂ, Plain.Ground U (L ^ 3) ψ → s < Plain.zero ψ / (L : ℝ) ^ 3)
    ∧ ∀ ε > (0 : ℝ), ∃ L₁ : ℕ, ∀ (L : ℕ) [NeZero L], L₁ ≤ L → ∀ U : ℝ, 468 ≤ U →
      (∃ ψ : MvPolynomial (Plain.Site L) ℂ, Plain.Ground U (L ^ 3) ψ)
        ∧ ∀ ψ : MvPolynomial (Plain.Site L) ℂ, Plain.Ground U (L ^ 3) ψ → Plain.zero ψ / (L : ℝ) ^ 3 < ε := by
  obtain ⟨⟨s, hs, L₀, h1⟩, h2⟩ := two_phases
  refine ⟨⟨s, hs, L₀, fun L _ hL U hU hU' => ?_⟩, fun ε hε => ?_⟩
  · obtain ⟨⟨ψ, hψ⟩, h⟩ := h1 L hL U hU (by norm_num at hU' ⊢; linarith)
    exact ⟨⟨ψ, (ground_plain _ ψ).mp hψ⟩, fun (φ : Fock (Tor 3 L)) hφ => by rw [← zero_plain]; exact h φ ((ground_plain _ φ).mpr hφ)⟩
  · obtain ⟨L₁, h⟩ := h2 ε hε
    refine ⟨L₁, fun L _ hL U hU => ?_⟩
    obtain ⟨⟨ψ, hψ⟩, h⟩ := h L hL U hU
    exact ⟨⟨ψ, (ground_plain _ ψ).mp hψ⟩, fun (φ : Fock (Tor 3 L)) hφ => by rw [← zero_plain]; exact h φ ((ground_plain _ φ).mpr hφ)⟩

/-- **Explicit form, Mathlib notions only.**  1: more than 30 per cent at momentum zero.  2: for `L ≥ 2`, `U ≥ 468`: ground states with `L³`, `L³ + 1`, `L³ - 1`
particles exist, and for every ground state `ψ` with `L³` particles: at most 2 particles at momentum zero and in every one-particle state; every state orthogonal to `ψ` with
`L³` particles has energy at least `E + U - 170` per norm squared; the charge gap is at least `U - 170`. -/
theorem explicit_plain :
    (∀ (L : ℕ) [NeZero L], 30000 ≤ L → ∀ U : ℝ, 0 < U → U ≤ 5.5 → ∀ ψ : MvPolynomial (Plain.Site L) ℂ, Plain.Ground U (L ^ 3) ψ →
      0.30 < Plain.zero ψ / (L : ℝ) ^ 3)
    ∧ ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ U : ℝ, 468 ≤ U →
      (∀ N : ℕ, ∃ ψ : MvPolynomial (Plain.Site L) ℂ, Plain.Ground U N ψ)
      ∧ ∀ ψ : MvPolynomial (Plain.Site L) ℂ, Plain.Ground U (L ^ 3) ψ →
        Plain.zero ψ ≤ 2
        ∧ (∀ w : Plain.Site L → ℂ, (Plain.IP (Plain.ann w ψ) (Plain.ann w ψ)).re ≤ 2 * ∑ x, ‖w x‖ ^ 2)
        ∧ (∀ φ : MvPolynomial (Plain.Site L) ℂ, Plain.Has (L ^ 3) φ → Plain.IP ψ φ = 0 → (Plain.En U ψ + (U - 170)) * (Plain.IP φ φ).re ≤ Plain.En U φ)
        ∧ ∀ ψp ψm : MvPolynomial (Plain.Site L) ℂ, Plain.Ground U (L ^ 3 + 1) ψp → Plain.Ground U (L ^ 3 - 1) ψm →
            U - 170 ≤ Plain.En U ψp + Plain.En U ψm - 2 * Plain.En U ψ := by
  refine ⟨fun L _ hL U hU hU' (ψ : Fock (Tor 3 L)) hψ => ?_, fun L _ hL U hU => ⟨fun N => ?_, fun (ψ : Fock (Tor 3 L)) hψ => ?_⟩⟩
  · have h := condensate hL hU (by norm_num at hU' ⊢; linarith) ((ground_plain _ ψ).mpr hψ)
    rw [zero_plain] at h; norm_num at h ⊢; exact h
  · obtain ⟨ψ, hψ⟩ := ground_exists (L := L) (U := U) (by linarith) N
    exact ⟨ψ, (ground_plain _ ψ).mp hψ⟩
  · have g := (ground_plain _ ψ).mpr hψ
    refine ⟨?_, fun w => ?_, fun (φ : Fock (Tor 3 L)) h1 h2 => ?_, fun (ψp ψm : Fock (Tor 3 L)) hp hm => ?_⟩
    · rw [← zero_plain]; exact insulator hL hU g
    · have h := no_state hL hU g w
      rw [norm_plain] at h
      exact (congrArg (fun f : Fock (Tor 3 L) => (Plain.IP (L := L) f f).re) (ann_plain w ψ)).symm.le.trans h
    · have h := gap_perp hL hU g ((mem_plain _ φ).mpr h1) (by rw [ip_plain]; exact h2)
      rw [en_plain, en_plain, norm_plain] at h; exact h
    · have h := charge_gap hL hU g ((ground_plain _ ψp).mpr hp) ((ground_plain _ ψm).mpr hm)
      rw [en_plain, en_plain, en_plain] at h; exact h

/-- **Penrose-Onsager form**: every eigenvalue of the one-particle density matrix of the ground state is real, not negative and at most 2. -/
theorem density_matrix_plain (L : ℕ) [NeZero L] (hL : 2 ≤ L) (U : ℝ) (hU : 468 ≤ U) (ψ : MvPolynomial (Plain.Site L) ℂ) (hψ : Plain.Ground U (L ^ 3) ψ)
    (w : Plain.Site L → ℂ) (hw : w ≠ 0) (μ : ℂ) (h : (Plain.rho ψ).mulVec w = μ • w) : μ.im = 0 ∧ 0 ≤ μ.re ∧ μ.re ≤ 2 := by
  have h1 := no_state hL hU ((ground_plain _ ψ).mpr hψ) w
  have h2 : ⟪∑ x, w x • cF x (ψ : Fock (Tor 3 L)), ∑ x, w x • cF x (ψ : Fock (Tor 3 L))⟫_ℂ = μ * ((∑ x, ‖w x‖ ^ 2 : ℝ) : ℂ) := by
    have h3 : ∀ x, ∑ y, ⟪cF x (ψ : Fock (Tor 3 L)), cF y (ψ : Fock (Tor 3 L))⟫_ℂ * w y = μ * w x := fun x => by
      have := congrFun h x
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Plain.rho] at this
      rw [← this]; exact sum_congr rfl fun y _ => by rw [ip_plain]; rfl
    rw [sum_inner, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [inner_smul_left, inner_sum]
    have h4 : ∑ y, ⟪cF x (ψ : Fock (Tor 3 L)), w y • cF y (ψ : Fock (Tor 3 L))⟫_ℂ = μ * w x := by
      rw [← h3 x]; exact sum_congr rfl fun y _ => by rw [inner_smul_right, mul_comm]
    rw [h4]; push_cast; rw [← Complex.conj_mul']; ring
  rw [inner_self_eq_norm_sq_to_K] at h2
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ‖∑ x, w x • cF x (ψ : Fock (Tor 3 L))‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ x, ‖w x‖ ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 < S := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hw
    rw [hS]; exact sum_pos' (fun x _ => sq_nonneg _) ⟨x, mem_univ x, pow_pos (norm_pos_iff.mpr hx) 2⟩
  have hn0 : 0 ≤ n := by rw [hn]; positivity
  rw [← hn, ← hS] at h1
  have h5 : (n : ℂ) = μ * (S : ℂ) := by rw [hn, hS]; push_cast at h2 ⊢; exact h2
  have h6 : μ = ((n / S : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, h5, mul_div_cancel_right₀]; exact_mod_cast hS0.ne'
  rw [h6]
  exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity, by rw [Complex.ofReal_re, div_le_iff₀ hS0]; exact h1⟩

/-- The fraction is a fraction: `γ_0 ≤ N`. -/
theorem gamma0_le {L : ℕ} [NeZero L] {U : ℝ} (hU : 0 ≤ U) {N : ℕ} {ψ : Fock (Tor 3 L)} (h : IsGround L U N ψ) : gamma0 ψ ≤ N := by
  obtain ⟨χ, hχ⟩ := (torus 3 L U hU).exists_gs N
  obtain ⟨r, hr, rfl⟩ := ground_gs h hχ
  rw [gamma0_eq, show gam (r • χ) 0 = gam χ 0 by rw [gam, gam, map_smul, norm_smul, hr, one_mul], ← sum_gam hχ]
  exact single_le_sum (f := fun p => gam χ p) (fun p _ => sq_nonneg _) (mem_univ 0)
