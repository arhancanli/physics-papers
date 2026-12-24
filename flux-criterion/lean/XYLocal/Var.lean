/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYTwist.Torus

/-!
# The second variation at a minimiser (replaces the weak measurements)

`K` is a Hermitian matrix on the configurations, `Q ≥ 0` a matrix on the sites, `ord ψ x = ⟨ψ, S⁻_x ψ⟩`.
* `Fq K Q ψ = ⟨ψ, K ψ⟩ - ⟨m, Q m⟩`, `m = ord ψ`; `exists_min`: it has a minimiser among the unit vectors.
* `second_var`: a positive family of matrices, quadratic in a parameter, has a nonnegative second variation.
* `mode_ineq`: the second variation at the minimiser in the direction `(u L + ū Lᴴ) ψ`, `ū t`, averaged over the phases `u ∈ {1, i}`.
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace XYT

section form
variable {n : Type} [Fintype n]

/-- `⟨u, X v⟩`. -/
def br (X : Matrix n n ℂ) (u v : n → ℂ) : ℂ := star u ⬝ᵥ (X *ᵥ v)

theorem br_addM (X Y : Matrix n n ℂ) (u v : n → ℂ) : br (X + Y) u v = br X u v + br Y u v := by simp [br, add_mulVec]
theorem br_subM (X Y : Matrix n n ℂ) (u v : n → ℂ) : br (X - Y) u v = br X u v - br Y u v := by simp [br, sub_mulVec]
theorem br_smulM (c : ℂ) (X : Matrix n n ℂ) (u v : n → ℂ) : br (c • X) u v = c * br X u v := by simp [br, smul_mulVec]
theorem br_addR (X : Matrix n n ℂ) (u v w : n → ℂ) : br X u (v + w) = br X u v + br X u w := by simp [br, mulVec_add]
theorem br_subR (X : Matrix n n ℂ) (u v w : n → ℂ) : br X u (v - w) = br X u v - br X u w := by simp [br, mulVec_sub]
theorem br_smulR (X : Matrix n n ℂ) (c : ℂ) (u v : n → ℂ) : br X u (c • v) = c * br X u v := by simp [br, mulVec_smul]
theorem br_addL (X : Matrix n n ℂ) (u v w : n → ℂ) : br X (u + v) w = br X u w + br X v w := by simp [br, add_dotProduct]
theorem br_subL (X : Matrix n n ℂ) (u v w : n → ℂ) : br X (u - v) w = br X u w - br X v w := by simp [br, sub_dotProduct]
theorem br_smulL (X : Matrix n n ℂ) (c : ℂ) (u v : n → ℂ) : br X (c • u) v = conj c * br X u v := by simp [br, star_smul]
theorem br_conj (X : Matrix n n ℂ) (u v : n → ℂ) : conj (br X u v) = br Xᴴ v u := by
  unfold br; rw [starRingEnd_apply, ← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec]
theorem br_re_symm {X : Matrix n n ℂ} (hX : X.IsHermitian) (u v : n → ℂ) : (br X u v).re = (br X v u).re := by
  have h := congrArg Complex.re (br_conj X v u)
  rw [hX.eq, Complex.conj_re] at h; exact h.symm
theorem br_im {X : Matrix n n ℂ} (hX : X.IsHermitian) (u : n → ℂ) : (br X u u).im = 0 := by
  have h := br_conj X u u
  rw [hX.eq] at h; exact Complex.conj_eq_iff_im.1 h
theorem br_mul (X M N : Matrix n n ℂ) (u v : n → ℂ) : br X (M *ᵥ u) (N *ᵥ v) = br (Mᴴ * X * N) u v := by
  unfold br; rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
theorem br_nonneg {X : Matrix n n ℂ} (hX : X.PosSemidef) (u : n → ℂ) : 0 ≤ (br X u u).re :=
  (Complex.le_def.1 (hX.dotProduct_mulVec_nonneg u)).1
theorem psd_of_br {X : Matrix n n ℂ} (hX : X.IsHermitian) (h : ∀ u, 0 ≤ (br X u u).re) : X.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg hX fun u => Complex.le_def.2 ⟨h u, (br_im hX u).symm⟩

/-- A polynomial of degree four without constant term which is nowhere negative has a nonnegative second coefficient. -/
theorem quartic {c₁ c₂ c₃ c₄ : ℝ} (h : ∀ η : ℝ, 0 ≤ c₁ * η + c₂ * η ^ 2 + c₃ * η ^ 3 + c₄ * η ^ 4) : 0 ≤ c₂ := by
  by_contra hc
  rw [not_le] at hc
  have h2 : ∀ η : ℝ, 0 ≤ c₂ * η ^ 2 + c₄ * (η ^ 2) ^ 2 := fun η => by
    have a := h η; have b := h (-η)
    have e : c₁ * -η + c₂ * (-η) ^ 2 + c₃ * (-η) ^ 3 + c₄ * (-η) ^ 4 = -(c₁ * η) + c₂ * η ^ 2 - c₃ * η ^ 3 + c₄ * η ^ 4 := by ring
    have e2 : c₄ * (η ^ 2) ^ 2 = c₄ * η ^ 4 := by ring
    rw [e] at b; rw [e2]; linarith
  rcases le_or_gt c₄ 0 with h4 | h4
  · have := h2 1; norm_num at this; linarith
  · have h5 := h2 (Real.sqrt (-c₂ / (2 * c₄)))
    rw [Real.sq_sqrt (div_nonneg (by linarith) (by linarith))] at h5
    have h6 : c₂ * (-c₂ / (2 * c₄)) + c₄ * (-c₂ / (2 * c₄)) ^ 2 = -(c₂ ^ 2 / (4 * c₄)) := by field_simp; ring
    rw [h6] at h5
    have : 0 < c₂ ^ 2 / (4 * c₄) := div_pos (by nlinarith) (by linarith)
    linarith

/-- **Second variation.** -/
theorem second_var [DecidableEq n] {Y G : Matrix n n ℂ} {ν : ℝ} (hY : Y.IsHermitian) (hG : G.IsHermitian)
    (h : ∀ η : ℝ, (Y + (η : ℂ) • G + ((η ^ 2 * ν : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef) {ψ : n → ℂ} (h0 : Y *ᵥ ψ = 0) (χ : n → ℂ) :
    0 ≤ (br Y χ χ).re + 2 * (br G χ ψ).re + ν * (br 1 ψ ψ).re := by
  have h1 : br Y χ ψ = 0 := by simp [br, h0]
  have h2 : br Y ψ χ = 0 := by
    have h := br_conj Y χ ψ
    rw [h1, hY.eq, map_zero] at h; exact h.symm
  have h3 : br Y ψ ψ = 0 := by simp [br, h0]
  have h4 := br_re_symm hG ψ χ
  have h6 := br_re_symm (n := n) (X := 1) isHermitian_one χ ψ
  refine quartic (c₁ := (br G ψ ψ).re) (c₃ := (br G χ χ).re + 2 * ν * (br 1 ψ χ).re) (c₄ := ν * (br 1 χ χ).re) fun η => ?_
  have h5 := br_nonneg (h η) (ψ + (η : ℂ) • χ)
  simp only [br_addM, br_smulM, br_addR, br_addL, br_smulR, br_smulL, h1, h2, h3, Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul,
    zero_add] at h5
  rw [h4, h6] at h5
  linarith
end form

section op
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- `m_x = ⟨ψ, S⁻_x ψ⟩`. -/
def ord (ψ : Cfg Λ → ℂ) (x : Λ) : ℂ := ev ψ (S x)
/-- `⟨ψ, K ψ⟩ - ⟨m, Q m⟩`. -/
def Fq (K : Op Λ) (Q : Matrix Λ Λ ℂ) (ψ : Cfg Λ → ℂ) : ℝ := (ev ψ K).re - (br Q (ord ψ) (ord ψ)).re

theorem ev_cont (X : Op Λ) : Continuous fun ψ : Cfg Λ → ℂ => ev ψ X := by
  unfold ev; simp only [dotProduct, mulVec, Pi.star_apply]; fun_prop

theorem exists_min (K : Op Λ) (Q : Matrix Λ Λ ℂ) : ∃ ψ : Cfg Λ → ℂ, nrm ψ = 1 ∧ ∀ φ, nrm φ = 1 → Fq K Q ψ ≤ Fq K Q φ := by
  have hc : Continuous fun ψ : Cfg Λ → ℂ => nrm ψ := by
    unfold nrm; exact continuous_finsetSum _ fun m _ => Complex.continuous_normSq.comp (continuous_apply m)
  have hK : IsCompact {ψ : Cfg Λ → ℂ | nrm ψ = 1} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq hc continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Cfg Λ → ℂ)) (r := 1)).subset fun ψ hψ => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro m
    have h : Complex.normSq (ψ m) ≤ 1 := by
      rw [← show nrm ψ = 1 from hψ]
      exact single_le_sum (f := fun m => Complex.normSq (ψ m)) (fun _ _ => Complex.normSq_nonneg _) (mem_univ m)
    rw [Complex.normSq_eq_norm_sq] at h; nlinarith [norm_nonneg (ψ m)]
  have hF : Continuous (Fq K Q) := by
    have h1 : ∀ x : Λ, Continuous fun ψ : Cfg Λ → ℂ => ev ψ (S x) := fun x => ev_cont _
    have h2 := ev_cont K
    unfold Fq br ord
    simp only [dotProduct, mulVec, Pi.star_apply]
    fun_prop
  obtain ⟨ψ, h1, h2⟩ := hK.exists_isMinOn (f := Fq K Q) ⟨Pi.single (fun _ => false) 1, by
    show nrm _ = 1
    unfold nrm; rw [sum_eq_single (fun _ => false)]
    · simp
    · intro m _ hm; simp [Pi.single_apply, hm]
    · simp⟩ hF.continuousOn
  exact ⟨ψ, h1, fun φ hφ => h2 hφ⟩

/-- `Σ conj(b_x) S⁻_x`. -/
noncomputable def lin (b : Λ → ℂ) : Op Λ := ∑ x, conj (b x) • S x
theorem lin_add (b c : Λ → ℂ) : lin (b + c) = lin b + lin c := by
  unfold lin; rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => by rw [Pi.add_apply, map_add, add_smul]
theorem lin_smul (c : ℂ) (b : Λ → ℂ) : lin (c • b) = conj c • lin b := by
  unfold lin; rw [smul_sum]; exact sum_congr rfl fun x _ => by rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_smul]
theorem ev_lin {Q : Matrix Λ Λ ℂ} (hQ : Q.IsHermitian) (f : Λ → ℂ) (φ : Cfg Λ → ℂ) : ev φ (lin (Q *ᵥ f)) = br Q f (ord φ) := by
  have h : star f ᵥ* Q = star (Q *ᵥ f) := by rw [star_mulVec, hQ.eq]
  unfold br; rw [dotProduct_mulVec, h]; unfold lin; rw [ev_sum]
  exact sum_congr rfl fun x _ => ev_smul _ _ _

/-- The matrix `K - Σ (conj(b_x) S⁻_x + h.c.) + ⟨f, Q f⟩ - e`, `b = Q f`. -/
noncomputable def Yo (K : Op Λ) (Q : Matrix Λ Λ ℂ) (e : ℝ) (f : Λ → ℂ) : Op Λ :=
  K - (lin (Q *ᵥ f) + (lin (Q *ᵥ f))ᴴ) + (((br Q f f).re - e : ℝ) : ℂ) • (1 : Op Λ)

theorem Yo_herm {K : Op Λ} (hK : K.IsHermitian) (Q : Matrix Λ Λ ℂ) (e : ℝ) (f : Λ → ℂ) : (Yo K Q e f).IsHermitian := by
  unfold Yo IsHermitian
  simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_smul, conjTranspose_conjTranspose, conjTranspose_one, hK.eq, RCLike.star_def,
    Complex.conj_ofReal]
  rw [add_comm (lin (Q *ᵥ f))ᴴ]

theorem ev_Yo {K : Op Λ} {Q : Matrix Λ Λ ℂ} (hQ : Q.IsHermitian) (e : ℝ) (f : Λ → ℂ) (φ : Cfg Λ → ℂ) :
    (ev φ (Yo K Q e f)).re = (ev φ K).re - 2 * (br Q f (ord φ)).re + ((br Q f f).re - e) * nrm φ := by
  unfold Yo
  rw [ev_add, ev_sub, ev_add, ev_conj, ev_lin hQ, ev_smul, ev_one, Complex.add_re, Complex.sub_re, Complex.add_re, Complex.conj_re,
    Complex.re_ofReal_mul, Complex.ofReal_re]; ring

theorem ev_scale (c : ℂ) (φ : Cfg Λ → ℂ) (X : Op Λ) : ev (c • φ) X = Complex.normSq c * ev φ X := by
  show br X (c • φ) (c • φ) = _ * br X φ φ
  rw [br_smulL, br_smulR, ← mul_assoc, Complex.normSq_eq_conj_mul_self]

theorem Yo_psd {K : Op Λ} (hK : K.IsHermitian) {Q : Matrix Λ Λ ℂ} (hQ : Q.PosSemidef) {e : ℝ} (h : ∀ φ, nrm φ = 1 → e ≤ Fq K Q φ) (f : Λ → ℂ) :
    (Yo K Q e f).PosSemidef := by
  refine psd_of_br (Yo_herm hK Q e f) fun φ => ?_
  show 0 ≤ (ev φ _).re
  by_cases h0 : φ = 0
  · subst h0; simp [ev]
  have hp := nrm_pos h0
  let c : ℂ := ((Real.sqrt (nrm φ))⁻¹ : ℝ)
  have hc : Complex.normSq c = (nrm φ)⁻¹ := by
    show Complex.normSq ((_ : ℝ) : ℂ) = _
    rw [Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt hp.le]
  have h1 : nrm (c • φ) = 1 := by
    have := ev_scale c φ 1
    rw [ev_one, ev_one, hc] at this
    have h2 : nrm (c • φ) = (nrm φ)⁻¹ * nrm φ := by exact_mod_cast this
    rw [h2, inv_mul_cancel₀ hp.ne']
  have h3 : 0 ≤ (ev (c • φ) (Yo K Q e f)).re := by
    have h4 := h _ h1
    have h5 := br_nonneg hQ (f - ord (c • φ))
    have h6 := br_re_symm hQ.1 (ord (c • φ)) f
    rw [ev_Yo hQ.1, h1]
    unfold Fq at h4
    simp only [br_subL, br_subR, Complex.sub_re] at h5
    linarith
  rw [ev_scale, hc, Complex.re_ofReal_mul] at h3
  exact nonneg_of_mul_nonneg_right h3 (inv_pos.2 hp)

theorem Yo_zero {K : Op Λ} (hK : K.IsHermitian) {Q : Matrix Λ Λ ℂ} (hQ : Q.PosSemidef) {ψ : Cfg Λ → ℂ} (hψ : nrm ψ = 1)
    (h : ∀ φ, nrm φ = 1 → Fq K Q ψ ≤ Fq K Q φ) : Yo K Q (Fq K Q ψ) (ord ψ) *ᵥ ψ = 0 := by
  have h1 := Yo_psd hK hQ h (ord ψ)
  refine h1.dotProduct_mulVec_zero_iff.1 ?_
  refine Complex.ext ?_ (br_im h1.1 ψ)
  show (ev ψ _).re = 0
  rw [ev_Yo hQ.1, hψ]; unfold Fq; ring

/-- The part of the derivative of `Yo` which contains `S⁻`. -/
noncomputable def G1 (Q : Matrix Λ Λ ℂ) (t m : Λ → ℂ) : Op Λ := -lin (Q *ᵥ t) + br Q t m • (1 : Op Λ)

theorem G1_smul (Q : Matrix Λ Λ ℂ) (c : ℂ) (t m : Λ → ℂ) : G1 Q (c • t) m = conj c • G1 Q t m := by
  unfold G1; rw [mulVec_smul, lin_smul, br_smulL, smul_add, smul_neg, smul_smul]

theorem Yo_shift {K : Op Λ} {Q : Matrix Λ Λ ℂ} (hQ : Q.IsHermitian) (e : ℝ) (m t : Λ → ℂ) (η : ℝ) :
    Yo K Q e (m + (η : ℂ) • t) = Yo K Q e m + (η : ℂ) • (G1 Q t m + (G1 Q t m)ᴴ) + ((η ^ 2 * (br Q t t).re : ℝ) : ℂ) • (1 : Op Λ) := by
  have h1 : (br Q (m + (η : ℂ) • t) (m + (η : ℂ) • t)).re = (br Q m m).re + η * (2 * (br Q t m).re) + η ^ 2 * (br Q t t).re := by
    simp only [br_addL, br_addR, br_smulL, br_smulR, Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul]
    rw [br_re_symm hQ m t]; ring
  have h2 : ((2 * (br Q t m).re : ℝ) : ℂ) = br Q t m + conj (br Q t m) := by rw [Complex.add_conj]
  unfold Yo G1
  rw [h1, mulVec_add, mulVec_smul, lin_add, lin_smul, Complex.conj_ofReal]
  simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_neg, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]
  push_cast at h2 ⊢
  rw [h2]
  module

/-- **The inequality of one mode**: `L = Σ a_x S⁻_x`, any `t`. -/
theorem mode_ineq {K : Op Λ} (hK : K.IsHermitian) {Q : Matrix Λ Λ ℂ} (hQ : Q.PosSemidef) {ψ : Cfg Λ → ℂ} (hψ : nrm ψ = 1)
    (h : ∀ φ, nrm φ = 1 → Fq K Q ψ ≤ Fq K Q φ) (L : Op Λ) (t : Λ → ℂ) :
    0 ≤ (ev ψ (L * Yo K Q (Fq K Q ψ) (ord ψ) * Lᴴ + Lᴴ * Yo K Q (Fq K Q ψ) (ord ψ) * L)).re
      + 2 * (ev ψ (G1 Q t (ord ψ) * Lᴴ + Lᴴ * G1 Q t (ord ψ))).re + (br Q t t).re := by
  have hY := Yo_herm hK Q (Fq K Q ψ) (ord ψ)
  have h0 := Yo_zero hK hQ hψ h
  have hp := Yo_psd hK hQ h
  have h1 : (br (1 : Op Λ) ψ ψ).re = 1 := by
    show (ev ψ 1).re = 1
    rw [ev_one, hψ]; rfl
  have key : ∀ (s : Λ → ℂ) (M : Op Λ), 0 ≤ (ev ψ (Mᴴ * Yo K Q (Fq K Q ψ) (ord ψ) * M)).re
      + 2 * (ev ψ (Mᴴ * (G1 Q s (ord ψ) + (G1 Q s (ord ψ))ᴴ))).re + (br Q s s).re := fun s M => by
    have h2 := second_var (ν := (br Q s s).re) hY (isHermitian_add_transpose_self (G1 Q s (ord ψ)))
      (fun η => by rw [← Yo_shift hQ.1]; exact hp _) h0 (M *ᵥ ψ)
    rw [h1, mul_one, br_mul] at h2
    have h3 : br (G1 Q s (ord ψ) + (G1 Q s (ord ψ))ᴴ) (M *ᵥ ψ) ψ = ev ψ (Mᴴ * (G1 Q s (ord ψ) + (G1 Q s (ord ψ))ᴴ)) := by
      have := br_mul (G1 Q s (ord ψ) + (G1 Q s (ord ψ))ᴴ) M 1 ψ ψ
      rw [one_mulVec, mul_one] at this; exact this
    rw [h3] at h2; exact h2
  have k1 := key t (L + Lᴴ)
  have k2 := key (-Complex.I • t) (Complex.I • (L - Lᴴ))
  have hI : conj (-Complex.I) = Complex.I := by simp
  rw [G1_smul, hI, br_smulL, br_smulR, hI] at k2
  have e0 : Complex.I * (-Complex.I * br Q t t) = br Q t t := by rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  rw [e0] at k2
  generalize Yo K Q (Fq K Q ψ) (ord ψ) = Y at *
  generalize G1 Q t (ord ψ) = G at *
  have hs : ∀ X Z : Op Λ, (Complex.I • X) * (Complex.I • Z) = -(X * Z) := fun X Z => by
    rw [smul_mul_smul_comm, Complex.I_mul_I, neg_smul, one_smul]
  have e1 : (Complex.I • (L - Lᴴ))ᴴ * Y * (Complex.I • (L - Lᴴ)) = -((L - Lᴴ) * Y * (L - Lᴴ)) := by
    have : (Complex.I • (L - Lᴴ))ᴴ = Complex.I • (L - Lᴴ) := by
      rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, RCLike.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
    rw [this, smul_mul_assoc, hs]
  have e2 : (Complex.I • (L - Lᴴ))ᴴ * (Complex.I • G + (Complex.I • G)ᴴ) = -((L - Lᴴ) * (G - Gᴴ)) := by
    have : (Complex.I • (L - Lᴴ))ᴴ = Complex.I • (L - Lᴴ) := by
      rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, RCLike.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
    have h2 : Complex.I • G + (Complex.I • G)ᴴ = Complex.I • (G - Gᴴ) := by
      rw [conjTranspose_smul, RCLike.star_def, Complex.conj_I, neg_smul, smul_sub, sub_eq_add_neg]
    rw [this, h2, hs]
  rw [e1, e2] at k2
  rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm Lᴴ L] at k1
  have a1 : (ev ψ ((L + Lᴴ) * Y * (L + Lᴴ))).re + (ev ψ (-((L - Lᴴ) * Y * (L - Lᴴ)))).re = 2 * (ev ψ (L * Y * Lᴴ + Lᴴ * Y * L)).re := by
    rw [← Complex.add_re, ← ev_add, show (L + Lᴴ) * Y * (L + Lᴴ) + -((L - Lᴴ) * Y * (L - Lᴴ)) = (2 : ℂ) • (L * Y * Lᴴ + Lᴴ * Y * L) by
      rw [two_smul]; noncomm_ring, ev_smul]; simp
  have a2 : (ev ψ ((L + Lᴴ) * (G + Gᴴ))).re + (ev ψ (-((L - Lᴴ) * (G - Gᴴ)))).re = 2 * (ev ψ (G * Lᴴ + Lᴴ * G)).re := by
    have h3 : (ev ψ (L * Gᴴ)).re = (ev ψ (G * Lᴴ)).re := by
      have := congrArg Complex.re (ev_conj ψ (G * Lᴴ))
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Complex.conj_re] at this; exact this
    rw [← Complex.add_re, ← ev_add, show (L + Lᴴ) * (G + Gᴴ) + -((L - Lᴴ) * (G - Gᴴ)) = (2 : ℂ) • (L * Gᴴ + Lᴴ * G) by
      rw [two_smul]; noncomm_ring, ev_smul, ev_add, ev_add, Complex.add_re, ← h3]; simp
  linarith
end op
end XYT
