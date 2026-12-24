/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Measurement.Spin

/-!
# The basic inequality: one round of constant strength

`rho_pos`, `rho_one`, `rho_H`, `rho_smul`: `ρ_θ(X) = ⟨ψ, e^{θ Gen} X ψ⟩` is a state.
`vsol`: the operators `v_x(θ)` along the semigroup.  **`basic`**: if the triple `(H - E₀, -½ W_x (S_x + R_x), 1)` is in the cone, then
`Re ρ_s(H) - E₀ ≥ κ s` as soon as the rate `∑_x {S_x*, v_x(θ)}` + noise is at most `-κ` in every state `ρ_{s-θ}`.
-/

open Matrix Finset Filter Topology
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace EM
open EF

variable {n Λ U : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype Λ] [Fintype U] {a t : U → Λ → ℂ} {S P : Λ → Matrix n n ℂ}

/-- Operators as triples. -/
def inj : Matrix n n ℂ →L[ℝ] Tr n Λ := ContinuousLinearMap.inl ℝ (Matrix n n ℂ) ((Λ → Matrix n n ℂ) × ℝ)
theorem inj_ap (X : Matrix n n ℂ) : (inj X : Tr n Λ) = (X, 0, 0) := rfl

omit [Nonempty n] in
theorem Lg_inj (hb : Bi a t) (hb' : ∀ x, ∑ m, t m x * a m x = 1 / 2) (Z : Matrix Λ Λ ℂ) (X : Matrix n n ℂ) : (inj (Gen a S X) : Tr n Λ) = Lg a t S Z (inj X) := by
  refine Prod.ext ?_ (Prod.ext (funext fun x => ?_) ?_)
  · rw [Lg_u S Z hb hb']
    show Gen a S X = Gen a S X + ∑ x, ((0 : Matrix n n ℂ) * (S x)ᴴ + (S x)ᴴ * 0) + (0 : ℝ) • _
    rw [zero_smul, add_zero, sum_eq_zero fun x _ => by rw [zero_mul, mul_zero, add_zero], add_zero]
  · rw [Lg_v S Z hb hb']
    show (0 : Matrix n n ℂ) = Gen a S 0 + (0 : ℝ) • _
    rw [map_zero, zero_smul, add_zero]
  · rw [Lg_z]; rfl

/-- The semigroup on operators keeps positivity. -/
theorem Gen_pos (hb : Bi a t) (hb' : ∀ x, ∑ m, t m x * a m x = 1 / 2) {s : ℝ} (hs : 0 ≤ s) {X : Matrix n n ℂ} (hX : ∀ φ, 0 ≤ (ev φ X).re) (ψ : n → ℂ) :
    0 ≤ (ev ψ (fl (Gen a S) s X)).re := by
  have h1 : (inj X : Tr n Λ) ∈ Cone (n := n) (0 : Matrix Λ Λ ℂ) := by
    refine ⟨le_refl _, fun g φ => ?_⟩
    have h : val (0 : Matrix Λ Λ ℂ) (inj X : Tr n Λ) g φ = (ev φ X).re := by unfold val; simp [inj_ap, ev]
    rw [h]; exact hX φ
  have h2 := (Lg_tan a t S (PosSemidef.zero (n := Λ) (R := ℂ))).flow (Cone_closed _) hs h1
  have e := fl_inter (π := (inj : Matrix n n ℂ →L[ℝ] Tr n Λ)) (L := Gen a S) (M := Lg a t S 0) (fun v => Lg_inj hb hb' 0 v) s X
  have h4 : (inj (fl (Gen a S) s X) : Tr n Λ) ∈ Cone (n := n) (0 : Matrix Λ Λ ℂ) := by rw [e]; exact h2
  have h3 := h4.2 0 ψ
  have h : val (0 : Matrix Λ Λ ℂ) (inj (fl (Gen a S) s X) : Tr n Λ) 0 ψ = (ev ψ (fl (Gen a S) s X)).re := by unfold val; simp [inj_ap, ev]
  rwa [h] at h3

/-- The adjoint as a map. -/
def adjL : Matrix n n ℂ →L[ℝ] Matrix n n ℂ where
  toFun X := Xᴴ
  map_add' X Y := conjTranspose_add X Y
  map_smul' c X := by rw [RingHom.id_apply, rsm, rsm, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]
  cont := continuous_star
/-- Multiplication by a fixed operator, and by a complex number. -/
def mulL (R : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ where
  toFun X := R * X
  map_add' X Y := mul_add _ _ _
  map_smul' c X := mul_smul_comm _ _ _
  cont := continuous_const.mul continuous_id
def mulR (R : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ where
  toFun X := X * R
  map_add' X Y := add_mul _ _ _
  map_smul' c X := smul_mul_assoc _ _ _
  cont := continuous_id.mul continuous_const
def csm (c : ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ where
  toFun X := c • X
  map_add' X Y := smul_add _ _ _
  map_smul' r X := by rw [RingHom.id_apply, smul_comm]
  cont := continuous_id.const_smul c

omit [Nonempty n] in
theorem Gen_smul (c : ℂ) (X : Matrix n n ℂ) : Gen a S (c • X) = c • Gen a S X := by
  have h : c • X = (c • (1 : Matrix n n ℂ)) * X := by rw [smul_mul_assoc, one_mul]
  have h2 : ∀ Y : Matrix n n ℂ, Commute (c • (1 : Matrix n n ℂ)) Y := fun Y => (Commute.one_left Y).smul_left c
  rw [h, Gen_mulL a (fun x => h2 _) (fun x => h2 _), smul_mul_assoc, one_mul]
omit [Nonempty n] in
theorem fl_H (s : ℝ) (X : Matrix n n ℂ) : fl (Gen a S) s Xᴴ = (fl (Gen a S) s X)ᴴ := (fl_inter (π := adjL) (fun v => (Gen_H a S v).symm) s X).symm
omit [Nonempty n] in
theorem fl_smul (s : ℝ) (c : ℂ) (X : Matrix n n ℂ) : fl (Gen a S) s (c • X) = c • fl (Gen a S) s X := (fl_inter (π := csm c) (fun v => (Gen_smul c v).symm) s X).symm
omit [Nonempty n] in
theorem fl_one (s : ℝ) : fl (Gen a S) s 1 = 1 := by
  have h := fl_eigen (L := Gen a S) (v := (1 : Matrix n n ℂ)) (c := 0) (by rw [Gen_one, zero_smul]) s
  rwa [mul_zero, Real.exp_zero, one_smul] at h
omit [Nonempty n] in
theorem fl_mulL (s : ℝ) {R : Matrix n n ℂ} (h : ∀ x, Commute R (S x)) (h' : ∀ x, Commute R (S x)ᴴ) (X : Matrix n n ℂ) : fl (Gen a S) s (R * X) = R * fl (Gen a S) s X :=
  (fl_inter (π := mulL R) (fun v => (Gen_mulL a h h' v).symm) s X).symm
omit [Nonempty n] in
theorem fl_mulR (s : ℝ) {R : Matrix n n ℂ} (hR : Rᴴ = R) (h : ∀ x, Commute R (S x)) (h' : ∀ x, Commute R (S x)ᴴ) (X : Matrix n n ℂ) :
    fl (Gen a S) s (X * R) = fl (Gen a S) s X * R := (fl_inter (π := mulR R) (fun v => (Gen_mulR a hR h h' v).symm) s X).symm
omit [Nonempty n] in
theorem fl_S (hS : Spin S P) (s : ℝ) (c : ℂ) (x : Λ) : fl (Gen a S) s (c • S x) = Real.exp (-((Gam a x x).re / 2 * s)) • (c • S x) := by
  have h := fl_eigen (L := Gen a S) (v := c • S x) (c := -((Gam a x x).re / 2)) (by rw [Gen_smul, hS.Gen_S, rsm, rsm, smul_comm]) s
  rw [h]; congr 2; ring

/-- `∫₀^θ e^{-γτ/2} dτ`. -/
def Ce (γ θ : ℝ) : ℝ := ∫ τ in (0 : ℝ)..θ, Real.exp (-(γ / 2 * τ))
theorem Ce_deriv (γ θ : ℝ) : HasDerivAt (Ce γ) (Real.exp (-(γ / 2 * θ))) θ := by
  have hc : Continuous fun τ : ℝ => Real.exp (-(γ / 2 * τ)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
theorem Ce_zero (γ : ℝ) : Ce γ 0 = 0 := intervalIntegral.integral_same
theorem Ce_nonneg (γ : ℝ) {θ : ℝ} (h : 0 ≤ θ) : 0 ≤ Ce γ θ := intervalIntegral.integral_nonneg h fun _ _ => (Real.exp_pos _).le
theorem Ce_le {γ : ℝ} (hγ : 0 ≤ γ) {θ : ℝ} (h : 0 ≤ θ) : Ce γ θ ≤ θ := by
  have hc : Continuous fun τ : ℝ => Real.exp (-(γ / 2 * τ)) := by fun_prop
  have h1 := intervalIntegral.integral_mono_on h (hc.intervalIntegrable 0 θ) (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) (u := fun _ : ℝ => (1 : ℝ)) 0 θ)
    fun τ hτ => Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith) hτ.1))
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h1

variable (a S) (Z : Matrix Λ Λ ℂ) (v0 : Λ → Matrix n n ℂ)
/-- The operators `v_x(θ)`. -/
def vsol (θ : ℝ) (x : Λ) : Matrix n n ℂ := fl (Gen a S) θ (v0 x) + ∑ y, Ce (Gam a y y).re θ • (Z x y • S y)
variable {a S}

omit [Nonempty n] in
theorem flow_z (w : Tr n Λ) (θ : ℝ) : (fl (Lg a t S Z) θ w).2.2 = w.2.2 := by
  have h := fl_inter (L := Lg a t S Z) (M := (0 : ℝ →L[ℝ] ℝ)) (π := (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ (Matrix n n ℂ) ((Λ → Matrix n n ℂ) × ℝ)))
    (fun v => Lg_z S Z v) θ w
  have h2 : fl (0 : ℝ →L[ℝ] ℝ) θ w.2.2 = w.2.2 := by unfold fl; rw [smul_zero, NormedSpace.exp_zero]; rfl
  exact h.trans h2

omit [Nonempty n] in
theorem flow_v (hS : Spin S P) (hb : Bi a t) (hb' : ∀ x, ∑ m, t m x * a m x = 1 / 2) (u0 : Matrix n n ℂ) (θ : ℝ) (x : Λ) :
    (fl (Lg a t S Z) θ (u0, v0, 1)).2.1 x = vsol a S Z v0 θ x := by
  let π : Tr n Λ →L[ℝ] Matrix n n ℂ := (ContinuousLinearMap.proj x).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ (Matrix n n ℂ) ((Λ → Matrix n n ℂ) × ℝ)))
  have h1 : ∀ τ, HasDerivAt (fun τ => π (fl (Lg a t S Z) τ (u0, v0, 1))) (Gen a S (π (fl (Lg a t S Z) τ (u0, v0, 1))) + ∑ y, Z x y • S y) τ := fun τ => by
    have h := π.hasFDerivAt.comp_hasDerivAt τ (fl_path (Lg a t S Z) (u0, v0, 1) τ)
    refine h.congr_deriv ?_
    show (Lg a t S Z (fl (Lg a t S Z) τ (u0, v0, 1))).2.1 x = _
    rw [Lg_v S Z hb hb', flow_z, one_smul]; rfl
  have h2 : ∀ τ, HasDerivAt (fun τ => fl (Gen a S) (θ - τ) (π (fl (Lg a t S Z) τ (u0, v0, 1))) + ∑ y, Ce (Gam a y y).re (θ - τ) • (Z x y • S y)) 0 τ := fun τ => by
    have h3 := fl_along (Gen a S) θ (h1 τ)
    have h4 : HasDerivAt (fun τ => ∑ y, Ce (Gam a y y).re (θ - τ) • (Z x y • S y)) (∑ y, -(Real.exp (-((Gam a y y).re / 2 * (θ - τ)))) • (Z x y • S y)) τ := by
      refine HasDerivAt.fun_sum fun y _ => HasDerivAt.smul_const ?_ _
      exact ((Ce_deriv (Gam a y y).re (θ - τ)).comp τ ((hasDerivAt_id τ).const_sub θ)).congr_deriv (by rw [mul_neg, mul_one])
    refine (h3.add h4).congr_deriv ?_
    rw [add_sub_cancel_left, map_sum, ← sum_add_distrib]
    exact sum_eq_zero fun y _ => by rw [fl_S hS, ← add_smul, add_neg_cancel, zero_smul]
  have h5 := is_const_of_deriv_eq_zero (fun τ => (h2 τ).differentiableAt) (fun τ => (h2 τ).deriv) θ 0
  simp only [sub_self, sub_zero, fl_zero, Ce_zero, zero_smul, sum_const_zero, add_zero] at h5
  exact h5

/-- **The basic inequality.** -/
theorem basic (hS : Spin S P) (hZ : Z.PosSemidef) (hb : Bi a t) (hb' : ∀ x, ∑ m, t m x * a m x = 1 / 2) {u0 : Matrix n n ℂ}
    (h0 : ((u0, v0, 1) : Tr n Λ) ∈ Cone (n := n) Z) (ψ : n → ℂ) {s κ : ℝ} (hs : 0 ≤ s)
    (hκ : ∀ θ, 0 ≤ θ → θ ≤ s → (ev ψ (fl (Gen a S) (s - θ) (∑ x, (vsol a S Z v0 θ x * (S x)ᴴ + (S x)ᴴ * vsol a S Z v0 θ x)))).re + 2 * (∑ m, (ev (t m) Z).re) * (ev ψ 1).re ≤ -κ) :
    κ * s ≤ (ev ψ (fl (Gen a S) s u0)).re := by
  let w : ℝ → Tr n Λ := fun θ => fl (Lg a t S Z) θ (u0, v0, 1)
  let π : Tr n Λ →L[ℝ] Matrix n n ℂ := ContinuousLinearMap.fst ℝ _ _
  let R : Matrix n n ℂ →L[ℝ] ℝ := ⟨⟨⟨fun X => (ev ψ X).re, fun X Y => by show (ev ψ (X + Y)).re = _; rw [ev_add, Complex.add_re]⟩, fun c X => by
    show (ev ψ (c • X)).re = c • (ev ψ X).re; rw [rsm, ev_smul, Complex.re_ofReal_mul]; rfl⟩, Complex.continuous_re.comp (ev_contX ψ)⟩
  have R1 : R 1 = (ev ψ 1).re := rfl
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = 2 * ∑ m, (ev (t m) Z).re := ⟨_, rfl⟩
  have h1 : ∀ θ, HasDerivAt (fun θ => π (w θ)) (Gen a S (π (w θ)) + (∑ x, (vsol a S Z v0 θ x * (S x)ᴴ + (S x)ᴴ * vsol a S Z v0 θ x) + ν • (1 : Matrix n n ℂ))) θ := fun θ => by
    have h := π.hasFDerivAt.comp_hasDerivAt θ (fl_path (Lg a t S Z) (u0, v0, 1) θ)
    refine h.congr_deriv ?_
    show (Lg a t S Z (fl (Lg a t S Z) θ (u0, v0, 1))).1 = _
    rw [Lg_u S Z hb hb', flow_z, one_smul, ← hν, add_assoc]
    simp only [flow_v Z v0 hS hb hb']; rfl
  have h2 : ∀ θ, HasDerivAt (fun θ => R (fl (Gen a S) (s - θ) (π (w θ))))
      (R (fl (Gen a S) (s - θ) (∑ x, (vsol a S Z v0 θ x * (S x)ᴴ + (S x)ᴴ * vsol a S Z v0 θ x))) + ν * (ev ψ 1).re) θ := fun θ => by
    have h := R.hasFDerivAt.comp_hasDerivAt θ (fl_along (Gen a S) s (h1 θ))
    refine h.congr_deriv ?_
    rw [add_sub_cancel_left, map_add, map_add, map_smul, fl_one, map_smul, R1, smul_eq_mul]
  have h3 : R (fl (Gen a S) (s - s) (π (w s))) - R (fl (Gen a S) (s - 0) (π (w 0))) ≤ -κ * (s - 0) := by
    refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 s) (fun θ _ => (h2 θ).continuousAt.continuousWithinAt) (fun θ _ => (h2 θ).differentiableAt.differentiableWithinAt) (C := -κ)
      (fun θ hθ => ?_) 0 (Set.left_mem_Icc.2 hs) s (Set.right_mem_Icc.2 hs) hs
    rw [(h2 θ).deriv, hν]
    rw [interior_Icc] at hθ
    exact hκ θ hθ.1.le hθ.2.le
  have h4 : 0 ≤ R (π (w s)) := by
    have h := ((Lg_tan a t S hZ).flow (Cone_closed _) hs h0).2 0 ψ
    have e : val Z (w s) 0 ψ = R (π (w s)) := by
      show (ev ψ (w s).1).re + 2 * ∑ x, (conj ((0 : Λ → ℂ) x) * ev ψ ((w s).2.1 x)).re + (w s).2.2 * (ev (0 : Λ → ℂ) Z).re * (ev ψ 1).re = (ev ψ (w s).1).re
      simp [ev]
    rwa [← e]
  have h5 : π (w 0) = u0 := by show (fl (Lg a t S Z) 0 (u0, v0, 1)).1 = u0; rw [fl_zero]
  rw [sub_self, fl_zero, sub_zero, h5] at h3
  have h6 : R (fl (Gen a S) s u0) = (ev ψ (fl (Gen a S) s u0)).re := rfl
  rw [← h6]; linarith
end EM
