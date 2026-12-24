/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Measurement.Errors
import Measurement.Noise
import Measurement.Kernel

/-!
# The feedback (the basic inequality and the destroyed energy together, on the torus `(ℤ/L)³`)

Hypothesis `hop`: the operator inequality (op3) `H - E₀ ≥ J [2 Re ⟨f, Δ_A (S + R)⟩ - (1 + e₁) ⟨f, Δ_A f⟩]` for all functions `f`; `R_x` = terms with a broken block `x` plus a small term.
Hypothesis `hdest`: the measurement destroys at most `K ∑ γ_x` energy per unit of `s`, for every choice of modes with `Γ = 0` between neighbours.
**`feed`**: `⟨H⟩ - E₀ ≥ s { ½ J ∑ W (1 - 5/2 c s - r² - 4 c₁ r - 4 e - s) - J (1 + e₁)/(8c) T - K c (T + 1) }` for every `0 ≤ W ≤ Δ_A`, `T = ∑ W_x R_xx^{1/2}`.
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace EM
open EF (ev ev_add ev_sub ev_smul ev_one_nonneg rsm)
open XYT (Bond Site tip Lap nab nab_mulVec Lap_psd Lap_flip sg sg_sq sg_tip flip_pos flip_weight br br_nonneg pd_mul_inv pd_inv_mul)

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {L : ℕ} [NeZero L]

section mat
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]
/-- `W D⁻¹ W ≤ W` for `0 ≤ W ≤ D`. -/
theorem wdw {D : Matrix Λ Λ ℂ} (hD : D.PosDef) {W : Λ → ℝ} (hWD : (D - diagonal fun x => (W x : ℂ)).PosSemidef) (hW : ∀ x, 0 ≤ W x) :
    ((diagonal fun x => (W x : ℂ)) - (diagonal fun x => (W x : ℂ)) * D⁻¹ * diagonal fun x => (W x : ℂ)).PosSemidef := by
  obtain ⟨w, hw⟩ : ∃ w : Matrix Λ Λ ℂ, w = diagonal (fun x => (W x : ℂ)) := ⟨_, rfl⟩
  have wp : w.PosSemidef := by rw [hw]; exact posSemidef_diagonal_iff.2 fun x => by exact_mod_cast hW x
  rw [← hw] at hWD ⊢
  have wH := wp.1.eq
  have iH : (D⁻¹)ᴴ = D⁻¹ := hD.inv.1.eq
  refine XYT.psd_of_br ?_ fun u => ?_
  · unfold IsHermitian; rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, wH, iH, ← mul_assoc]
  · have h1 := br_nonneg hWD ((D⁻¹ * w) *ᵥ u)
    have h2 := br_nonneg wp ((1 - D⁻¹ * w) *ᵥ u)
    rw [XYT.br_mul] at h1 h2
    have e1 : (D⁻¹ * w)ᴴ * (D - w) * (D⁻¹ * w) = w * D⁻¹ * w - w * D⁻¹ * w * D⁻¹ * w := by
      rw [conjTranspose_mul, wH, iH, mul_sub, sub_mul]
      congr 1
      · calc w * D⁻¹ * D * (D⁻¹ * w) = w * (D⁻¹ * D) * (D⁻¹ * w) := by simp only [mul_assoc]
          _ = _ := by rw [pd_inv_mul hD, mul_one]; simp only [mul_assoc]
      · simp only [mul_assoc]
    have e2 : (1 - D⁻¹ * w)ᴴ * w * (1 - D⁻¹ * w) = (w - w * D⁻¹ * w) - (w * D⁻¹ * w - w * D⁻¹ * w * D⁻¹ * w) := by
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, wH, iH]
      simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc]
    rw [e1] at h1; rw [e2, XYT.br_subM, Complex.sub_re] at h2
    linarith
end mat

/-- The inequality (op3) puts the start of the semigroup into the cone. -/
theorem start_cone {S R : Site 3 L → Matrix n n ℂ} {A : Bond 3 L → ℝ} (hA : (Lap A).PosDef) (W : Site 3 L → ℝ) {H : Matrix n n ℂ} {J e₁ E₀ : ℝ}
    (hop : ∀ (f : Site 3 L → ℂ) (φ : n → ℂ), J * (2 * (∑ b : Bond 3 L, conj (f b.1 - Complex.exp (Complex.I * A b) * f (tip b)) *
        (ev φ (S b.1 + R b.1) - Complex.exp (Complex.I * A b) * ev φ (S (tip b) + R (tip b)))).re
      - (1 + e₁) * (∑ b : Bond 3 L, Complex.normSq (f b.1 - Complex.exp (Complex.I * A b) * f (tip b))) * (ev φ 1).re) ≤ (ev φ H).re - E₀ * (ev φ 1).re) :
    ((H - (E₀ : ℂ) • 1, fun x => ((-(J * W x / 2) : ℝ) : ℂ) • (S x + R x), 1) : Tr n (Site 3 L)) ∈
      Cone (n := n) (((J * (1 + e₁) / 4 : ℝ) : ℂ) • ((diagonal fun x => (W x : ℂ)) * (Lap A)⁻¹ * diagonal fun x => (W x : ℂ))) := by
  refine ⟨zero_le_one, fun g φ => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w : Matrix (Site 3 L) (Site 3 L) ℂ, w = diagonal (fun x => (W x : ℂ)) := ⟨_, rfl⟩
  have wH : wᴴ = w := by rw [hw, diagonal_conjTranspose]; congr 1; funext x; simp
  have iH : ((Lap A)⁻¹)ᴴ = (Lap A)⁻¹ := hA.inv.1.eq
  let av : Site 3 L → ℂ := fun x => ev φ (S x + R x)
  let f : Site 3 L → ℂ := (1 / 2 : ℂ) • ((Lap A)⁻¹ * w) *ᵥ g
  have h := hop f φ
  have k1 : ∑ b : Bond 3 L, conj (f b.1 - Complex.exp (Complex.I * A b) * f (tip b)) * (ev φ (S b.1 + R b.1) - Complex.exp (Complex.I * A b) * ev φ (S (tip b) + R (tip b)))
      = (1 / 2 : ℂ) * ∑ x, conj (g x) * (W x * av x) := by
    have e1 : ∀ u v : Site 3 L → ℂ, ∑ b : Bond 3 L, conj (u b.1 - Complex.exp (Complex.I * A b) * u (tip b)) * (v b.1 - Complex.exp (Complex.I * A b) * v (tip b)) = star u ⬝ᵥ (Lap A *ᵥ v) := fun u v => by
      unfold Lap
      rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, dotProduct]
      exact sum_congr rfl fun b _ => by rw [Pi.star_apply, nab_mulVec, nab_mulVec]; rfl
    have e2 := e1 f av
    refine e2.trans ?_
    have e3 : star f ⬝ᵥ (Lap A *ᵥ av) = (1 / 2 : ℂ) * (star g ⬝ᵥ (w *ᵥ av)) := by
      simp only [f]
      have hh : star (1 / 2 : ℂ) = 1 / 2 := by simp
      rw [star_smul, smul_dotProduct, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_mul, wH, iH, mul_assoc, pd_inv_mul hA, mul_one, smul_eq_mul, hh]
    rw [e3, dotProduct]; congr 1
    exact sum_congr rfl fun x _ => by rw [hw, mulVec_diagonal]; rfl
  have k2 : ∑ b : Bond 3 L, Complex.normSq (f b.1 - Complex.exp (Complex.I * A b) * f (tip b)) = 1 / 4 * (ev g (w * (Lap A)⁻¹ * w)).re := by
    have e1 : ∑ b : Bond 3 L, Complex.normSq (f b.1 - Complex.exp (Complex.I * A b) * f (tip b)) = (br (Lap A) f f).re := by
      rw [XYT.Lap_quad]; exact sum_congr rfl fun b _ => Complex.normSq_eq_norm_sq _
    have e3 : br (Lap A) f f = (1 / 4 : ℂ) * ev g (w * (Lap A)⁻¹ * w) := by
      simp only [f]
      have hh : conj (1 / 2 : ℂ) = 1 / 2 := by rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
      have : w * (Lap A)⁻¹ * Lap A * ((Lap A)⁻¹ * w) = w * (Lap A)⁻¹ * w := by rw [mul_assoc w, pd_inv_mul hA, mul_one, ← mul_assoc]
      rw [XYT.br_smulL, XYT.br_smulR, XYT.br_mul, conjTranspose_mul, wH, iH, this, hh]
      show (1 / 2 : ℂ) * (1 / 2 * ev g (w * (Lap A)⁻¹ * w)) = _
      ring
    rw [e1, e3, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  rw [k1, k2, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.re_sum] at h
  have k3 : ∑ x, (conj (g x) * ev φ (((-(J * W x / 2) : ℝ) : ℂ) • (S x + R x))).re = -(J / 2) * ∑ x, (conj (g x) * (W x * av x)).re := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [ev_smul, ← Complex.re_ofReal_mul]; congr 1; push_cast; ring
  rw [← hw]
  show 0 ≤ (ev φ (H - (E₀ : ℂ) • 1)).re + 2 * ∑ x, (conj (g x) * ev φ (((-(J * W x / 2) : ℝ) : ℂ) • (S x + R x))).re + 1 * (ev g (((J * (1 + e₁) / 4 : ℝ) : ℂ) • (w * (Lap A)⁻¹ * w))).re * (ev φ 1).re
  rw [k3, ev_sub, ev_smul, ev_smul, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  linarith

/-- **Measurement and feedback.** -/
theorem feed (hL : Even L) {S P R X1 X2 R2 : Site 3 L → Matrix n n ℂ} (hS : Spin S P) {A : Bond 3 L → ℝ} (hA : (Lap A).PosDef) {W : Site 3 L → ℝ}
    (hW : ∀ x, 0 ≤ W x) (hWD : (Lap A - diagonal fun x => (W x : ℂ)).PosSemidef) {H : Matrix n n ℂ} {J e₁ E₀ K c₁ e r c s : ℝ} (hJ : 0 ≤ J) (he0 : 0 ≤ e₁) (he1 : e₁ ≤ 1) (hK : 0 ≤ K)
    (hc₁ : 0 < c₁) (he : 0 < e) (hr : 0 < r) (hr1 : r ≤ 1) (hc : 0 < c) (hs : 0 ≤ s)
    (hR : ∀ x, R x = (1 - P x) * X1 x + X2 x * (1 - P x) + R2 x) (n1 : ∀ x, ‖X1 x‖ ≤ c₁) (n2 : ∀ x, ‖X2 x‖ ≤ c₁) (n3 : ∀ x, ‖R2 x‖ ≤ e)
    (hop : ∀ (f : Site 3 L → ℂ) (φ : n → ℂ), J * (2 * (∑ b : Bond 3 L, conj (f b.1 - Complex.exp (Complex.I * A b) * f (tip b)) *
        (ev φ (S b.1 + R b.1) - Complex.exp (Complex.I * A b) * ev φ (S (tip b) + R (tip b)))).re
      - (1 + e₁) * (∑ b : Bond 3 L, Complex.normSq (f b.1 - Complex.exp (Complex.I * A b) * f (tip b))) * (ev φ 1).re) ≤ (ev φ H).re - E₀ * (ev φ 1).re)
    {ψ : n → ℂ} (h1 : (ev ψ 1).re = 1) (hq : ∀ x, (ev ψ (1 - P x)).re ≤ r ^ 2)
    (hdest : ∀ a t : Site 3 L → Site 3 L → ℂ, Bi a t → (∀ x, ∑ m, t m x * a m x = 1 / 2) → (∀ b : Bond 3 L, Gam a b.1 (tip b) = 0 ∧ Gam a (tip b) b.1 = 0) →
      ∀ τ, 0 ≤ τ → (ev ψ (fl (Gen a S) τ (Gen a S H))).re ≤ K * ∑ x, (Gam a x x).re) :
    s * (1 / 2 * J * (1 - 5 / 2 * c * s - r ^ 2 - (4 * c₁ * r + 4 * e) - s) * ∑ x, W x - J * (1 + e₁) / (8 * c) * ∑ x, W x * Real.sqrt (Rx A x)
        - K * (c * (∑ x, W x * Real.sqrt (Rx A x) + 1))) ≤ (ev ψ H).re - E₀ := by
  have hD' := flip_pos hL A hA
  have hWD' := flip_weight hL A hWD
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = Fintype.card (Site 3 L) := ⟨_, rfl⟩
  have V1 : 1 ≤ V := by rw [hV]; exact_mod_cast Fintype.card_pos
  have V0 : 0 < V := by linarith
  have k0 : 0 ≤ J * (1 + e₁) / 4 := by positivity
  obtain ⟨a, t, hb, hb', g0, gx, hν⟩ := choice hA hD' (sg_sq hL) (Lap_flip hL A) hW hc (show 0 < 1 / V by positivity) k0
  have hν' : 2 * ∑ m, (ev (t m) (((J * (1 + e₁) / 4 : ℝ) : ℂ) • ((diagonal fun x => (W x : ℂ)) * (Lap A)⁻¹ * diagonal fun x => (W x : ℂ)))).re
      ≤ J * (1 + e₁) / 4 / (2 * c) * ∑ x, W x * Real.sqrt (Rx A x) := hν
  have gx' : ∀ x, (Gam a x x).re ≤ c * (W x * Real.sqrt (Rx A x) + 1 / V) := gx
  -- the cone
  have hcone := start_cone (S := S) (R := R) hA W hop
  have hwd := wdw hA hWD hW
  have hZ : (((J * (1 + e₁) / 4 : ℝ) : ℂ) • ((diagonal fun x => (W x : ℂ)) * (Lap A)⁻¹ * diagonal fun x => (W x : ℂ))).PosSemidef := by
    have h2 := hA.inv.posSemidef.mul_mul_conjTranspose_same (diagonal fun x => (W x : ℂ))
    have wH : (diagonal fun x : Site 3 L => (W x : ℂ))ᴴ = diagonal fun x => (W x : ℂ) := by rw [diagonal_conjTranspose]; congr 1; funext x; simp
    rw [wH] at h2
    exact h2.smul (by exact_mod_cast k0)
  have wp : (diagonal fun x : Site 3 L => (W x : ℂ)).PosSemidef := posSemidef_diagonal_iff.2 fun x => by exact_mod_cast hW x
  have hZW : ((diagonal fun x => (((1 / 2 : ℝ) * (J * W x) : ℝ) : ℂ)) - ((J * (1 + e₁) / 4 : ℝ) : ℂ) • ((diagonal fun x => (W x : ℂ)) * (Lap A)⁻¹ * diagonal fun x => (W x : ℂ))).PosSemidef := by
    have h2 := (hwd.smul (a := ((J * (1 + e₁) / 4 : ℝ) : ℂ)) (by exact_mod_cast k0)).add (wp.smul (a := ((J * (1 - e₁) / 4 : ℝ) : ℂ)) (by
      have : 0 ≤ J * (1 - e₁) / 4 := div_nonneg (mul_nonneg hJ (by linarith)) (by norm_num)
      exact_mod_cast this))
    convert h2 using 1
    have e3 : (diagonal fun x : Site 3 L => (((1 / 2 : ℝ) * (J * W x) : ℝ) : ℂ)) = ((J / 2 : ℝ) : ℂ) • diagonal fun x => (W x : ℂ) := by
      rw [← diagonal_smul]; congr 1; funext x; rw [Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [e3]; push_cast; module
  have hR' : (fun x => ((-(J * W x / 2) : ℝ) : ℂ) • (S x + R x)) = fun x => ((-(J * W x / 2) : ℝ) : ℂ) • (S x + ((1 - P x) * X1 x + X2 x * (1 - P x) + R2 x)) := funext fun x => by rw [hR]
  rw [hR'] at hcone
  have hbas := basic_err (W := fun x => J * W x) hS hb hb' hZ (fun x => mul_nonneg hJ (hW x)) (b := 1 / 2) (by norm_num) hZW hc₁ he hr hr1 n1 n2 n3 hcone h1 hq hs
  -- the destroyed energy
  have hγ : ∑ x, (Gam a x x).re ≤ c * (∑ x, W x * Real.sqrt (Rx A x) + 1) := by
    refine (sum_le_sum fun x _ => gx' x).trans (le_of_eq ?_)
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hV, mul_one_div_cancel V0.ne']
  have hdes : (ev ψ (fl (Gen a S) s H)).re ≤ (ev ψ H).re + K * (c * (∑ x, W x * Real.sqrt (Rx A x) + 1)) * s := by
    let RR : Matrix n n ℂ →L[ℝ] ℝ := ⟨⟨⟨fun X => (ev ψ X).re, fun X Y => by show (ev ψ (X + Y)).re = _; rw [ev_add, Complex.add_re]⟩, fun c X => by
      show (ev ψ (c • X)).re = c • (ev ψ X).re; rw [rsm, ev_smul, Complex.re_ofReal_mul]; rfl⟩, Complex.continuous_re.comp (ev_contX ψ)⟩
    have h2 : ∀ θ, HasDerivAt (fun θ => RR (fl (Gen a S) θ H)) (RR (Gen a S (fl (Gen a S) θ H))) θ := fun θ => RR.hasFDerivAt.comp_hasDerivAt θ (fl_path (Gen a S) H θ)
    have h3 : RR (fl (Gen a S) s H) - RR (fl (Gen a S) 0 H) ≤ K * (c * (∑ x, W x * Real.sqrt (Rx A x) + 1)) * (s - 0) := by
      refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 s) (fun θ _ => (h2 θ).continuousAt.continuousWithinAt) (fun θ _ => (h2 θ).differentiableAt.differentiableWithinAt)
        (fun θ hθ => ?_) 0 (Set.left_mem_Icc.2 hs) s (Set.right_mem_Icc.2 hs) hs
      rw [(h2 θ).deriv, ← fl_comm]
      rw [interior_Icc] at hθ
      exact (hdest a t hb hb' (fun b => ⟨g0 _ _ (sg_tip hL b), g0 _ _ (by rw [sg_tip, neg_neg])⟩) θ hθ.1.le).trans (mul_le_mul_of_nonneg_left hγ hK)
    rw [fl_zero, sub_zero] at h3
    have e4 : RR (fl (Gen a S) s H) = (ev ψ (fl (Gen a S) s H)).re := rfl
    have e5 : RR H = (ev ψ H).re := rfl
    rw [e4, e5] at h3; linarith
  rw [map_sub, fl_smul, fl_one, ev_sub, ev_smul, Complex.sub_re, Complex.re_ofReal_mul, h1, mul_one] at hbas
  -- the damping is small
  have hγ5 : ∀ x, (Gam a x x).re ≤ 5 * c := fun x => by
    have i1 := inv_diag hA hW hWD x
    have i2 := inv_diag hD' hW hWD' x
    have hWx : W x ≤ 12 := by
      have d1 := (Complex.le_def.1 (hWD.diag_nonneg (i := x))).1
      have d2 := (Complex.le_def.1 (hD'.posSemidef.diag_nonneg (i := x))).1
      rw [Matrix.sub_apply, diagonal_apply_eq, Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at d1
      rw [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at d2
      push_cast at d2; linarith
    have hRx : W x * Rx A x ≤ 1 := by unfold Rx; linarith [i1.2, i2.2]
    have hR0 : 0 ≤ Rx A x := by unfold Rx; linarith [i1.1, i2.1]
    have h4 : W x * Real.sqrt (Rx A x) ≤ 4 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [mul_pow, Real.sq_sqrt hR0]
      calc W x ^ 2 * Rx A x = W x * (W x * Rx A x) := by ring
        _ ≤ 12 * 1 := mul_le_mul hWx hRx (mul_nonneg (hW x) hR0) (by norm_num)
        _ ≤ 4 ^ 2 := by norm_num
    have h5 : 1 / V ≤ 1 := by rw [div_le_one V0]; exact V1
    calc _ ≤ c * (4 + 1) := (gx' x).trans (mul_le_mul_of_nonneg_left (add_le_add h4 h5) hc.le)
      _ = _ := by ring
  have hgain : ∀ x, J * W x * (1 - 5 / 2 * c * s - r ^ 2 - (4 * c₁ * r + 4 * e)) ≤ J * W x * (Real.exp (-((Gam a x x).re / 2 * s)) * (1 - r ^ 2) - (4 * c₁ * r + 4 * e)) := fun x => by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hJ (hW x))
    have h2 := Real.add_one_le_exp (-((Gam a x x).re / 2 * s))
    have h3 := mul_le_mul_of_nonneg_right (hγ5 x) hs
    have h4 : 0 ≤ 1 - r ^ 2 := by nlinarith
    have h5 : 0 ≤ (Gam a x x).re := by
      unfold Gam; rw [Complex.re_sum]
      exact sum_nonneg fun m _ => by rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]; exact Complex.normSq_nonneg _
    have h6 := mul_le_mul_of_nonneg_right h2 h4
    have h7 : 0 ≤ (Gam a x x).re * s * r ^ 2 := by positivity
    nlinarith
  have hg2 := sum_le_sum fun x (_ : x ∈ univ) => hgain x
  rw [← sum_mul, ← mul_sum] at hg2
  have hs2 := mul_le_mul_of_nonneg_left hg2 hs
  have hs3 := mul_le_mul_of_nonneg_left hν' hs
  rw [← mul_sum] at hbas
  have e9 : J * (1 + e₁) / 4 / (2 * c) = J * (1 + e₁) / (8 * c) := by rw [div_div]; congr 1; ring
  rw [e9] at hs3
  linarith
end EM

#print axioms EM.feed
