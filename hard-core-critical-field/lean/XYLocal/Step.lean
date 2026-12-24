/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYLocal.Master
import XYLocal.Mat

/-!
# One finite step

From a lower bound `e₀` for `⟨K⟩ - ⟨m, Q₀ m⟩`, `Q₀ = r₀ M₀ D M₀`, to a better one for `Q = r M D M`, `r < r₀`.  Exact, no limit.
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace XYT
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- `r M D M` with the diagonal matrix `M` of the numbers `μ`. -/
noncomputable def Qm (r : ℝ) (μ : Λ → ℝ) (D : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ := Matrix.of fun x y => (r : ℂ) * μ x * D x y * μ y

omit [DecidableEq Λ] in
theorem Qm_mulVec (r : ℝ) (μ : Λ → ℝ) (D : Matrix Λ Λ ℂ) (f : Λ → ℂ) (x : Λ) :
    (Qm r μ D *ᵥ f) x = (r : ℂ) * μ x * (D *ᵥ fun y => (μ y : ℂ) * f y) x := by
  simp only [mulVec, dotProduct, Qm, of_apply, mul_sum]
  exact sum_congr rfl fun y _ => by ring
omit [DecidableEq Λ] in
theorem Qm_br (r : ℝ) (μ : Λ → ℝ) (D : Matrix Λ Λ ℂ) (f g : Λ → ℂ) :
    br (Qm r μ D) f g = (r : ℂ) * br D (fun y => (μ y : ℂ) * f y) (fun y => (μ y : ℂ) * g y) := by
  unfold br; simp only [dotProduct, Qm_mulVec, mul_sum, Pi.star_apply, star_mul', RCLike.star_def, Complex.conj_ofReal]
  exact sum_congr rfl fun y _ => by ring
omit [DecidableEq Λ] in
theorem Qm_psd {r : ℝ} (hr : 0 ≤ r) (μ : Λ → ℝ) {D : Matrix Λ Λ ℂ} (hD : D.PosSemidef) : (Qm r μ D).PosSemidef := by
  refine psd_of_br (IsHermitian.ext fun x y => ?_) fun u => ?_
  · simp only [Qm, of_apply, star_mul', RCLike.star_def, Complex.conj_ofReal]
    rw [← RCLike.star_def, hD.1.apply]; ring
  · rw [Qm_br, Complex.re_ofReal_mul]; exact mul_nonneg hr (br_nonneg hD _)

theorem cubic {g : ℝ} (hg : 0 ≤ g) : ∃ p : ℝ, 0 ≤ p ∧ p * (1 + p) ^ 2 = g := by
  have hc : ContinuousOn (fun p : ℝ => p * (1 + p) ^ 2) (Set.Icc 0 g) := by fun_prop
  obtain ⟨p, h1, h2⟩ := intermediate_value_Icc hg hc (show g ∈ Set.Icc _ _ from ⟨by simpa using hg, by
    show g ≤ g * (1 + g) ^ 2
    nlinarith [mul_nonneg hg hg, mul_nonneg hg (mul_nonneg hg hg)]⟩)
  exact ⟨p, h1.1, h2⟩

theorem br_diag (W : Λ → ℝ) (f : Λ → ℂ) : (br (diagonal fun x => (W x : ℂ)) f f).re = ∑ x, W x * Complex.normSq (f x) := by
  unfold br; rw [dotProduct, Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, RCLike.star_def, show conj (f x) * ((W x : ℂ) * f x) = (W x : ℂ) * (conj (f x) * f x) by ring,
    ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **One step.** -/
theorem step [Nonempty Λ] {B : Type} [Fintype B] {p q : B → Λ} (hpq : ∀ b, p b ≠ q b) (c : B → ℂ) {K : Op Λ}
    (hK : K = -∑ b, bo (c b) (p b) (q b)) {j : ℝ} (hj : 0 < j)
    (hstar : ∀ ψ : Cfg Λ → ℂ, nrm ψ = 1 → ∀ l : Λ → ℝ, (∀ x, 0 ≤ l x) →
      ∑ b, (l (p b) + l (q b)) * (ev ψ (bo (c b) (p b) (q b))).re ≤ j * ∑ x, l x)
    {D D' : Matrix Λ Λ ℂ} (hD : D.PosDef) (hD' : D'.PosDef) {N : ℝ} (hN : 0 < N) (hsum : D + D' = (N : ℂ) • (1 : Matrix Λ Λ ℂ))
    {s : Λ → ℝ} (hs : ∀ x, s x * s x = 1) (hsb : ∀ b, s (q b) = -s (p b))
    (hED : diagonal (fun x => (s x : ℂ)) * D * diagonal (fun x => (s x : ℂ)) = D')
    {W : Λ → ℝ} (hW : ∀ x, 0 ≤ W x) (hWD : (D - diagonal fun x => (W x : ℂ)).PosSemidef)
    {r₀ r : ℝ} (hr : 0 < r) (hrr : r ≤ r₀) {μ₀ : Λ → ℝ} (h0 : ∀ x, 0 < μ₀ x) (h1 : ∀ x, μ₀ x ≤ 1) {e₀ : ℝ}
    (hd : ∀ φ, nrm φ = 1 → e₀ ≤ Fq K (Qm r₀ μ₀ D) φ) :
    ∃ μ : Λ → ℝ, (∀ x, 0 < μ x ∧ μ x ≤ μ₀ x ∧ 1 / μ x ^ 2 ≤ 1 / μ₀ x ^ 2 + (r₀ - r) * (r / r₀) * (1 / Real.sqrt (j * r)) * (Real.sqrt (N / 2) / 2))
      ∧ ∀ φ, nrm φ = 1 → e₀ + (r₀ - r) / 2 * (∑ x, W x * μ x ^ 2 - Real.sqrt (j / r) * (trace (diagonal (fun x => (W x : ℂ)) * phiM D D')).re)
        ≤ Fq K (Qm r μ D) φ := by
  have hr0 : 0 < r₀ := hr.trans_le hrr
  have hWp : (diagonal fun x => (W x : ℂ)).PosSemidef := posSemidef_diagonal_iff.2 fun x => by rw [Complex.le_def]; simpa using hW x
  have hEE : diagonal (fun x => (s x : ℂ)) * diagonal (fun x => (s x : ℂ)) = (1 : Matrix Λ Λ ℂ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext x; exact_mod_cast hs x
  have hEH : (diagonal fun x => (s x : ℂ))ᴴ = diagonal fun x => (s x : ℂ) := by
    rw [diagonal_conjTranspose]; congr 1; funext x; simp
  have hWE : diagonal (fun x => (s x : ℂ)) * diagonal (fun x => (W x : ℂ)) * diagonal (fun x => (s x : ℂ)) = diagonal fun x => (W x : ℂ) := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext x
    have := hs x
    have h2 : (s x : ℂ) * s x = 1 := by exact_mod_cast this
    calc (s x : ℂ) * W x * s x = (s x * s x) * W x := by ring
      _ = _ := by rw [h2, one_mul]
  obtain ⟨Y, hY, hLy, hZE, hZb, hT1, hT2⟩ := exists_Y hD hD' hN hsum hEE hEH hED hWp hWE hWD
  have hG := phiM_pos hD hD'
  generalize phiM D D' = G at *
  -- the square root of `Y`
  obtain ⟨R, hRR, hRH⟩ : ∃ R : Matrix Λ Λ ℂ, R * R = Y ∧ Rᴴ = R :=
    ⟨CFC.sqrt Y, CFC.sqrt_mul_sqrt_self _ hY.nonneg, (CFC.sqrt_nonneg Y).posSemidef.1⟩
  have hZp : (G * Y * G).PosSemidef := by
    have := hY.mul_mul_conjTranspose_same G
    rwa [hG.1.eq] at this
  let z : Λ → ℝ := fun x => ((G * Y * G) x x).re
  have hz : ∀ x, 0 ≤ z x := fun x => (Complex.le_def.1 (hZp.diag_nonneg (i := x))).1
  have hzc : ∀ x, (G * Y * G) x x = (z x : ℂ) := fun x => Complex.ext rfl (Complex.le_def.1 (hZp.diag_nonneg (i := x))).2.symm
  -- the numbers
  have hjr : 0 < j * r := mul_pos hj hr
  have hq := Real.sqrt_pos.2 hjr
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 1 / Real.sqrt (j * r) := ⟨_, rfl⟩
  have hc0 : 0 < c₀ := hc₀ ▸ one_div_pos.2 hq
  let κ : ℝ := (r₀ - r) * r / (2 * r₀)
  have hκ : 0 ≤ κ := div_nonneg (mul_nonneg (by linarith) hr.le) (by linarith)
  choose P hP hP2 using fun x => cubic (g := κ * (c₀ * μ₀ x ^ 2 * z x)) (mul_nonneg hκ (mul_nonneg (mul_nonneg hc0.le (sq_nonneg _)) (hz x)))
  let μ : Λ → ℝ := fun x => μ₀ x / (1 + P x)
  have hP1 : ∀ x, 0 < 1 + P x := fun x => by linarith [hP x]
  have hμ : ∀ x, 0 < μ x := fun x => div_pos (h0 x) (hP1 x)
  have hμ0 : ∀ x, μ x ≤ μ₀ x := fun x => div_le_self (h0 x).le (by linarith [hP x])
  have hμμ : ∀ x, μ₀ x = (1 + P x) * μ x := fun x => (mul_div_cancel₀ _ (hP1 x).ne').symm
  refine ⟨μ, fun x => ⟨hμ x, hμ0 x, ?_⟩, ?_⟩
  · have e1 : 1 / μ x ^ 2 = (1 + P x) ^ 2 / μ₀ x ^ 2 := by simp only [μ]; rw [div_pow, one_div_div]
    have e2 : (1 + P x) ^ 2 ≤ 1 + 2 * (P x * (1 + P x) ^ 2) := by
      have := hP x
      nlinarith [mul_nonneg this this, mul_nonneg this (mul_nonneg this this)]
    have hm := pow_pos (h0 x) 2
    have hm0 := (h0 x).ne'
    have hr0' := hr0.ne'
    rw [e1, ← hc₀]
    calc (1 + P x) ^ 2 / μ₀ x ^ 2 ≤ (1 + 2 * (κ * (c₀ * μ₀ x ^ 2 * z x))) / μ₀ x ^ 2 := by rw [← hP2 x]; gcongr
      _ = 1 / μ₀ x ^ 2 + (r₀ - r) * (r / r₀) * c₀ * z x := by simp only [κ]; field_simp
      _ ≤ _ := by
          have : 0 ≤ (r₀ - r) * (r / r₀) * c₀ := mul_nonneg (mul_nonneg (by linarith) (div_pos hr hr0).le) hc0.le
          linarith [mul_le_mul_of_nonneg_left (hZb x) this]
  -- the modes
  let sc := Real.sqrt c₀
  have hsc : 0 < sc := Real.sqrt_pos.2 hc0
  have hsc2 : sc * sc = c₀ := Real.mul_self_sqrt hc0.le
  let a : Λ → Λ → ℂ := fun i x => (sc : ℂ) * (R * G) i x * μ x
  let t : Λ → Λ → ℂ := fun i x => ((1 / (sc * r) : ℝ) : ℂ) * ((1 / μ x : ℝ) : ℂ) * (D⁻¹ * R) x i
  have hQ := Qm_psd hr.le μ hD.posSemidef
  have hQt : ∀ i x, (Qm r μ D *ᵥ t i) x = ((1 / sc : ℝ) : ℂ) * μ x * R x i := fun i x => by
    rw [Qm_mulVec]
    have e1 : (fun y => (μ y : ℂ) * t i y) = ((1 / (sc * r) : ℝ) : ℂ) • fun y => (D⁻¹ * R) y i := by
      funext y
      have := (hμ y).ne'
      have h2 : (μ y : ℂ) * ((1 / μ y : ℝ) : ℂ) = 1 := by rw [← Complex.ofReal_mul, mul_one_div_cancel this, Complex.ofReal_one]
      simp only [t, Pi.smul_apply, smul_eq_mul]
      calc _ = ((μ y : ℂ) * ((1 / μ y : ℝ) : ℂ)) * (((1 / (sc * r) : ℝ) : ℂ) * (D⁻¹ * R) y i) := by ring
        _ = _ := by rw [h2, one_mul]
    have e2 : (D *ᵥ fun y => (D⁻¹ * R) y i) x = R x i := by
      show (D * (D⁻¹ * R)) x i = _
      rw [← mul_assoc, pd_mul_inv hD, one_mul]
    rw [e1, mulVec_smul, Pi.smul_apply, e2, smul_eq_mul]
    have e3 : (r : ℂ) * ((1 / (sc * r) : ℝ) : ℂ) = ((1 / sc : ℝ) : ℂ) := by rw [← Complex.ofReal_mul]; congr 1; field_simp
    rw [← e3]; ring
  have hdm : ∀ x y, dmat a x y = (c₀ : ℂ) * μ x * μ y * (G * Y * G) x y := fun x y => by
    have e1 : (G * Y * G) x y = ∑ i, conj ((R * G) i x) * (R * G) i y := by
      have : G * Y * G = (R * G)ᴴ * (R * G) := by rw [conjTranspose_mul, hRH, hG.1.eq, ← hRR]; simp only [mul_assoc]
      rw [this]; simp only [mul_apply (M := (R * G)ᴴ), conjTranspose_apply, RCLike.star_def]
    unfold dmat; rw [of_apply, e1, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [a, map_mul, Complex.conj_ofReal]
    rw [← hsc2]; push_cast; ring
  have hlam : ∀ x, lam a x = c₀ * μ x ^ 2 * z x := fun x => by
    have h2 := dmat_diag a x
    rw [hdm, hzc] at h2
    have h3 : ((c₀ * μ x ^ 2 * z x : ℝ) : ℂ) = (lam a x : ℂ) := by rw [← h2]; push_cast; ring
    exact (Complex.ofReal_injective h3).symm
  have hoff : ∀ b, dmat a (p b) (q b) = 0 := fun b => by
    have h2 := congrFun (congrFun hZE (p b)) (q b)
    rw [mul_diagonal, diagonal_mul, hsb] at h2
    have h3 : (s (p b) : ℂ) * s (p b) = 1 := by exact_mod_cast hs (p b)
    have h4 : (G * Y * G) (p b) (q b) = 0 := by
      have : (s (p b) : ℂ) * (G * Y * G) (p b) (q b) * ((-s (p b) : ℝ) : ℂ) = -((s (p b) : ℂ) * s (p b) * (G * Y * G) (p b) (q b)) := by push_cast; ring
      rw [this, h3, one_mul] at h2
      have h5 : (2 : ℂ) * (G * Y * G) (p b) (q b) = 0 := by rw [two_mul]; nth_rewrite 1 [← h2]; ring
      simpa using h5
    rw [hdm, h4, mul_zero]
  have hNN : ∀ y x, (∑ i, conj (a i y) * conj ((Qm r μ D *ᵥ t i) x)) + conj (∑ i, conj (a i x) * conj ((Qm r μ D *ᵥ t i) y))
      = if y = x then ((W x * μ x ^ 2 : ℝ) : ℂ) else 0 := fun y x => by
    have e1 : ∀ y x, ∑ i, conj (a i y) * conj ((Qm r μ D *ᵥ t i) x) = (μ y : ℂ) * μ x * (G * Y) y x := fun y x => by
      have : G * Y = (R * G)ᴴ * Rᴴ := by rw [conjTranspose_mul, hRH, hG.1.eq, ← hRR]; simp only [mul_assoc]
      rw [this, mul_apply, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hQt]
      simp only [a, map_mul, Complex.conj_ofReal, conjTranspose_apply (R * G), conjTranspose_apply R, RCLike.star_def]
      have e3 : (sc : ℂ) * ((1 / sc : ℝ) : ℂ) = 1 := by rw [← Complex.ofReal_mul, mul_one_div_cancel hsc.ne', Complex.ofReal_one]
      calc _ = ((sc : ℂ) * ((1 / sc : ℝ) : ℂ)) * ((μ y : ℂ) * μ x * (conj ((R * G) i y) * conj (R x i))) := by ring
        _ = _ := by rw [e3, one_mul]
    have e2 : conj ((G * Y) x y) = (Y * G) y x := by
      rw [← RCLike.star_def, ← conjTranspose_apply, conjTranspose_mul, hY.1.eq, hG.1.eq]
    rw [e1, e1, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, e2]
    have e4 := congrFun (congrFun hLy y) x
    rw [Matrix.add_apply, diagonal_apply] at e4
    by_cases h : y = x
    · subst h
      rw [if_pos rfl] at e4 ⊢
      calc _ = (μ y : ℂ) * μ y * ((G * Y) y y + (Y * G) y y) := by ring
        _ = _ := by rw [e4]; push_cast; ring
    · rw [if_neg h] at e4 ⊢
      calc _ = (μ y : ℂ) * μ x * ((G * Y) y x + (Y * G) y x) := by ring
        _ = _ := by rw [e4, mul_zero]
  have hnoise : ∑ i, (br (Qm r μ D) (t i) (t i)).re = 1 / (c₀ * r) * (trace (G * Y * G)).re := by
    rw [← hT1, ← Complex.re_sum, ← Complex.re_ofReal_mul]
    congr 1
    have e1 : trace (D⁻¹ * Y) = ∑ i, ∑ x, conj ((D⁻¹ * R) x i) * R x i := by
      have : trace (D⁻¹ * Y) = trace ((D⁻¹ * R)ᴴ * R) := by
        rw [conjTranspose_mul, hRH, hD.inv.1.eq, ← hRR, mul_assoc, trace_mul_comm R, mul_assoc]
      rw [this]; simp only [trace, diag_apply, mul_apply (M := (D⁻¹ * R)ᴴ), conjTranspose_apply, RCLike.star_def]
    rw [e1, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold br; rw [dotProduct, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [hQt, Pi.star_apply, RCLike.star_def]
    simp only [t, map_mul, Complex.conj_ofReal]
    have e2 : ((1 / (sc * r) : ℝ) : ℂ) * ((1 / μ x : ℝ) : ℂ) * ((1 / sc : ℝ) : ℂ) * (μ x : ℂ) = ((1 / (c₀ * r) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← hsc2]
      congr 1; have := (hμ x).ne'; field_simp
    rw [← e2]; ring
  -- the minimiser
  obtain ⟨ψ, hψ, hmin⟩ := exists_min K (Qm r μ D)
  refine fun φ hφ => le_trans ?_ (hmin φ hφ)
  have hM := master_var hpq c hK hQ hψ hmin a t hoff (fun x => W x * μ x ^ 2) hNN
  have hst := hstar ψ hψ (lam a) fun x => sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hT : (trace (G * Y * G)).re = ∑ x, z x := by simp only [trace, diag_apply, Complex.re_sum, z]
  have hlT : ∑ x, lam a x ≤ c₀ * ∑ x, z x := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [hlam, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hz x) ?_) hc0.le
    exact pow_le_one₀ (hμ x).le ((hμ0 x).trans (h1 x))
  have hT3 : (trace (diagonal (fun x => (W x : ℂ)) * G)).re = 2 * ∑ x, z x := by rw [← hT2, ← hT]; simp
  have w1 : ∀ X Y : ℝ, 0 < X → 0 < Y → X * X * (1 / (X * Y)) = X / Y := fun X Y hX hY => by field_simp
  have w2 : ∀ X Y : ℝ, 0 < X → 0 < Y → 1 / (1 / (X * Y) * (Y * Y)) = X / Y := fun X Y hX hY => by field_simp
  have k1 : j * c₀ = Real.sqrt (j / r) := by
    have h2 := w1 _ _ (Real.sqrt_pos.2 hj) (Real.sqrt_pos.2 hr)
    rw [Real.mul_self_sqrt hj.le] at h2
    rw [hc₀, Real.sqrt_div' _ hr.le, Real.sqrt_mul hj.le]; exact h2
  have k2 : 1 / (c₀ * r) = Real.sqrt (j / r) := by
    have h2 := w2 _ _ (Real.sqrt_pos.2 hj) (Real.sqrt_pos.2 hr)
    rw [Real.mul_self_sqrt hr.le] at h2
    rw [hc₀, Real.sqrt_div' _ hr.le, Real.sqrt_mul hj.le]; exact h2
  rw [hnoise, hT, k2] at hM
  have hcost : j * ∑ x, lam a x ≤ Real.sqrt (j / r) * ∑ x, z x := by
    rw [← k1, mul_assoc]; exact mul_le_mul_of_nonneg_left hlT hj.le
  -- the comparison of the two forms
  let m := ord ψ
  let v : Λ → ℂ := fun x => (μ x : ℂ) * m x
  let y : Λ → ℂ := fun x => (P x : ℂ) * v x
  have hPl : ∀ x, P x = κ * lam a x := fun x => by
    have h2 := hP2 x
    have h3 := (hP1 x).ne'
    rw [hlam]; simp only [μ]
    rw [div_pow]; field_simp; linarith
  have c1 : (br (Qm r₀ μ₀ D) m m).re = r₀ * ((br D v v).re + 2 * (br D y v).re + (br D y y).re) := by
    have : (fun x => (μ₀ x : ℂ) * m x) = v + y := by
      funext x; simp only [v, y, Pi.add_apply]; rw [hμμ x]; push_cast; ring
    rw [Qm_br, this, Complex.re_ofReal_mul]
    simp only [br_addL, br_addR, Complex.add_re]
    rw [br_re_symm hD.1 v y]; ring
  have c2 : (br (Qm r μ D) m m).re = r * (br D v v).re := by rw [Qm_br, Complex.re_ofReal_mul]
  have c3 : 2 * r₀ * (br D y v).re = (r₀ - r) * (∑ x, (lam a x : ℂ) * (conj ((Qm r μ D *ᵥ m) x) * m x)).re := by
    have e1 : (br D y v).re = κ * ∑ x, lam a x * (conj (v x) * (D *ᵥ v) x).re := by
      unfold br; rw [dotProduct, Complex.re_sum, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      simp only [y, Pi.star_apply, RCLike.star_def, map_mul, Complex.conj_ofReal]
      rw [mul_assoc, Complex.re_ofReal_mul, hPl]; ring
    have e2 : (∑ x, (lam a x : ℂ) * (conj ((Qm r μ D *ᵥ m) x) * m x)).re = r * ∑ x, lam a x * (conj (v x) * (D *ᵥ v) x).re := by
      rw [Complex.re_sum, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [Qm_mulVec, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.re_ofReal_mul]
      have e3 : (r : ℂ) * μ x * conj ((D *ᵥ v) x) * m x = (r : ℂ) * conj (conj (v x) * (D *ᵥ v) x) := by
        simp only [v, map_mul, Complex.conj_conj]; ring
      show lam a x * ((r : ℂ) * μ x * conj ((D *ᵥ v) x) * m x).re = _
      rw [e3, Complex.re_ofReal_mul, Complex.conj_re]; ring
    rw [e1, e2]; simp only [κ]; field_simp
  have c4 := br_nonneg hWD v
  rw [br_subM, Complex.sub_re, br_diag] at c4
  have c5 : ∑ x, W x * Complex.normSq (v x) = ∑ x, W x * μ x ^ 2 * Complex.normSq (ord ψ x) := sum_congr rfl fun x _ => by
    simp only [v, m]; rw [Complex.normSq_mul, Complex.normSq_ofReal]; ring
  rw [c5] at c4
  have c6 := br_nonneg hD.posSemidef y
  have c7 := hd ψ hψ
  unfold Fq at c7 ⊢
  change e₀ ≤ (ev ψ K).re - (br (Qm r₀ μ₀ D) m m).re at c7
  change _ ≤ (ev ψ K).re - (br (Qm r μ D) m m).re
  rw [c1] at c7; rw [c2, hT3]
  have c8 : (r₀ - r) * (∑ x, W x * μ x ^ 2) ≤ (r₀ - r) * (2 * ∑ x, W x * μ x ^ 2 * Complex.normSq (ord ψ x)
      + 2 * (∑ x, (lam a x : ℂ) * (conj ((Qm r μ D *ᵥ m) x) * m x)).re + 2 * (Real.sqrt (j / r) * ∑ x, z x)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    change _ ≤ _ + _ + 2 * (∑ x, (lam a x : ℂ) * (conj ((Qm r μ D *ᵥ m) x) * m x)).re + _ at hM
    linarith
  have c9 := mul_le_mul_of_nonneg_left c4 (show 0 ≤ r₀ - r by linarith)
  have c10 := mul_nonneg hr0.le c6
  first
    | linarith
    | nlinarith
end XYT
