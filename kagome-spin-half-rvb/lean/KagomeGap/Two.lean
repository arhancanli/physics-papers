import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic

/-! Two projections (Lemma 6.1 of [HS] = Lemma 6.3 of Fannes, Nachtergaele, Werner), angles multiply (Lemma 6.2 of [HS]),
two metrics (the analytic half of Lemma 4.1 of the plain half paper = Lemma 6.3 of [HS]). Any complex inner product space. -/

namespace KagomeGap
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- an orthogonal projection: idempotent and symmetric -/
structure Proj (P : E →L[ℂ] E) : Prop where
  idem : ∀ x, P (P x) = P x
  symm : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ

/-- the example: the orthogonal projection onto a subspace -/
theorem proj_star (K : Submodule ℂ E) [K.HasOrthogonalProjection] : Proj K.starProjection where
  idem x := Submodule.starProjection_eq_self_iff.2 (K.starProjection_apply_mem x)
  symm x y := by simpa using K.starProjection_isSymmetric x y

theorem proj_one : Proj (1 : E →L[ℂ] E) := ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem Proj.norm_sq {P : E →L[ℂ] E} (h : Proj P) (x : E) : ‖P x‖ ^ 2 = (⟪x, P x⟫_ℂ).re := by
  have h1 : ⟪P x, P x⟫_ℂ = ⟪x, P x⟫_ℂ := by rw [h.symm, h.idem]
  rw [← h1]; exact (inner_self_eq_norm_sq (𝕜 := ℂ) (P x)).symm

theorem Proj.norm_le {P : E →L[ℂ] E} (h : Proj P) (x : E) : ‖P x‖ ≤ ‖x‖ := by
  have h1 := h.norm_sq x
  have h2 : (⟪x, P x⟫_ℂ).re ≤ ‖x‖ * ‖P x‖ := re_inner_le_norm (𝕜 := ℂ) x (P x)
  by_contra hc
  rw [not_le] at hc
  nlinarith [mul_pos (sub_pos.2 hc) (lt_of_le_of_lt (norm_nonneg x) hc)]

/-- `A P = P` gives `P A = P` -/
theorem Proj.left {A P : E →L[ℂ] E} (hA : Proj A) (hP : Proj P) (h : ∀ x, A (P x) = P x) (x : E) :
    P (A x) = P x := by
  refine ext_inner_right ℂ fun w => ?_
  rw [hP.symm, hA.symm, h, hP.symm]

theorem sum_le {A B P : E →L[ℂ] E} (hA : Proj A) (hB : Proj B) (hPB : ∀ x, P (B x) = P x)
    {c : ℝ} (hc : ‖A * B - P‖ ≤ c) {x : E} (hx : P x = 0) :
    ‖A x‖ ^ 2 + ‖B x‖ ^ 2 ≤ (1 + c) * ‖x‖ ^ 2 := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc
  have h0 : (A * B - P) (B x) = A (B x) := by
    change A (B (B x)) - P (B x) = A (B x)
    rw [hB.idem, hPB, hx, sub_zero]
  have h1 : ⟪A x, B x⟫_ℂ = ⟪A x, (A * B - P) (B x)⟫_ℂ := by rw [h0, ← hA.symm, hA.idem]
  have h2 : (⟪A x, B x⟫_ℂ).re ≤ c * (‖A x‖ * ‖B x‖) := by
    rw [h1]
    calc (⟪A x, (A * B - P) (B x)⟫_ℂ).re ≤ ‖A x‖ * ‖(A * B - P) (B x)‖ :=
          re_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ ‖A x‖ * (c * ‖B x‖) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
      _ = _ := by ring
  have h3 : ‖A x + B x‖ ^ 2 = ‖A x‖ ^ 2 + 2 * (⟪A x, B x⟫_ℂ).re + ‖B x‖ ^ 2 := norm_add_sq (𝕜 := ℂ) _ _
  have h4 : ‖A x‖ ^ 2 + ‖B x‖ ^ 2 ≤ ‖x‖ * ‖A x + B x‖ := by
    have h := re_inner_le_norm (𝕜 := ℂ) x (A x + B x)
    rw [inner_add_right, map_add] at h
    rw [hA.norm_sq, hB.norm_sq]; exact h
  have h5 : ‖A x + B x‖ ^ 2 ≤ (1 + c) * (‖A x‖ ^ 2 + ‖B x‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖A x‖ ‖B x‖) hc0
    rw [h3]; nlinarith
  have hS : 0 ≤ ‖A x‖ ^ 2 + ‖B x‖ ^ 2 := by positivity
  generalize ‖A x‖ ^ 2 + ‖B x‖ ^ 2 = S at *
  rcases hS.eq_or_lt with h | h
  · rw [← h]; positivity
  · refine le_of_mul_le_mul_right ?_ h
    calc S * S ≤ (‖x‖ * ‖A x + B x‖) * (‖x‖ * ‖A x + B x‖) := mul_self_le_mul_self hS h4
      _ = ‖x‖ ^ 2 * ‖A x + B x‖ ^ 2 := by ring
      _ ≤ ‖x‖ ^ 2 * ((1 + c) * S) := by gcongr
      _ = (1 + c) * ‖x‖ ^ 2 * S := by ring

theorem split_norm {A P : E →L[ℂ] E} (hA : Proj A) (hP : Proj P) (hAP : ∀ x, A (P x) = P x) (x : E) :
    ‖A x‖ ^ 2 = ‖A (x - P x)‖ ^ 2 + ‖P x‖ ^ 2 := by
  have h1 : A (x - P x) + P x = A x := by rw [map_sub, hAP, sub_add_cancel]
  have h2 : ⟪A (x - P x), P x⟫_ℂ = 0 := by
    rw [hA.symm, hAP, ← hP.symm, map_sub, hP.idem, sub_self, inner_zero_left]
  have h3 := norm_add_sq (𝕜 := ℂ) (A (x - P x)) (P x)
  rw [h1, h2] at h3
  simpa using h3

/-- **Two projections.** `(1 - A) + (1 - B) >= (1 - c)(1 - P)` if `P` lies below both and `|A B - P| <= c`. -/
theorem two {A B P : E →L[ℂ] E} (hA : Proj A) (hB : Proj B) (hP : Proj P) (hAP : ∀ x, A (P x) = P x)
    (hBP : ∀ x, B (P x) = P x) {c : ℝ} (hc : ‖A * B - P‖ ≤ c) (x : E) :
    (1 - c) * (‖x‖ ^ 2 - ‖P x‖ ^ 2) ≤ (‖x‖ ^ 2 - ‖A x‖ ^ 2) + (‖x‖ ^ 2 - ‖B x‖ ^ 2) := by
  have hy : P (x - P x) = 0 := by rw [map_sub, hP.idem, sub_self]
  have h := sum_le hA hB (hB.left hP hBP) hc hy
  have a := split_norm hA hP hAP x
  have b := split_norm hB hP hBP x
  have e : ‖x‖ ^ 2 = ‖x - P x‖ ^ 2 + ‖P x‖ ^ 2 := split_norm proj_one hP (fun _ => rfl) x
  rw [a, b, e]; linarith

/-- **Angles multiply.** `X, Y` overlap in two blocks with one free column between them. -/
theorem multiply {A : Type*} [NormedRing A] {X Y X₁ Y₂ R : A} (h1 : Y₂ * Y = Y) (h2 : Y₂ * X₁ = X₁ * Y₂)
    (h3 : X * X₁ = X) (h4 : R * X₁ = R) (h5 : R * Y = R) (h6 : Y₂ * R = R) (h7 : X * R = R) (h8 : R * R = R) :
    ‖X * Y - R‖ ≤ ‖X * Y₂ - R‖ * ‖X₁ * Y - R‖ := by
  have e : X * Y - R = (X * Y₂ - R) * (X₁ * Y - R) := by
    have a : X * Y₂ * (X₁ * Y) = X * Y := by
      calc X * Y₂ * (X₁ * Y) = X * (Y₂ * X₁) * Y := by noncomm_ring
        _ = (X * X₁) * (Y₂ * Y) := by rw [h2]; noncomm_ring
        _ = X * Y := by rw [h3, h1]
    have b : X * Y₂ * R = R := by rw [mul_assoc, h6, h7]
    have c : R * (X₁ * Y) = R := by rw [← mul_assoc, h4, h5]
    rw [sub_mul, mul_sub, mul_sub, a, b, c, h8]; abel
  rw [e]; exact norm_mul_le _ _

section Path
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- two metrics: `|J v|^2` and `q v`; in the metric `q` the two subspaces are perpendicular up to their intersection (`comm`) -/
theorem path (J : V →ₗ[ℂ] W) (q : V → ℝ) (U U' : Submodule ℂ V) {C₀ k : ℝ} (hC : 1 ≤ C₀) (hk : 0 < k)
    (hlo : ∀ v, k / C₀ * ‖J v‖ ^ 2 ≤ q v) (hhi : ∀ v, q v ≤ k * C₀ * ‖J v‖ ^ 2)
    (comm : ∀ v ∈ U', ∀ u ∈ U, ∃ w ∈ U ⊓ U', q (v - w) ≤ q (v - u))
    {v : V} (hv : v ∈ U') (ho : ∀ w ∈ U ⊓ U', ⟪J w, J v⟫_ℂ = 0) {u : V} (hu : u ∈ U) :
    ‖J v‖ ^ 2 ≤ C₀ ^ 2 * ‖J v - J u‖ ^ 2 := by
  obtain ⟨w, hw, h⟩ := comm v hv u hu
  have h0 : 0 < C₀ := by linarith
  have h1 : ‖J v‖ ^ 2 ≤ ‖J (v - w)‖ ^ 2 := by
    have e := norm_sub_sq (𝕜 := ℂ) (J v) (J w)
    rw [inner_eq_zero_symm.1 (ho w hw)] at e
    rw [map_sub, e]; simp
  have h2 := ((hlo (v - w)).trans h).trans (hhi (v - u))
  rw [map_sub J v u] at h2
  refine h1.trans (le_of_mul_le_mul_left ?_ (div_pos hk h0))
  refine h2.trans (le_of_eq ?_)
  field_simp

/-- **Lemma 4.1, the analytic half.** -/
theorem path_norm (J : V →ₗ[ℂ] W) (q : V → ℝ) (U U' : Submodule ℂ V)
    [(U.map J).HasOrthogonalProjection] [(U'.map J).HasOrthogonalProjection]
    [((U ⊓ U').map J).HasOrthogonalProjection] {C₀ k : ℝ} (hC : 1 ≤ C₀) (hk : 0 < k)
    (hlo : ∀ v, k / C₀ * ‖J v‖ ^ 2 ≤ q v) (hhi : ∀ v, q v ≤ k * C₀ * ‖J v‖ ^ 2)
    (comm : ∀ v ∈ U', ∀ u ∈ U, ∃ w ∈ U ⊓ U', q (v - w) ≤ q (v - u)) :
    ‖(U.map J).starProjection * (U'.map J).starProjection - ((U ⊓ U').map J).starProjection‖ ≤
      √(1 - 1 / C₀ ^ 2) := by
  have h0 : 0 < C₀ := by linarith
  have hX := proj_star (U.map J)
  have hY := proj_star (U'.map J)
  have hR := proj_star ((U ⊓ U').map J)
  have rX : ∀ z ∈ U.map J, (U.map J).starProjection z = z := fun z hz => Submodule.starProjection_eq_self_iff.2 hz
  have rY : ∀ z ∈ U'.map J, (U'.map J).starProjection z = z := fun z hz => Submodule.starProjection_eq_self_iff.2 hz
  have rR : ∀ z ∈ (U ⊓ U').map J, ((U ⊓ U').map J).starProjection z = z :=
    fun z hz => Submodule.starProjection_eq_self_iff.2 hz
  have mR := fun z => ((U ⊓ U').map J).starProjection_apply_mem z
  have mX := fun z => (U.map J).starProjection_apply_mem z
  have mY := fun z => (U'.map J).starProjection_apply_mem z
  have lX : (U ⊓ U').map J ≤ U.map J := Submodule.map_mono inf_le_left
  have lY : (U ⊓ U').map J ≤ U'.map J := Submodule.map_mono inf_le_right
  generalize (U.map J).starProjection = X at *
  generalize (U'.map J).starProjection = Y at *
  generalize ((U ⊓ U').map J).starProjection = R at *
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  have e : (X * Y - R) x = X (Y x - R x) := by
    change X (Y x) - R x = _
    rw [map_sub, rX _ (lX (mR x))]
  rw [e]
  obtain ⟨v, hv, hJ⟩ := Submodule.mem_map.1 ((U'.map J).sub_mem (mY x) (lY (mR x)))
  obtain ⟨u, hu, hJu⟩ := Submodule.mem_map.1 (mX (Y x - R x))
  have ho : ∀ w ∈ U ⊓ U', ⟪J w, J v⟫_ℂ = 0 := by
    intro w hw
    have hw' : J w ∈ (U ⊓ U').map J := Submodule.mem_map_of_mem hw
    rw [hJ, inner_sub_right, ← hY.symm, rY _ (lY hw'), ← hR.symm, rR _ hw', sub_self]
  have h1 := path J q U U' hC hk hlo hhi comm hv ho hu
  rw [hJ, hJu] at h1
  have h2 : ‖Y x - R x‖ ^ 2 = ‖Y x - R x - X (Y x - R x)‖ ^ 2 + ‖X (Y x - R x)‖ ^ 2 :=
    split_norm proj_one hX (fun _ => rfl) (Y x - R x)
  have h3 : ‖Y x - R x‖ ≤ ‖x‖ := by
    have a : Y x - R x = Y (x - R x) := by rw [map_sub, rY _ (lY (mR x))]
    have b : ‖x‖ ^ 2 = ‖x - R x‖ ^ 2 + ‖R x‖ ^ 2 := split_norm proj_one hR (fun _ => rfl) x
    rw [a]
    refine (hY.norm_le _).trans (abs_le_of_sq_le_sq' ?_ (norm_nonneg x)).2
    nlinarith [sq_nonneg ‖R x‖]
  have h4 : ‖X (Y x - R x)‖ ^ 2 ≤ (1 - 1 / C₀ ^ 2) * ‖Y x - R x‖ ^ 2 := by
    have : 1 / C₀ ^ 2 * ‖Y x - R x‖ ^ 2 ≤ ‖Y x - R x - X (Y x - R x)‖ ^ 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith
    linarith
  have h5 : 0 ≤ 1 - 1 / C₀ ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact one_le_pow₀ hC
  calc ‖X (Y x - R x)‖ ≤ √((1 - 1 / C₀ ^ 2) * ‖Y x - R x‖ ^ 2) := Real.le_sqrt_of_sq_le h4
    _ = √(1 - 1 / C₀ ^ 2) * ‖Y x - R x‖ := by rw [Real.sqrt_mul h5, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ _ := by gcongr
end Path
end KagomeGap
