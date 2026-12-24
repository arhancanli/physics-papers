/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Flux.Def

/-!
# Geometry on the unit sphere: one bond and one closed loop of four bonds
-/

open scoped Real InnerProductSpace ComplexConjugate

namespace QFlux

lemma chord {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π) (hb0 : 0 < b) :
    Real.sin b * a ≤ Real.sin a * b := by
  have hc : ConcaveOn ℝ (Set.Icc 0 π) Real.sin := strictConcaveOn_sin_Icc.concaveOn
  have m0 : (0 : ℝ) ∈ Set.Icc 0 π := ⟨le_rfl, Real.pi_pos.le⟩
  have mb : b ∈ Set.Icc 0 π := ⟨hb0.le, hb⟩
  have p1 : 0 ≤ 1 - a / b := by rw [sub_nonneg, div_le_one hb0]; exact hab
  have p2 : 0 ≤ a / b := by positivity
  have h := hc.2 m0 mb p1 p2 (by ring)
  have e : (1 - a / b) • (0 : ℝ) + (a / b) • b = a := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e] at h
  simp only [Real.sin_zero, smul_eq_mul, mul_zero, zero_add] at h
  have h2 := mul_le_mul_of_nonneg_right h hb0.le
  calc Real.sin b * a = a / b * Real.sin b * b := by field_simp
    _ ≤ _ := h2

/-- `cos √u` lies above its tangent. -/
lemma tangent {w x : ℝ} (hw0 : 0 < w) (hwπ : w ≤ π) (hx : 0 ≤ x) :
    Real.cos w ≤ Real.cos x + Real.sin w / (2 * w) * (x ^ 2 - w ^ 2) := by
  set c := Real.sin w / (2 * w) with hc
  have hsw : 0 ≤ Real.sin w := Real.sin_nonneg_of_nonneg_of_le_pi hw0.le hwπ
  have hc0 : 0 ≤ c := by positivity
  let F : ℝ → ℝ := fun y => Real.cos y + c * y ^ 2
  have hF : ∀ y, HasDerivAt F (-Real.sin y + c * (2 * y)) y := by
    intro y
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    exact (Real.hasDerivAt_cos y).add (h2.const_mul c)
  have hcont : Continuous F := by fun_prop
  have hcw : ∀ y, c * (2 * y) = Real.sin w * y / w := by intro y; rw [hc]; field_simp
  have up1 : ∀ y, w ≤ y → y ≤ π → F w ≤ F y := by
    intro y h1 h2
    refine monotoneOn_of_deriv_nonneg (convex_Icc w π) hcont.continuousOn
      (fun z _ => (hF z).differentiableAt.differentiableWithinAt) ?_ ⟨le_rfl, hwπ⟩ ⟨h1, h2⟩ h1
    intro z hz
    rw [interior_Icc] at hz
    rw [(hF z).deriv, hcw]
    have := chord hw0.le hz.1.le hz.2.le (hw0.trans hz.1)
    have h3 : Real.sin z ≤ Real.sin w * z / w := by rwa [le_div_iff₀ hw0]
    linarith
  have key : F w ≤ F x := by
    rcases le_total x w with h | h
    · refine antitoneOn_of_deriv_nonpos (convex_Icc 0 w) hcont.continuousOn
        (fun z _ => (hF z).differentiableAt.differentiableWithinAt) ?_ ⟨hx, h⟩ ⟨hw0.le, le_rfl⟩ h
      intro z hz
      rw [interior_Icc] at hz
      rw [(hF z).deriv, hcw]
      have := chord hz.1.le hz.2.le hwπ hw0
      have h3 : Real.sin w * z / w ≤ Real.sin z := by rwa [div_le_iff₀ hw0]
      linarith
    · rcases le_total x π with h' | h'
      · exact up1 x h h'
      · refine (up1 π hwπ le_rfl).trans ?_
        have h4 : c * π ^ 2 ≤ c * x ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Real.pi_pos.le h' 2) hc0
        have h5 := Real.neg_one_le_cos x
        simp only [F, Real.cos_pi]; linarith
  simp only [F] at key
  linarith [mul_sub c (x ^ 2) (w ^ 2)]

/-- Hinge comparison: the third side of a spherical triangle is at most the third side of the
flat triangle with the same two sides `|α|`, `θ` and the same angle. -/
lemma hinge {θ α v : ℝ} (hv : |v| ≤ 1) (hw : α ^ 2 + θ ^ 2 + 2 * α * θ * v ≤ π ^ 2) :
    Real.cos √(α ^ 2 + θ ^ 2 + 2 * α * θ * v)
      ≤ Real.cos α * Real.cos θ - v * (Real.sin α * Real.sin θ) := by
  obtain ⟨hv1, hv2⟩ := abs_le.1 hv
  set u := α ^ 2 + θ ^ 2 + 2 * α * θ * v with hu
  have e1 : u = (1 + v) / 2 * (α + θ) ^ 2 + (1 - v) / 2 * (α - θ) ^ 2 := by rw [hu]; ring
  have e2 : Real.cos α * Real.cos θ - v * (Real.sin α * Real.sin θ)
      = (1 + v) / 2 * Real.cos (α + θ) + (1 - v) / 2 * Real.cos (α - θ) := by
    rw [Real.cos_add, Real.cos_sub]; ring
  have l1 : 0 ≤ (1 + v) / 2 := by linarith
  have l2 : 0 ≤ (1 - v) / 2 := by linarith
  have hu0 : 0 ≤ u := by rw [e1]; positivity
  rw [e2]
  rcases hu0.eq_or_lt with h0 | h0
  · rw [← h0, Real.sqrt_zero, Real.cos_zero]
    have a1 := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := α + θ)) l1
    have a2 := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := α - θ)) l2
    nlinarith
  · have hs : 0 < √u := Real.sqrt_pos.2 h0
    have hsq : √u ^ 2 = u := Real.sq_sqrt hu0
    have hsπ : √u ≤ π := Real.sqrt_le_iff.2 ⟨Real.pi_pos.le, hw⟩
    have a1 := mul_le_mul_of_nonneg_left (tangent hs hsπ (abs_nonneg (α + θ))) l1
    have a2 := mul_le_mul_of_nonneg_left (tangent hs hsπ (abs_nonneg (α - θ))) l2
    rw [Real.cos_abs, sq_abs, hsq] at a1 a2
    set c := Real.sin √u / (2 * √u)
    have e3 : (1 + v) / 2 * (c * ((α + θ) ^ 2 - u)) + (1 - v) / 2 * (c * ((α - θ) ^ 2 - u)) = 0 := by
      linear_combination (-c) * e1
    linarith [mul_add ((1 + v) / 2) (Real.cos (α + θ)) (c * ((α + θ) ^ 2 - u)),
      mul_add ((1 - v) / 2) (Real.cos (α - θ)) (c * ((α - θ) ^ 2 - u))]

/-- The angle between two unit vectors with inner product `z`. -/
noncomputable def ang (z : ℂ) : ℝ := Real.arccos z.re

/-- The part of the angle which is a phase (vertical part of the great circle arc). -/
noncomputable def bet (z : ℂ) : ℝ := ang z * (z.im / Real.sin (ang z))

lemma ang_conj (z : ℂ) : ang (conj z) = ang z := by simp [ang]
lemma bet_conj (z : ℂ) : bet (conj z) = -bet z := by simp [bet, ang_conj, neg_div]
lemma ang_nonneg (z : ℂ) : 0 ≤ ang z := Real.arccos_nonneg _

lemma re_im_bound {z : ℂ} (hz : ‖z‖ ≤ 1) : |z.re| ≤ 1 ∧ |z.im| ≤ Real.sin (ang z) := by
  have h1 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    have : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
    nlinarith
  refine ⟨(Complex.abs_re_le_norm z).trans hz, ?_⟩
  rw [ang, Real.sin_arccos]
  exact Real.abs_le_sqrt (by linarith)

lemma cos_ang {z : ℂ} (hz : ‖z‖ ≤ 1) : Real.cos (ang z) = z.re := by
  obtain ⟨h, -⟩ := re_im_bound hz
  exact Real.cos_arccos (abs_le.1 h).1 (abs_le.1 h).2

lemma ratio_le {z : ℂ} (hz : ‖z‖ ≤ 1) : |z.im / Real.sin (ang z)| ≤ 1 := by
  obtain ⟨-, h⟩ := re_im_bound hz
  rw [abs_div]
  exact div_le_one_of_le₀ (h.trans (le_abs_self _)) (abs_nonneg _)

lemma abs_bet_le {z : ℂ} (hz : ‖z‖ ≤ 1) : |bet z| ≤ ang z := by
  rw [bet, abs_mul, abs_of_nonneg (ang_nonneg z)]
  exact mul_le_of_le_one_right (ang_nonneg z) (ratio_le hz)

/-- One bond, with an additional phase `α`: the new angle is at most the length of the curve
which follows the great circle and turns the phase at constant speed. -/
lemma arc {z : ℂ} (hz : ‖z‖ ≤ 1) (α : ℝ) :
    ang (Complex.exp (α * Complex.I) * z) ^ 2 ≤ α ^ 2 + ang z ^ 2 + 2 * α * bet z := by
  obtain ⟨-, him⟩ := re_im_bound hz
  set v := z.im / Real.sin (ang z) with hv
  have hvs : v * Real.sin (ang z) = z.im := by
    rcases eq_or_ne (Real.sin (ang z)) 0 with h | h
    · rw [h] at him ⊢
      rw [mul_zero, abs_nonpos_iff.1 him]
    · rw [hv, div_mul_cancel₀ _ h]
  have hb : 2 * α * bet z = 2 * α * ang z * v := by rw [bet, ← hv]; ring
  rw [hb]
  rcases le_or_gt (α ^ 2 + ang z ^ 2 + 2 * α * ang z * v) (π ^ 2) with h | h
  · have hh := hinge (ratio_le hz) h
    have hre : (Complex.exp (α * Complex.I) * z).re
        = Real.cos α * Real.cos (ang z) - v * (Real.sin α * Real.sin (ang z)) := by
      rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_ang hz,
        ← hvs]
      ring
    have hu0 : 0 ≤ α ^ 2 + ang z ^ 2 + 2 * α * ang z * v := by
      obtain ⟨hv1, hv2⟩ := abs_le.1 (ratio_le hz)
      rw [← hv] at hv1 hv2
      have : α ^ 2 + ang z ^ 2 + 2 * α * ang z * v
        = (1 + v) / 2 * (α + ang z) ^ 2 + (1 - v) / 2 * (α - ang z) ^ 2 := by ring
      rw [this]
      have l1 : 0 ≤ (1 + v) / 2 := by linarith
      have l2 : 0 ≤ (1 - v) / 2 := by linarith
      positivity
    have h1 : ang (Complex.exp (α * Complex.I) * z)
        ≤ √(α ^ 2 + ang z ^ 2 + 2 * α * ang z * v) := by
      rw [ang, hre]
      refine (Real.arccos_le_arccos hh).trans ?_
      rw [Real.arccos_cos (Real.sqrt_nonneg _) (Real.sqrt_le_iff.2 ⟨Real.pi_pos.le, h⟩)]
    calc _ ≤ √(α ^ 2 + ang z ^ 2 + 2 * α * ang z * v) ^ 2 :=
          pow_le_pow_left₀ (ang_nonneg _) h1 2
      _ = _ := Real.sq_sqrt hu0
  · exact (pow_le_pow_left₀ (ang_nonneg _) (Real.arccos_le_pi _) 2).trans h.le

/-- Chord against arc: `θ² ≤ (π²/2)(1 - cos θ)`. -/
lemma ang_sq_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ang z ^ 2 ≤ π ^ 2 / 2 * (1 - z.re) := by
  have h0 := ang_nonneg z
  have hπ : ang z ≤ π := Real.arccos_le_pi _
  have h1 : 2 / π * (ang z / 2) ≤ Real.sin (ang z / 2) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have h2 : 1 - z.re = 2 * Real.sin (ang z / 2) ^ 2 := by
    rw [← cos_ang hz, Real.sin_sq_eq_half_sub]
    rw [show 2 * (ang z / 2) = ang z by ring]; ring
  have h3 : (2 / π * (ang z / 2)) ^ 2 ≤ Real.sin (ang z / 2) ^ 2 :=
    pow_le_pow_left₀ (by have := Real.pi_pos; positivity) h1 2
  rw [h2]
  calc ang z ^ 2 = π ^ 2 * (2 / π * (ang z / 2)) ^ 2 := by
        have := Real.pi_ne_zero; field_simp
    _ ≤ π ^ 2 * Real.sin (ang z / 2) ^ 2 := by gcongr
    _ = _ := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma ang_triangle {a b c : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    ang ⟪a, c⟫_ℂ ≤ ang ⟪a, b⟫_ℂ + ang ⟪b, c⟫_ℂ := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have key := InnerProductGeometry.angle_le_angle_add_angle a b c
  have e : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → InnerProductGeometry.angle x y = ang ⟪x, y⟫_ℂ := by
    intro x y hx hy
    rw [InnerProductGeometry.angle, hx, hy, mul_one, div_one, ang]
    rfl
  rwa [e a c ha hc, e a b ha hb, e b c hb hc] at key

/-- A curve on the unit sphere from `a` to `-a` has length at least `π` (four arcs). -/
lemma loop4 {a b c d : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) :
    π ≤ ang ⟪a, b⟫_ℂ + ang ⟪b, c⟫_ℂ + ang ⟪c, d⟫_ℂ + ang ⟪d, -a⟫_ℂ := by
  have ha' : ‖-a‖ = 1 := by rwa [norm_neg]
  have h1 := ang_triangle ha hb ha'
  have h2 := ang_triangle hb hc ha'
  have h3 := ang_triangle hc hd ha'
  have h4 : ang ⟪a, -a⟫_ℂ = π := by
    rw [ang, inner_neg_right, inner_self_eq_norm_sq_to_K, ha]; simp
  linarith

lemma inner_phase (s t : ℝ) (b c : E) :
    ⟪Complex.exp (s * Complex.I) • b, Complex.exp (t * Complex.I) • c⟫_ℂ
      = Complex.exp ((t - s : ℝ) * Complex.I) * ⟪b, c⟫_ℂ := by
  rw [inner_smul_left, inner_smul_right, ← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma norm_phase (t : ℝ) (b : E) : ‖Complex.exp (t * Complex.I) • b‖ = ‖b‖ := by
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- One plaquette with corners `a b c d` (counterclockwise) and phases `t₁ : a → b`, `t₂ : b → c`,
`t₃ : d → c`, `t₄ : a → d`.  If the extra phase `α` per bond brings the phase of the loop to `-1`,
the four angles add up to at least `π`. -/
lemma plaquette {a b c d : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (t₁ t₂ t₃ t₄ α : ℝ)
    (h : Complex.exp ((4 * α + (t₁ + t₂ - t₃ - t₄) : ℝ) * Complex.I) = -1) :
    π ≤ ang (Complex.exp (α * Complex.I) * ⟪a, Complex.exp (t₁ * Complex.I) • b⟫_ℂ)
      + ang (Complex.exp (α * Complex.I) * ⟪b, Complex.exp (t₂ * Complex.I) • c⟫_ℂ)
      + ang (Complex.exp (α * Complex.I) * conj ⟪d, Complex.exp (t₃ * Complex.I) • c⟫_ℂ)
      + ang (Complex.exp (α * Complex.I) * conj ⟪a, Complex.exp (t₄ * Complex.I) • d⟫_ℂ) := by
  have key := loop4 (a := a) (b := Complex.exp ((α + t₁ : ℝ) * Complex.I) • b)
    (c := Complex.exp ((2 * α + t₁ + t₂ : ℝ) * Complex.I) • c)
    (d := Complex.exp ((3 * α + t₁ + t₂ - t₃ : ℝ) * Complex.I) • d) ha
    (by rwa [norm_phase]) (by rwa [norm_phase]) (by rwa [norm_phase])
  have e0 : ∀ (t : ℝ) (x y : E), ⟪x, Complex.exp (t * Complex.I) • y⟫_ℂ
      = Complex.exp (t * Complex.I) * ⟪x, y⟫_ℂ := fun t x y => inner_smul_right _ _ _
  have ec : ∀ (t : ℝ) (x y : E), conj ⟪x, Complex.exp (t * Complex.I) • y⟫_ℂ
      = Complex.exp ((-t : ℝ) * Complex.I) * ⟪y, x⟫_ℂ := by
    intro t x y
    rw [inner_conj_symm, inner_smul_left, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have em : ∀ (s t : ℝ) (z : ℂ), Complex.exp (s * Complex.I) * (Complex.exp (t * Complex.I) * z)
      = Complex.exp ((s + t : ℝ) * Complex.I) * z := by
    intro s t z
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have e4 : -a = Complex.exp ((4 * α + (t₁ + t₂ - t₃ - t₄) : ℝ) * Complex.I) • a := by
    rw [h, neg_one_smul]
  rw [e4, inner_phase, inner_phase, inner_phase, e0] at key
  rw [e0, e0, ec, ec, em, em, em, em]
  have r1 : 2 * α + t₁ + t₂ - (α + t₁) = α + t₂ := by ring
  have r2 : 3 * α + t₁ + t₂ - t₃ - (2 * α + t₁ + t₂) = α + -t₃ := by ring
  have r3 : 4 * α + (t₁ + t₂ - t₃ - t₄) - (3 * α + t₁ + t₂ - t₃) = α + -t₄ := by ring
  rwa [r1, r2, r3] at key

/-- The inequality of one plaquette, summed form: `b` is the magnetic field, `s = ± 1`. -/
lemma plaquette_sq {a b c d : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (t₁ t₂ t₃ t₄ β s : ℝ) (n : ℤ) (hβ : β = t₁ + t₂ - t₃ - t₄ + 2 * π * n) (hs : s = 1 ∨ s = -1) :
    2 * π * (s * β) ≤ β ^ 2
      + 4 * (ang ⟪a, Complex.exp (t₁ * Complex.I) • b⟫_ℂ ^ 2
        + ang ⟪b, Complex.exp (t₂ * Complex.I) • c⟫_ℂ ^ 2
        + ang ⟪d, Complex.exp (t₃ * Complex.I) • c⟫_ℂ ^ 2
        + ang ⟪a, Complex.exp (t₄ * Complex.I) • d⟫_ℂ ^ 2)
      + 2 * (s * π - β) * (bet ⟪a, Complex.exp (t₁ * Complex.I) • b⟫_ℂ
        + bet ⟪b, Complex.exp (t₂ * Complex.I) • c⟫_ℂ
        - bet ⟪d, Complex.exp (t₃ * Complex.I) • c⟫_ℂ
        - bet ⟪a, Complex.exp (t₄ * Complex.I) • d⟫_ℂ) := by
  have hexp : Complex.exp ((4 * ((s * π - β) / 4) + (t₁ + t₂ - t₃ - t₄) : ℝ) * Complex.I) = -1 := by
    have e : ((4 * ((s * π - β) / 4) + (t₁ + t₂ - t₃ - t₄) : ℝ) : ℂ) * Complex.I
        = s * π * Complex.I + ((-n : ℤ) : ℂ) * (2 * π * Complex.I) := by
      rw [hβ]; push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rcases hs with rfl | rfl
    · simp [Complex.exp_pi_mul_I]
    · have : ((-1 : ℝ) : ℂ) * π * Complex.I = -(π * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have key := plaquette ha hb hc hd t₁ t₂ t₃ t₄ _ hexp
  set α := (s * π - β) / 4 with hα
  have hn : ∀ (x y : E) (t : ℝ), ‖x‖ = 1 → ‖y‖ = 1 → ‖⟪x, Complex.exp (t * Complex.I) • y⟫_ℂ‖ ≤ 1 := by
    intro x y t hx hy
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_phase, hx, hy, one_mul]
  have hnc : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖conj z‖ ≤ 1 := by intro z hz; rwa [RCLike.norm_conj]
  have q1 := arc (hn a b t₁ ha hb) α
  have q2 := arc (hn b c t₂ hb hc) α
  have q3 := arc (hnc _ (hn d c t₃ hd hc)) α
  have q4 := arc (hnc _ (hn a d t₄ ha hd)) α
  rw [ang_conj, bet_conj] at q3 q4
  set z₁ := ⟪a, Complex.exp (t₁ * Complex.I) • b⟫_ℂ
  set z₂ := ⟪b, Complex.exp (t₂ * Complex.I) • c⟫_ℂ
  set z₃ := ⟪d, Complex.exp (t₃ * Complex.I) • c⟫_ℂ
  set z₄ := ⟪a, Complex.exp (t₄ * Complex.I) • d⟫_ℂ
  set x₁ := ang (Complex.exp (α * Complex.I) * z₁)
  set x₂ := ang (Complex.exp (α * Complex.I) * z₂)
  set x₃ := ang (Complex.exp (α * Complex.I) * conj z₃)
  set x₄ := ang (Complex.exp (α * Complex.I) * conj z₄)
  have h1 : π ^ 2 ≤ (x₁ + x₂ + x₃ + x₄) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le key 2
  have h2 : (x₁ + x₂ + x₃ + x₄) ^ 2 ≤ 4 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) := by
    nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (x₁ - x₃), sq_nonneg (x₁ - x₄),
      sq_nonneg (x₂ - x₃), sq_nonneg (x₂ - x₄), sq_nonneg (x₃ - x₄)]
  have h3 : 16 * α ^ 2 = π ^ 2 - 2 * π * (s * β) + β ^ 2 := by
    have : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [hα]; linear_combination π ^ 2 * this
  have h4 : 8 * α = 2 * (s * π - β) := by rw [hα]; ring
  rw [← h4]
  nlinarith

end QFlux
