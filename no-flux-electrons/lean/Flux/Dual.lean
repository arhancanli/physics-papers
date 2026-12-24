/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Flux.Main

/-!
# The largest multiplication operator below the covariant Laplacian

`max ∑ W` over `0 ≤ W ≤ Δ_A` equals the least energy of unit vectors.  The direction needed for the
expulsion of flux is the existence of `W` (`exists_weight`); the other one is `weight_le`.
-/

open scoped Real InnerProductSpace ComplexConjugate Topology

namespace QFlux

variable {L : ℕ} [NeZero L]

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Weak direction: `∑ W ≤ energy A ψ` for all unit vectors. -/
theorem weight_le [FiniteDimensional ℂ E] (A : Gauge L) (W : Site L → ℝ) (hW : IsLocalWeight A W)
    (ψ : Site L → E) (hψ : ∀ x, ‖ψ x‖ = 1) : ∑ x, W x ≤ energy A ψ := by
  let b := stdOrthonormalBasis ℂ E
  have h1 : ∑ x, W x = ∑ i, ∑ x, W x * ‖⟪b i, ψ x⟫_ℂ‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, b.sum_sq_norm_inner_right, hψ]; ring
  have h2 : energy A ψ = ∑ i, energy A fun x => ⟪b i, ψ x⟫_ℂ := by
    simp only [energy]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_add_distrib, ← b.sum_sq_norm_inner_right, ← b.sum_sq_norm_inner_right]
    simp only [inner_sub_right, inner_smul_right, smul_eq_mul]
  rw [h1, h2]
  exact Finset.sum_le_sum fun i _ => hW.2 _

lemma pert_inner {a b f : E} (ha : ⟪a, f⟫_ℂ = 0) (hb : ⟪b, f⟫_ℂ = 0) (hf : ‖f‖ = 1)
    (r s : ℝ) (p q e : ℂ) :
    ⟪(r : ℂ) • (a + p • f), e • ((s : ℂ) • (b + q • f))⟫_ℂ
      = (r * s : ℝ) * (⟪a, e • b⟫_ℂ + conj p * (e * q)) := by
  have hb' : ⟪f, b⟫_ℂ = 0 := by rw [← inner_conj_symm, hb, map_zero]
  have hff : ⟪f, f⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hf]; simp
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, ha, hb', hff,
    Complex.conj_ofReal]
  push_cast; ring

lemma pert_norm {a f : E} (ha : ‖a‖ = 1) (haf : ⟪a, f⟫_ℂ = 0) (hf : ‖f‖ = 1) (p : ℂ) :
    ‖a + p • f‖ ^ 2 = 1 + ‖p‖ ^ 2 := by
  rw [@norm_add_sq ℂ, inner_smul_right, haf, norm_smul, ha, hf]; simp

end

lemma bond_deriv (k c a b : ℝ) :
    HasDerivAt (fun u : ℝ => (√(1 + u * a))⁻¹ * (√(1 + u * b))⁻¹ * (k + u * c))
      (c - k * (a + b) / 2) 0 := by
  have h1 : ∀ a : ℝ, HasDerivAt (fun u : ℝ => (√(1 + u * a))⁻¹) (-(a / 2)) 0 := by
    intro a
    have h : HasDerivAt (fun u : ℝ => 1 + u * a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add 1
    have := (h.sqrt (by simp)).fun_inv (by simp)
    convert this using 1
    simp
  have h2 : HasDerivAt (fun u : ℝ => k + u * c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add k
  have := ((h1 a).fun_mul (h1 b)).fun_mul h2
  convert this using 1
  simp; ring

lemma deriv_nonpos {g : ℝ → ℝ} {D : ℝ} (h : HasDerivAt g D 0) (hg : ∀ u, 0 ≤ u → g u ≤ g 0) :
    D ≤ 0 := by
  have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 h).mono_left (nhdsGT_le_nhdsNE 0)
  refine le_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun t ht => ?_)
  have ht' : 0 < t := ht
  have := hg t ht'.le
  rw [zero_add, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-- The space in which the minimiser lives: one dimension more than there are sites. -/
abbrev Big (L : ℕ) := EuclideanSpace ℂ (Option (Site L))

lemma exists_min (A : Gauge L) : ∃ ψ : Site L → Big L, (∀ x, ‖ψ x‖ = 1) ∧
    ∀ φ : Site L → Big L, (∀ x, ‖φ x‖ = 1) → energy A ψ ≤ energy A φ := by
  have hK : IsCompact (Set.univ.pi fun _ : Site L => Metric.sphere (0 : Big L) 1) :=
    isCompact_univ_pi fun _ => isCompact_sphere _ _
  have hne : (Set.univ.pi fun _ : Site L => Metric.sphere (0 : Big L) 1).Nonempty :=
    ⟨fun _ => EuclideanSpace.single none 1, fun x _ => by simp⟩
  have hc : Continuous fun ψ : Site L → Big L => energy A ψ := by
    unfold energy; fun_prop
  obtain ⟨ψ, hψ, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
  refine ⟨ψ, fun x => by simpa using hψ x (Set.mem_univ x), fun φ hφ => hmin ?_⟩
  exact fun x _ => by simpa using hφ x

lemma exists_free (ψ : Site L → Big L) : ∃ f : Big L, ‖f‖ = 1 ∧ ∀ x, ⟪ψ x, f⟫_ℂ = 0 := by
  set K := Submodule.span ℂ (Set.range ψ) with hK
  have h1 : Module.finrank ℂ K < Module.finrank ℂ (Big L) := by
    refine (finrank_range_le_card (R := ℂ) ψ).trans_lt ?_
    rw [finrank_euclideanSpace, Fintype.card_option]; exact Nat.lt_succ_self _
  have h2 : K ≠ ⊤ := by
    intro h; rw [h, finrank_top] at h1; exact lt_irrefl _ h1
  have h3 : Kᗮ ≠ ⊥ := fun h => h2 ((Submodule.orthogonal_eq_bot_iff).1 h)
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  refine ⟨((‖f‖⁻¹ : ℝ) : ℂ) • f, ?_, fun x => ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hf0)]
  · rw [inner_smul_right, (Submodule.mem_orthogonal K f).1 hf _
      (Submodule.subset_span (Set.mem_range_self x)), mul_zero]

/-- Strong direction: there is a multiplication operator `0 ≤ W ≤ Δ_A` whose sum is the energy of
a family of unit vectors. -/
theorem exists_weight (A : Gauge L) : ∃ W : Site L → ℝ, IsLocalWeight A W ∧
    ∃ ψ : Site L → Big L, (∀ x, ‖ψ x‖ = 1) ∧ ∑ x, W x = energy A ψ := by
  obtain ⟨ψ, hψ, hmin⟩ := exists_min A
  obtain ⟨f, hf, hψf⟩ := exists_free ψ
  let kh : Site L → ℝ := fun x => (zh A ψ x).re
  let kv : Site L → ℝ := fun x => (zv A ψ x).re
  have hkh : ∀ x, kh x ≤ 1 := fun x =>
    (Complex.re_le_norm _).trans (norm_inner_phase (hψ _) (hψ _) _)
  have hkv : ∀ x, kv x ≤ 1 := fun x =>
    (Complex.re_le_norm _).trans (norm_inner_phase (hψ _) (hψ _) _)
  let W : Site L → ℝ := fun x => (1 - kh x) + (1 - kh (x - (1, 0)))
    + ((1 - kv x) + (1 - kv (x - (0, 1))))
  have hWsum : ∀ g : Site L → ℝ, ∑ x, W x * g x
      = ∑ x, ((1 - kh x) * (g x + g (right x)) + (1 - kv x) * (g x + g (up x))) := by
    intro g
    have r1 := sum_right fun x => (1 - kh (x - (1, 0))) * g x
    have r2 := sum_up fun x => (1 - kv (x - (0, 1))) * g x
    simp only [right, up, add_sub_cancel_right] at r1 r2
    simp only [W, add_mul, mul_add, Finset.sum_add_distrib, right, up]
    rw [← r1, ← r2]
  refine ⟨W, ⟨fun x => ?_, fun v => ?_⟩, ψ, hψ, ?_⟩
  · have := hkh x; have := hkh (x - (1, 0)); have := hkv x; have := hkv (x - (0, 1))
    simp only [W]; linarith
  · -- second variation in the free direction
    let a : Site L → ℝ := fun x => ‖v x‖ ^ 2
    let ch : Site L → ℝ := fun x =>
      (conj (v x) * (Complex.exp (A.h x * Complex.I) * v (right x))).re
    let cv : Site L → ℝ := fun x =>
      (conj (v x) * (Complex.exp (A.v x * Complex.I) * v (up x))).re
    let g : ℝ → ℝ := fun u => ∑ x,
      ((√(1 + u * a x))⁻¹ * (√(1 + u * a (right x)))⁻¹ * (kh x + u * ch x)
        + (√(1 + u * a x))⁻¹ * (√(1 + u * a (up x)))⁻¹ * (kv x + u * cv x))
    have hder : HasDerivAt g (∑ x, ((ch x - kh x * (a x + a (right x)) / 2)
        + (cv x - kv x * (a x + a (up x)) / 2))) 0 :=
      HasDerivAt.fun_sum fun x _ => (bond_deriv _ _ _ _).fun_add (bond_deriv _ _ _ _)
    have hle : ∀ u, 0 ≤ u → g u ≤ g 0 := by
      intro u hu
      let φ : Site L → Big L := fun x =>
        (((√(1 + u * a x))⁻¹ : ℝ) : ℂ) • (ψ x + ((√u : ℂ) * v x) • f)
      have hp : ∀ x, 0 < 1 + u * a x := fun x => by positivity
      have hφ : ∀ x, ‖φ x‖ = 1 := by
        intro x
        have h1 : ‖ψ x + ((√u : ℂ) * v x) • f‖ = √(1 + u * a x) := by
          rw [← Real.sqrt_sq (norm_nonneg _), pert_norm (hψ x) (hψf x) hf, norm_mul, mul_pow,
            Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hu]
        rw [norm_smul, h1, Complex.norm_real, norm_inv, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), inv_mul_cancel₀ (Real.sqrt_pos.2 (hp x)).ne']
      have hz : ∀ (t : ℝ) (x y : Site L), (⟪φ x, Complex.exp (t * Complex.I) • φ y⟫_ℂ).re
          = (√(1 + u * a x))⁻¹ * (√(1 + u * a y))⁻¹
            * ((⟪ψ x, Complex.exp (t * Complex.I) • ψ y⟫_ℂ).re
              + u * (conj (v x) * (Complex.exp (t * Complex.I) * v y)).re) := by
        intro t x y
        have e : conj ((√u : ℂ) * v x) * (Complex.exp (t * Complex.I) * ((√u : ℂ) * v y))
            = (u : ℝ) * (conj (v x) * (Complex.exp (t * Complex.I) * v y)) := by
          have : (√u : ℂ) * (√u : ℂ) = (u : ℝ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hu]
          rw [map_mul, Complex.conj_ofReal, ← this]; ring
        simp only [φ]
        rw [pert_inner (hψf x) (hψf y) hf, e, Complex.re_ofReal_mul, Complex.add_re,
          Complex.re_ofReal_mul]
      have hm := hmin φ hφ
      rw [energy_eq A ψ hψ, energy_eq A φ hφ] at hm
      have e0 : g 0 = ∑ x, (kh x + kv x) := by simp [g]
      have e1 : g u = ∑ x, ((zh A φ x).re + (zv A φ x).re) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [zh, zv, hz, hz]; rfl
      have e2 : ∀ p q : Site L → ℝ, ∑ x, (2 * (1 - p x) + 2 * (1 - q x))
          = (∑ _x : Site L, (4 : ℝ)) - 2 * ∑ x, (p x + q x) := by
        intro p q
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [e2 (fun x => (zh A ψ x).re) (fun x => (zv A ψ x).re),
        e2 (fun x => (zh A φ x).re) (fun x => (zv A φ x).re)] at hm
      rw [e0, e1]; simp only [kh, kv]; linarith
    have hD := deriv_nonpos hder hle
    have hEv : energy A v = ∑ x, ((a x + a (right x) - 2 * ch x) + (a x + a (up x) - 2 * cv x)) := by
      have hb : ∀ (t : ℝ) (p q : ℂ), ‖p - Complex.exp (t * Complex.I) • q‖ ^ 2
          = ‖p‖ ^ 2 + ‖q‖ ^ 2 - 2 * (conj p * (Complex.exp (t * Complex.I) * q)).re := by
        intro t p q
        rw [@norm_sub_sq ℂ, norm_phase, RCLike.inner_apply, smul_eq_mul, mul_comm (conj p)]
        simp only [RCLike.re_to_complex]; ring
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hb, hb]
    rw [hWsum, hEv]
    have hfin : ∑ x, ((a x + a (right x) - 2 * ch x) + (a x + a (up x) - 2 * cv x))
        - ∑ x, ((1 - kh x) * (a x + a (right x)) + (1 - kv x) * (a x + a (up x)))
        = -2 * ∑ x, ((ch x - kh x * (a x + a (right x)) / 2)
          + (cv x - kv x * (a x + a (up x)) / 2)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    linarith
  · have h := hWsum fun _ => 1
    simp only [mul_one] at h
    rw [h, energy_eq A ψ hψ]
    exact Finset.sum_congr rfl fun x _ => by simp only [kh, kv]; ring

/-- Duality without gap: the largest `∑ W` with `0 ≤ W ≤ Δ_A` is attained, and it is the least
energy of unit vectors. -/
theorem weight_duality (A : Gauge L) : ∃ m : ℝ,
    IsGreatest {s | ∃ W, IsLocalWeight A W ∧ ∑ x, W x = s} m ∧
    IsLeast {s | ∃ ψ : Site L → Big L, (∀ x, ‖ψ x‖ = 1) ∧ energy A ψ = s} m := by
  obtain ⟨W, hW, ψ, hψ, h⟩ := exists_weight A
  refine ⟨∑ x, W x, ⟨⟨W, hW, rfl⟩, ?_⟩, ⟨⟨ψ, hψ, h.symm⟩, ?_⟩⟩
  · rintro _ ⟨W', hW', rfl⟩
    rw [h]; exact weight_le A W' hW' ψ hψ
  · rintro _ ⟨φ, hφ, rfl⟩
    exact weight_le A W hW φ hφ

/-- **Flux inequality, operator form** (the form used for the expulsion of flux). -/
theorem flux_weight (A : Gauge L) (B : Site L → ℝ) (hB : IsField A B) (k : ℤ)
    (hk : ∑ x, B x = 2 * π * k) : ∃ W : Site L → ℝ, IsLocalWeight A W ∧
    √|(k : ℝ)| ≤ √((∑ x, W x) / 2) + 1 / (2 * π) * √(∑ x, B x ^ 2) := by
  obtain ⟨W, hW, ψ, hψ, h⟩ := exists_weight A
  exact ⟨W, hW, by rw [h]; exact flux_inequality A B hB k hk ψ hψ⟩

/-- The same with two constants: `a ∑ W + κ ∑ B² ≥ |k| / (1/(2a) + 1/(4π²κ))`. -/
theorem flux_weight_energy (A : Gauge L) (B : Site L → ℝ) (hB : IsField A B) (k : ℤ)
    (hk : ∑ x, B x = 2 * π * k) {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ) :
    ∃ W : Site L → ℝ, IsLocalWeight A W ∧
    |(k : ℝ)| / (1 / (2 * a) + 1 / (4 * π ^ 2 * κ)) ≤ a * ∑ x, W x + κ * ∑ x, B x ^ 2 := by
  obtain ⟨W, hW, h⟩ := flux_weight A B hB k hk
  exact ⟨W, hW, two_constants (Finset.sum_nonneg fun x _ => hW.1 x)
    (Finset.sum_nonneg fun x _ => sq_nonneg _) ha hκ h⟩

end QFlux
