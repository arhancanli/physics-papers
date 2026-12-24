/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Flux.Arc

/-!
# The flux inequality on the torus
-/

open scoped Real InnerProductSpace ComplexConjugate

namespace QFlux

variable {L : ℕ} [NeZero L]

lemma sum_right (f : Site L → ℝ) : ∑ x, f (right x) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight ((1, 0) : Site L)) f

lemma sum_up (f : Site L → ℝ) : ∑ x, f (up x) = ∑ x, f x :=
  Equiv.sum_comp (Equiv.addRight ((0, 1) : Site L)) f

omit [NeZero L] in
lemma up_right (x : Site L) : up (right x) = right (up x) := by
  simp only [up, right]; exact add_right_comm _ _ _

/-- The curl of a gauge field has total flux zero. -/
lemma sum_curl (A : Gauge L) : ∑ x, curl A x = 0 := by
  simp only [curl, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_right A.v, sum_up A.h]; ring

/-- The total flux of a magnetic field is `2π` times an integer. -/
theorem flux_quantised (A : Gauge L) (B : Site L → ℝ) (hB : IsField A B) :
    ∃ k : ℤ, ∑ x, B x = 2 * π * k := by
  choose n hn using hB
  refine ⟨∑ x, n x, ?_⟩
  simp only [hn, Finset.sum_add_distrib, sum_curl]
  rw [← Finset.mul_sum]; push_cast; ring

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Inner product across the bond `x → right x`. -/
noncomputable def zh (A : Gauge L) (ψ : Site L → E) (x : Site L) : ℂ :=
  ⟪ψ x, Complex.exp (A.h x * Complex.I) • ψ (right x)⟫_ℂ

/-- Inner product across the bond `x → up x`. -/
noncomputable def zv (A : Gauge L) (ψ : Site L → E) (x : Site L) : ℂ :=
  ⟪ψ x, Complex.exp (A.v x * Complex.I) • ψ (up x)⟫_ℂ

lemma norm_inner_phase {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (t : ℝ) :
    ‖⟪a, Complex.exp (t * Complex.I) • b⟫_ℂ‖ ≤ 1 := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_phase, ha, hb, one_mul]

lemma bond_eq {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (t : ℝ) :
    ‖a - Complex.exp (t * Complex.I) • b‖ ^ 2
      = 2 * (1 - (⟪a, Complex.exp (t * Complex.I) • b⟫_ℂ).re) := by
  rw [@norm_sub_sq ℂ, norm_phase, ha, hb]
  simp only [RCLike.re_to_complex]; ring

lemma energy_eq (A : Gauge L) (ψ : Site L → E) (hψ : ∀ x, ‖ψ x‖ = 1) :
    energy A ψ = ∑ x, (2 * (1 - (zh A ψ x).re) + 2 * (1 - (zv A ψ x).re)) :=
  Finset.sum_congr rfl fun x _ => by rw [bond_eq (hψ _) (hψ _), bond_eq (hψ _) (hψ _)]; rfl

lemma energy_nonneg (A : Gauge L) (ψ : Site L → E) : 0 ≤ energy A ψ :=
  Finset.sum_nonneg fun x _ => by positivity

/-- Signed form, before the square root. -/
lemma flux_signed (A : Gauge L) (B : Site L → ℝ) (hB : IsField A B) (ψ : Site L → E)
    (hψ : ∀ x, ‖ψ x‖ = 1) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    2 * π * (s * ∑ x, B x) ≤ (√(∑ x, B x ^ 2) + 2 * π * √(energy A ψ / 2)) ^ 2 := by
  have nh : ∀ x, ‖zh A ψ x‖ ≤ 1 := fun x => norm_inner_phase (hψ _) (hψ _) _
  have nv : ∀ x, ‖zv A ψ x‖ ≤ 1 := fun x => norm_inner_phase (hψ _) (hψ _) _
  let a : Site L → ℝ := fun x => ang (zh A ψ x) ^ 2 + ang (zv A ψ (right x)) ^ 2
    + ang (zh A ψ (up x)) ^ 2 + ang (zv A ψ x) ^ 2
  let c : Site L → ℝ := fun x => bet (zh A ψ x) + bet (zv A ψ (right x))
    - bet (zh A ψ (up x)) - bet (zv A ψ x)
  have h1 : ∀ x, 2 * π * (s * B x) ≤ B x ^ 2 + 4 * a x + 2 * (s * π - B x) * c x := by
    intro x
    obtain ⟨n, hn⟩ := hB x
    have := plaquette_sq (hψ x) (hψ (right x)) (hψ (up (right x))) (hψ (up x))
      (A.h x) (A.v (right x)) (A.h (up x)) (A.v x) (B x) s n (by rw [hn, curl]) hs
    rw [up_right] at this
    simp only [a, c, zh, zv]
    rw [up_right]
    exact this
  have hc0 : ∑ x, c x = 0 := by
    simp only [c, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [sum_right fun x => bet (zv A ψ x), sum_up fun x => bet (zh A ψ x)]; ring
  have ha : ∑ x, a x = 2 * ∑ x, (ang (zh A ψ x) ^ 2 + ang (zv A ψ x) ^ 2) := by
    simp only [a, Finset.sum_add_distrib]
    rw [sum_right fun x => ang (zv A ψ x) ^ 2, sum_up fun x => ang (zh A ψ x) ^ 2]; ring
  have ha2 : 4 * ∑ x, a x ≤ (2 * π * √(energy A ψ / 2)) ^ 2 := by
    have e : (2 * π * √(energy A ψ / 2)) ^ 2 = 2 * π ^ 2 * energy A ψ := by
      rw [mul_pow, Real.sq_sqrt (by have := energy_nonneg A ψ; positivity)]; ring
    rw [e, ha, energy_eq A ψ hψ, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have q1 := ang_sq_le (nh x)
    have q2 := ang_sq_le (nv x)
    linarith
  have hca : ∀ x, c x ^ 2 ≤ 4 * a x := by
    intro x
    have b1 := sq_le_sq' (abs_le.1 (abs_bet_le (nh x))).1 (abs_le.1 (abs_bet_le (nh x))).2
    have b2 := sq_le_sq' (abs_le.1 (abs_bet_le (nv (right x)))).1
      (abs_le.1 (abs_bet_le (nv (right x)))).2
    have b3 := sq_le_sq' (abs_le.1 (abs_bet_le (nh (up x)))).1
      (abs_le.1 (abs_bet_le (nh (up x)))).2
    have b4 := sq_le_sq' (abs_le.1 (abs_bet_le (nv x))).1 (abs_le.1 (abs_bet_le (nv x))).2
    simp only [a, c]
    set y₁ := bet (zh A ψ x)
    set y₂ := bet (zv A ψ (right x))
    set y₃ := bet (zh A ψ (up x))
    set y₄ := bet (zv A ψ x)
    nlinarith [sq_nonneg (y₁ - y₂), sq_nonneg (y₁ + y₃), sq_nonneg (y₁ + y₄),
      sq_nonneg (y₂ + y₃), sq_nonneg (y₂ + y₄), sq_nonneg (y₃ - y₄)]
  set N := √(∑ x, B x ^ 2) with hN
  set T := 2 * π * √(energy A ψ / 2) with hT
  have hT0 : 0 ≤ T := by have := Real.pi_pos; positivity
  have hN2 : N ^ 2 = ∑ x, B x ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have hcT : √(∑ x, c x ^ 2) ≤ T := by
    refine Real.sqrt_le_iff.2 ⟨hT0, ?_⟩
    calc ∑ x, c x ^ 2 ≤ ∑ x, 4 * a x := Finset.sum_le_sum fun x _ => hca x
      _ = 4 * ∑ x, a x := by rw [Finset.mul_sum]
      _ ≤ _ := ha2
  have hcs : ∑ x, (-B x) * c x ≤ N * T := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => -B x) c
    simp only [neg_sq] at h
    exact h.trans (mul_le_mul_of_nonneg_left hcT (Real.sqrt_nonneg _))
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h1 x
  have e1 : ∑ x, 2 * π * (s * B x) = 2 * π * (s * ∑ x, B x) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  have e2 : ∑ x, (B x ^ 2 + 4 * a x + 2 * (s * π - B x) * c x)
      = N ^ 2 + 4 * ∑ x, a x + 2 * (s * π) * ∑ x, c x + 2 * ∑ x, (-B x) * c x := by
    rw [hN2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e1, e2, hc0] at hsum
  nlinarith

/-- **Flux inequality.**  If the magnetic field `B` of the gauge field `A` has total flux `2πk`,
then for all unit vectors `ψ x` of a complex inner product space
`|k|^{1/2} ≤ (energy/2)^{1/2} + (1/2π) (∑ B²)^{1/2}`. -/
theorem flux_inequality (A : Gauge L) (B : Site L → ℝ) (hB : IsField A B) (k : ℤ)
    (hk : ∑ x, B x = 2 * π * k) (ψ : Site L → E) (hψ : ∀ x, ‖ψ x‖ = 1) :
    √|(k : ℝ)| ≤ √(energy A ψ / 2) + 1 / (2 * π) * √(∑ x, B x ^ 2) := by
  have hπ := Real.pi_pos
  have h : (2 * π) ^ 2 * |(k : ℝ)| ≤ (√(∑ x, B x ^ 2) + 2 * π * √(energy A ψ / 2)) ^ 2 := by
    rcases abs_choice (k : ℝ) with hs | hs
    · have := flux_signed A B hB ψ hψ 1 (Or.inl rfl)
      rw [hk] at this; rw [hs]; linarith
    · have := flux_signed A B hB ψ hψ (-1) (Or.inr rfl)
      rw [hk] at this; rw [hs]; linarith
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have e : (√(energy A ψ / 2) + 1 / (2 * π) * √(∑ x, B x ^ 2)) ^ 2
      = (√(∑ x, B x ^ 2) + 2 * π * √(energy A ψ / 2)) ^ 2 / (2 * π) ^ 2 := by
    field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  linarith

end

/-- From the flux inequality to a lower bound of an energy with two constants `a, κ > 0`:
`a M + κ ∑ B² ≥ |k| / (1/(2a) + 1/(4π²κ))`. -/
lemma two_constants {M S k a κ : ℝ} (hM : 0 ≤ M) (hS : 0 ≤ S) (ha : 0 < a) (hκ : 0 < κ)
    (h : √|k| ≤ √(M / 2) + 1 / (2 * π) * √S) :
    |k| / (1 / (2 * a) + 1 / (4 * π ^ 2 * κ)) ≤ a * M + κ * S := by
  have hπ := Real.pi_pos
  rw [div_le_iff₀ (by positivity)]
  set X := √(M / 2) with hX
  set Y := √S with hY
  have hX2 : X ^ 2 = M / 2 := Real.sq_sqrt (by positivity)
  have hY2 : Y ^ 2 = S := Real.sq_sqrt hS
  have h1 : |k| ≤ (X + 1 / (2 * π) * Y) ^ 2 := by
    calc |k| = √|k| ^ 2 := (Real.sq_sqrt (abs_nonneg k)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  refine h1.trans ?_
  have e : (a * M + κ * S) * (1 / (2 * a) + 1 / (4 * π ^ 2 * κ)) - (X + 1 / (2 * π) * Y) ^ 2
      = (2 * a * X - 2 * π * κ * Y) ^ 2 / (8 * π ^ 2 * a * κ) := by
    rw [show M = 2 * X ^ 2 by rw [hX2]; ring, ← hY2]
    field_simp; ring
  have : 0 ≤ (2 * a * X - 2 * π * κ * Y) ^ 2 / (8 * π ^ 2 * a * κ) := by positivity
  linarith

end QFlux
