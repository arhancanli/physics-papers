import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Lemma 4 of the paper: how much weight can lie outside the first two levels (numbers only). -/

namespace TwoLevel

/-- `OutBound v e t ρ`: `ρ` is reached from `2/5` by finitely many uses of the two bounds of Lemma 4. -/
inductive OutBound (v e t : ℝ) : ℝ → Prop
  | start : OutBound v e t (2 / 5)
  | one (ρ ρ' : ℝ) : OutBound v e t ρ → ρ' ≤ 2 / 5 →
      v * (1 - ρ) ^ 2 + e * t ^ 2 ≤ ρ' * ((1 - ρ) * (1 - ρ - t)) → OutBound v e t ρ'
  | two (ρ ρ' : ℝ) : OutBound v e t ρ → ρ' ≤ 2 / 5 →
      (v + 3 * ρ ^ 2) * (1 - ρ) ^ 2 + e * t ^ 2 + 2 * t * ρ ^ 2 ≤ 2 * ρ' * (1 - ρ) ^ 2 → OutBound v e t ρ'

theorem OutBound.le {v e t ρ : ℝ} (h : OutBound v e t ρ) : ρ ≤ 2 / 5 := by
  cases h with
  | start => exact le_rfl
  | one _ _ _ h1 _ => exact h1
  | two _ _ _ h1 _ => exact h1

/-- The numbers of Lemma 4: `w₀ ≥ w₁` the two largest weights, `r` the rest, `p` the sum of the squares,
`R₂`, `R₄` the sums of the squares and fourth powers of the rest. -/
structure Weights (w₀ w₁ r R₂ R₄ p v e t : ℝ) : Prop where
  w1 : 0 ≤ w₁
  w01 : w₁ ≤ w₀
  r0 : 0 ≤ r
  sum : w₀ + w₁ + r = 1
  R2 : 0 ≤ R₂
  R2w : R₂ ≤ w₁ * r
  R2r : R₂ ≤ r ^ 2
  R4 : 0 ≤ R₄
  p_eq : p = w₀ ^ 2 + w₁ ^ 2 + R₂
  low : 1 - v ≤ 2 * p
  up : p ≤ t
  t_lt : t < 11 / 20
  v0 : 0 ≤ v
  v_le : v ≤ 1 / 25
  e0 : 0 ≤ e
  four : 2 * (w₀ ^ 4 + w₁ ^ 4 + R₄) ≤ (1 + e) * p ^ 2

variable {w₀ w₁ r R₂ R₄ p v e t : ℝ}

theorem Weights.start (h : Weights w₀ w₁ r R₂ R₄ p v e t) : r ≤ 2 / 5 ∧ r ≤ v + (w₀ - w₁) ^ 2 := by
  obtain ⟨w1, w01, r0, sum, R2, R2w, R2r, R4, p_eq, low, up, t_lt, v0, v_le, e0, four⟩ := h
  have hw : w₀ = 1 - r - w₁ := by linarith
  have h2 : 2 * w₁ ≤ 1 - r := by linarith
  have i : r ≤ v + (w₀ - w₁) ^ 2 := by
    have : 2 * (w₁ * r) ≤ (1 - r) * r := by nlinarith
    subst hw; nlinarith
  refine ⟨?_, i⟩
  by_contra hc
  push Not at hc
  have h3 : (w₀ - w₁) ^ 2 ≤ (1 - r) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith [mul_pos (show 0 < r - 2 / 5 by linarith) (show 0 < 13 / 5 - r by linarith)]

/-- `D²(1-r)² = (w₀² - w₁²)² ≤ (1+e)p² - (p-R₂)²`. -/
theorem Weights.diff (h : Weights w₀ w₁ r R₂ R₄ p v e t) :
    (w₀ - w₁) ^ 2 * (1 - r) ^ 2 ≤ e * p ^ 2 + 2 * p * R₂ - R₂ ^ 2 := by
  obtain ⟨w1, w01, r0, sum, R2, R2w, R2r, R4, p_eq, low, up, t_lt, v0, v_le, e0, four⟩ := h
  have hr : 1 - r = w₀ + w₁ := by linarith
  have hp : w₀ ^ 2 + w₁ ^ 2 = p - R₂ := by linarith
  have e1 : (w₀ - w₁) ^ 2 * (1 - r) ^ 2 = 2 * (w₀ ^ 4 + w₁ ^ 4) - (w₀ ^ 2 + w₁ ^ 2) ^ 2 := by rw [hr]; ring
  rw [e1, hp]; nlinarith

theorem one_algebra {ρ ρ' : ℝ} (hρ : ρ ≤ 2 / 5) (r0 : 0 ≤ r) (ih : r ≤ ρ) (hp0 : 0 < p) (up : p ≤ t)
    (t_lt : t < 11 / 20) (v0 : 0 ≤ v) (e0 : 0 ≤ e)
    (key : r * ((1 - r) * (1 - r - p)) ≤ v * (1 - r) ^ 2 + e * p ^ 2)
    (hc : v * (1 - ρ) ^ 2 + e * t ^ 2 ≤ ρ' * ((1 - ρ) * (1 - ρ - t))) : r ≤ ρ' := by
  have a1 : 0 < 1 - ρ := by linarith
  have a2 : 0 < 1 - ρ - t := by linarith
  have a3 : 0 < 1 - r := by linarith
  have a4 : 0 < 1 - r - p := by linarith
  have hpt : p ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hp0.le up 2
  have b1 : 0 < (1 - ρ) * (1 - ρ - t) := mul_pos a1 a2
  have b2 : 0 < (1 - r) * (1 - r - p) := mul_pos a3 a4
  have c1 : (1 - ρ) * (1 - ρ - t) ≤ (1 - r) * (1 - r - p) :=
    mul_le_mul (by linarith) (by linarith) a2.le a3.le
  have c2 : p ^ 2 * ((1 - ρ) * (1 - ρ - t)) ≤ t ^ 2 * ((1 - r) * (1 - r - p)) :=
    mul_le_mul hpt c1 b1.le (sq_nonneg t)
  have c3 : (1 - ρ) * p ≤ (1 - r) * t := mul_le_mul (by linarith) up hp0.le a3.le
  have c4 : (1 - r) ^ 2 * ((1 - ρ) * (1 - ρ - t)) ≤ (1 - ρ) ^ 2 * ((1 - r) * (1 - r - p)) := by
    have : 0 ≤ (1 - r) * (1 - ρ) * ((1 - r) * t - (1 - ρ) * p) :=
      mul_nonneg (mul_pos a3 a1).le (by linarith)
    nlinarith
  generalize (1 - ρ) * (1 - ρ - t) = A at *
  generalize (1 - r) * (1 - r - p) = B at *
  have d1 := mul_le_mul_of_nonneg_right key b1.le
  have d2 := mul_le_mul_of_nonneg_right hc b2.le
  have d3 := mul_le_mul_of_nonneg_left c2 e0
  have d4 := mul_le_mul_of_nonneg_left c4 v0
  have d5 : r * (B * A) ≤ ρ' * (B * A) := by
    calc r * (B * A) = r * B * A := by ring
      _ ≤ (v * (1 - r) ^ 2 + e * p ^ 2) * A := d1
      _ = v * ((1 - r) ^ 2 * A) + e * (p ^ 2 * A) := by ring
      _ ≤ v * ((1 - ρ) ^ 2 * B) + e * (t ^ 2 * B) := add_le_add d4 d3
      _ = (v * (1 - ρ) ^ 2 + e * t ^ 2) * B := by ring
      _ ≤ ρ' * A * B := d2
      _ = ρ' * (B * A) := by ring
  exact le_of_mul_le_mul_right d5 (mul_pos b2 b1)

theorem Weights.le_of_outBound (h : Weights w₀ w₁ r R₂ R₄ p v e t) {ρ : ℝ} (hb : OutBound v e t ρ) : r ≤ ρ := by
  have hd := h.diff
  obtain ⟨h25, hi⟩ := h.start
  obtain ⟨w1, w01, r0, sum, R2, R2w, R2r, R4, p_eq, low, up, t_lt, v0, v_le, e0, four⟩ := h
  have hp0 : 0 < p := by linarith
  have ht0 : 0 < t := by linarith
  have hpt : p ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hp0.le up 2
  have hw1 : 2 * w₁ ≤ 1 - r := by linarith
  have key : r * ((1 - r) * (1 - r - p)) ≤ v * (1 - r) ^ 2 + e * p ^ 2 := by
    have k0 : 2 * (w₁ * r) ≤ (1 - r) * r := by linarith [mul_le_mul_of_nonneg_right hw1 r0]
    have k1 : p * (2 * R₂) ≤ p * ((1 - r) * r) := mul_le_mul_of_nonneg_left (by linarith) hp0.le
    have k2 : (r - v) * (1 - r) ^ 2 ≤ (w₀ - w₁) ^ 2 * (1 - r) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith [sq_nonneg R₂]
  have hD0 : 0 ≤ (w₀ - w₁) ^ 2 := sq_nonneg _
  have key2 : (w₀ - w₁) ^ 2 * (1 - r) ^ 2 ≤ e * t ^ 2 + 2 * t * r ^ 2 := by
    have k1 : p * R₂ ≤ t * r ^ 2 := mul_le_mul up R2r R2 ht0.le
    linarith [sq_nonneg R₂, mul_le_mul_of_nonneg_left hpt e0]
  have key3 : 2 * r ≤ v + 3 * r ^ 2 + (w₀ - w₁) ^ 2 := by
    have : w₀ = 1 - r - w₁ := by linarith
    subst this; linarith
  induction hb with
  | start => exact h25
  | one ρ ρ' hh hρ' hc ih => exact one_algebra hh.le r0 ih hp0 up t_lt v0 e0 key hc
  | two ρ ρ' hh hρ' hc ih =>
    have hρ := hh.le
    clear hd key hi four p_eq R2w sum w01 hw1 R4 w1 low
    have a1 : 0 < 1 - ρ := by linarith
    have c0 : r ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ r0 ih 2
    have c1 : (w₀ - w₁) ^ 2 * (1 - ρ) ^ 2 ≤ (w₀ - w₁) ^ 2 * (1 - r) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a1.le (by linarith) 2) hD0
    have c2 : 2 * t * r ^ 2 ≤ 2 * t * ρ ^ 2 := by nlinarith
    have hs : 0 < (1 - ρ) ^ 2 := by positivity
    have c3 : 2 * r * (1 - ρ) ^ 2 ≤ (v + 3 * ρ ^ 2 + (w₀ - w₁) ^ 2) * (1 - ρ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hs.le
    have c4 : 2 * r * (1 - ρ) ^ 2 ≤ 2 * ρ' * (1 - ρ) ^ 2 := by nlinarith
    linarith [le_of_mul_le_mul_right c4 hs]

/-- The same for the squares of the weights: `R` bounds `r`, `ρ` bounds the rest of the normalised squares. -/
theorem Weights.squares (h : Weights w₀ w₁ r R₂ R₄ p v e t) {R ρ : ℝ} (hr : r ≤ R)
    (hρ : 2 * R ^ 2 ≤ ρ * (1 - v)) (hρ1 : ρ < 1) :
    0 ≤ ρ ∧ R₂ ≤ ρ * p ∧ (1 - ρ) * p ≤ w₀ ^ 2 + w₁ ^ 2 ∧
      (1 - ρ) ^ 2 * p ^ 2 ≤ 2 * (w₀ ^ 4 + w₁ ^ 4 + R₄) ∧
      (w₀ ^ 2 - w₁ ^ 2) ^ 2 ≤ (e + 1 - (1 - ρ) ^ 2) * p ^ 2 := by
  obtain ⟨w1, w01, r0, sum, R2, R2w, R2r, R4, p_eq, low, up, t_lt, v0, v_le, e0, four⟩ := h
  have hp0 : 0 < p := by linarith
  have h1 : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ r0 hr 2
  have hρ0 : 0 ≤ ρ := by
    by_contra hc; push Not at hc
    nlinarith [sq_nonneg R, mul_pos (neg_pos.2 hc) (show 0 < 1 - v by linarith)]
  have h2 : R₂ ≤ ρ * p := by nlinarith [mul_le_mul_of_nonneg_left low hρ0]
  have h3 : (1 - ρ) * p ≤ w₀ ^ 2 + w₁ ^ 2 := by linarith
  have h4 : ((1 - ρ) * p) ^ 2 ≤ (w₀ ^ 2 + w₁ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) hp0.le) h3 2
  have h5 : (w₀ ^ 2 + w₁ ^ 2) ^ 2 + (w₀ ^ 2 - w₁ ^ 2) ^ 2 = 2 * (w₀ ^ 4 + w₁ ^ 4) := by ring
  rw [mul_pow] at h4
  refine ⟨hρ0, h2, h3, ?_, ?_⟩
  · nlinarith [sq_nonneg (w₀ ^ 2 - w₁ ^ 2)]
  · nlinarith

/-- Point 4 of Theorem 2: eighth powers against the square of the fourth powers. -/
theorem Weights.eight (h : Weights w₀ w₁ r R₂ R₄ p v e t) {R ρ e' R₈ : ℝ} (hr : r ≤ R)
    (hρ : 2 * R ^ 2 ≤ ρ * (1 - v)) (hρ1 : ρ < 1) (hR8 : R₈ ≤ R₂ ^ 4)
    (he : 4 * (e + 1 - (1 - ρ) ^ 2) * (1 - ρ) ^ 2 + 8 * ρ ^ 4 ≤ e' * (1 - ρ) ^ 4) :
    2 * (w₀ ^ 8 + w₁ ^ 8 + R₈) ≤ (1 + e') * (w₀ ^ 4 + w₁ ^ 4 + R₄) ^ 2 := by
  obtain ⟨hρ0, h2, h3, h4, h5⟩ := h.squares hr hρ hρ1
  have hp0 : 0 < p := by have := h.low; have := h.v_le; linarith
  have hR2 := h.R2
  have hR4 := h.R4
  clear h hr hρ
  have hθ : 0 < 1 - ρ := by linarith
  generalize hF : e + 1 - (1 - ρ) ^ 2 = F at *
  generalize hT : 1 - ρ = θ at *
  clear hF hT hρ1
  have hp2 : 0 < p ^ 2 := by positivity
  have hF0 : 0 ≤ F := by
    by_contra hc; push Not at hc
    nlinarith [sq_nonneg (w₀ ^ 2 - w₁ ^ 2), mul_pos (neg_pos.2 hc) hp2]
  have q0 : w₀ ^ 4 = (w₀ ^ 2) ^ 2 := by ring
  have q1 : w₁ ^ 4 = (w₁ ^ 2) ^ 2 := by ring
  have q2 : w₀ ^ 8 = (w₀ ^ 2) ^ 4 := by ring
  have q3 : w₁ ^ 8 = (w₁ ^ 2) ^ 4 := by ring
  rw [q0, q1] at h4
  rw [q0, q1, q2, q3]
  generalize w₀ ^ 2 = c₀ at *
  generalize w₁ ^ 2 = c₁ at *
  have hsum0 : 0 ≤ θ * p := (mul_pos hθ hp0).le
  generalize hA : c₀ ^ 2 + c₁ ^ 2 = A at *
  have hA2 : (c₀ + c₁) ^ 2 ≤ 2 * A := by rw [← hA]; nlinarith [sq_nonneg (c₀ - c₁)]
  have hpA : θ ^ 2 * p ^ 2 ≤ 2 * A := by
    have := pow_le_pow_left₀ hsum0 h3 2
    rw [mul_pow] at this; linarith
  have hA0 : 0 < A := by
    have : 0 < θ ^ 2 * p ^ 2 := by positivity
    linarith
  have hB : (c₀ ^ 2 - c₁ ^ 2) ^ 2 ≤ F * p ^ 2 * (2 * A) := by
    have : (c₀ ^ 2 - c₁ ^ 2) ^ 2 = (c₀ - c₁) ^ 2 * (c₀ + c₁) ^ 2 := by ring
    rw [this]; exact mul_le_mul h5 hA2 (sq_nonneg _) (mul_nonneg hF0 hp2.le)
  have hB2 : (c₀ ^ 2 - c₁ ^ 2) ^ 2 * θ ^ 4 ≤ 4 * F * θ ^ 2 * A ^ 2 := by
    calc (c₀ ^ 2 - c₁ ^ 2) ^ 2 * θ ^ 4 ≤ F * p ^ 2 * (2 * A) * θ ^ 4 :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = (F * (2 * A) * θ ^ 2) * (θ ^ 2 * p ^ 2) := by ring
      _ ≤ (F * (2 * A) * θ ^ 2) * (2 * A) := mul_le_mul_of_nonneg_left hpA (by positivity)
      _ = 4 * F * θ ^ 2 * A ^ 2 := by ring
  have h8 : R₈ * θ ^ 4 ≤ 4 * ρ ^ 4 * A ^ 2 := by
    calc R₈ * θ ^ 4 ≤ (ρ * p) ^ 4 * θ ^ 4 :=
          mul_le_mul_of_nonneg_right (hR8.trans (pow_le_pow_left₀ hR2 h2 4)) (by positivity)
      _ = ρ ^ 4 * (θ ^ 2 * p ^ 2) ^ 2 := by ring
      _ ≤ ρ ^ 4 * (2 * A) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpA 2) (by positivity)
      _ = 4 * ρ ^ 4 * A ^ 2 := by ring
  have e1 : 2 * (c₀ ^ 4 + c₁ ^ 4) = A ^ 2 + (c₀ ^ 2 - c₁ ^ 2) ^ 2 := by rw [← hA]; ring
  have t1 : (2 * (c₀ ^ 4 + c₁ ^ 4 + R₈)) * θ ^ 4 ≤ ((1 + e') * A ^ 2) * θ ^ 4 := by
    have s5 := mul_le_mul_of_nonneg_right he (show 0 ≤ A ^ 2 by positivity)
    have s6 : (2 * (c₀ ^ 4 + c₁ ^ 4 + R₈)) * θ ^ 4 = (2 * (c₀ ^ 4 + c₁ ^ 4)) * θ ^ 4 + 2 * (R₈ * θ ^ 4) := by ring
    rw [s6, e1]; linarith
  have t2 := le_of_mul_le_mul_right t1 (show 0 < θ ^ 4 by positivity)
  have he0 : 0 ≤ 1 + e' := by
    have h1 : 0 ≤ e' * θ ^ 4 := le_trans (by positivity) he
    have := nonneg_of_mul_nonneg_left h1 (show 0 < θ ^ 4 by positivity)
    linarith
  have t3 : A ^ 2 ≤ (A + R₄) ^ 2 := pow_le_pow_left₀ hA0.le (by linarith) 2
  exact t2.trans (mul_le_mul_of_nonneg_left t3 he0)

end TwoLevel
