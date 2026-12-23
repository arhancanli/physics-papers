/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PTPressure
import PTNumber

/-!
# The theorem

`potts_jump`: for every `q ≥ 27` the density `θ` of the favoured colour of the `q`-state Potts model on the cubic lattice, defined as the right
derivative of the limit of the pressures of the tori of side `2^k`, jumps: from some `β₀` on it never takes a value between `0.39` and `0.61`, it is at most
`0.39` at `β₀` and at least `0.61` at some larger `β₁`. `potts_discontinuous`: so `θ` is not continuous.

This is a weaker form of part (1) of Theorem 1.1 of the paper, for `q ≥ 27` and without the monotonicity of `θ`. The complete theorem is in `PT4Check.lean`.
-/

open Finset Filter Topology

namespace Potts

/-- The numbers: a value `w₀` where the closed formula works. -/
theorem numbers {m : ℕ} (hm : 26 ≤ m) : ∃ w₀ : ℝ, 0 < w₀ ∧ 3 / 2 * (295 / 1000) * (m : ℝ) ≤ 2379 / 10000 * (w₀ * (w₀ + m + 1)) ∧ Tq (m + 1 : ℕ) w₀ < 61 / 100 := by
  rcases Nat.lt_or_ge m 32 with h | h
  · have h29 : m < 29 ∨ 29 ≤ m := Nat.lt_or_ge m 29
    rcases h29 with h' | h'
    · refine ⟨17 / 10, by norm_num, ?_, ?_⟩ <;> interval_cases m <;> norm_num [Tq]
    · refine ⟨1711 / 1000, by norm_num, ?_, ?_⟩ <;> interval_cases m <;> norm_num [Tq]
  · have hmr : (32 : ℝ) ≤ m := by exact_mod_cast h
    refine ⟨1861 / 1000, by norm_num, by nlinarith, ?_⟩
    have hq : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    rw [Tq, div_lt_iff₀ (by positivity)]
    set u : ℝ := 1861 / 1000 / (m + 1 : ℕ) with hu
    have hu0 : 0 ≤ u := by positivity
    have h1 : 1 + 3 * u ≤ (1 + u) ^ 3 := by nlinarith [mul_nonneg hu0 hu0, mul_nonneg (mul_nonneg hu0 hu0) hu0]
    have h2 : ((m + 1 : ℕ) : ℝ) * u = 1861 / 1000 := by rw [hu]; field_simp
    have h3 : ((m + 1 : ℕ) : ℝ) * (1 + 3 * u) ≤ ((m + 1 : ℕ) : ℝ) * (1 + u) ^ 3 := mul_le_mul_of_nonneg_left h1 hq.le
    have h4 : ((m + 1 : ℕ) : ℝ) * (1 + 3 * u) = (m : ℝ) + 1 + 3 * (1861 / 1000) := by rw [mul_add, mul_left_comm, h2]; push_cast; ring
    rw [h4] at h3
    nlinarith

/-- **The jump, for every `q ≥ 27`.** -/
theorem potts_jump {q : ℕ} (hq : 27 ≤ q) : WeakJumpStatement q (11 / 100) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have hm : 26 ≤ m := by omega
  have hmr : (26 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨p, hp⟩ := exists_pressure (q := m + 1) (by omega)
  obtain ⟨θ, hθ, hlow⟩ := exists_density hp
  obtain ⟨w₀, hw0, hK, hT⟩ := numbers hm
  have hJ : ∀ᶠ k : ℕ in atTop, green (2 ^ k) ≤ 295 / 1000 := by
    filter_upwards [eventually_ge_atTop 14] with k hk
    exact green_bound (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk))
  have gap : ∀ β, 0 < β → θ β * (1 - θ β) ≤ 3 / 2 * ((m : ℝ) / ((Real.exp β - 1) * (Real.exp β - 1 + m + 1))) * (295 / 1000) :=
    fun β hβ => theta_gap (by omega) hp hθ hJ hβ
  have hexp : ∀ w : ℝ, 0 < w → Real.exp (Real.log (1 + w)) - 1 = w := fun w hw => by rw [Real.exp_log (by linarith)]; ring
  have hlog : ∀ w : ℝ, 0 < w → 0 < Real.log (1 + w) := fun w hw => Real.log_pos (by linarith)
  -- above `β₀` the interval is forbidden
  have dich : ∀ β, Real.log (1 + w₀) ≤ β → θ β ≤ 1 / 2 - 11 / 100 ∨ 1 / 2 + 11 / 100 ≤ θ β := by
    intro β hβ
    have hβ0 : 0 < β := (hlog w₀ hw0).trans_le hβ
    have hw : w₀ ≤ Real.exp β - 1 := by rw [← hexp w₀ hw0]; linarith [Real.exp_le_exp.2 hβ]
    have h1 := gap β hβ0
    set w := Real.exp β - 1
    have hwp : 0 < w := hw0.trans_le hw
    have h2 : 3 / 2 * ((m : ℝ) / (w * (w + m + 1))) * (295 / 1000) ≤ 2379 / 10000 := by
      have h3 : w₀ * (w₀ + m + 1) ≤ w * (w + m + 1) := mul_le_mul hw (by linarith) (by positivity) hwp.le
      have h4 : 3 / 2 * ((m : ℝ) / (w * (w + m + 1))) * (295 / 1000) = 3 / 2 * (295 / 1000) * (m : ℝ) / (w * (w + m + 1)) := by ring
      rw [h4, div_le_iff₀ (by positivity)]
      linarith
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos (sub_pos.2 hcon.1) (sub_pos.2 hcon.2)]
  refine ⟨p, θ, hp, hθ, Real.log (1 + w₀), Real.log (1 + (w₀ + (m + 1))), hlog w₀ hw0,
    Real.log_lt_log (by linarith) (by linarith), ?_, ?_, dich⟩
  · have h1 := theta_le_T (by omega) hp hθ (hlog w₀ hw0)
    rw [hexp w₀ hw0] at h1
    rcases dich _ le_rfl with h | h
    · exact h
    · linarith
  · have hw1 : 0 < w₀ + ((m : ℝ) + 1) := by linarith
    have hβ1 := hlog _ hw1
    have h1 := gap _ hβ1
    rw [hexp _ hw1] at h1
    have h2 := hlow _ hβ1
    set t := θ (Real.log (1 + (w₀ + ((m : ℝ) + 1)))) with ht
    rcases dich _ (Real.log_le_log (by linarith) (by linarith : 1 + w₀ ≤ 1 + (w₀ + ((m : ℝ) + 1)))) with h | h
    · exfalso
      rw [← ht] at h
      push_cast at h2
      have h3 : 3 / 2 * ((m : ℝ) / ((w₀ + ((m : ℝ) + 1)) * (w₀ + ((m : ℝ) + 1) + m + 1))) * (295 / 1000) ≤ 4425 / 10000 * (1 / ((m : ℝ) + 1)) := by
        have h4 : (m : ℝ) / ((w₀ + ((m : ℝ) + 1)) * (w₀ + ((m : ℝ) + 1) + m + 1)) ≤ 1 / ((m : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_nonneg hw0.le hw0.le, mul_nonneg hw0.le (show (0 : ℝ) ≤ m by linarith)]
        linarith
      have h5 : 0 < 1 / ((m : ℝ) + 1) := by positivity
      have h6 : 61 / 100 * (1 / ((m : ℝ) + 1)) ≤ t * (1 - t) := by nlinarith
      linarith
    · exact h

/-- The density is not continuous. -/
theorem potts_discontinuous {q : ℕ} (hq : 27 ≤ q) :
    ∃ (p : ℝ → ℝ → ℝ) (θ : ℝ → ℝ), IsPressure q p ∧ IsDensity p θ ∧ ∃ β > 0, ¬ ContinuousAt θ β :=
  (potts_jump hq).discontinuous (by norm_num)

end Potts
