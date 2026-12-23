/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PTMain
import PT2Mono
import PT2Number

/-!
# The theorem for `q ≥ 18`, with a nondecreasing density

`potts_jump_18`: for every `q ≥ 18` the density `θ` of the favoured colour of the `q`-state Potts model on the cubic lattice, defined as the right derivative
of the limit of the pressures of the tori of side `2^k`, does not decrease in `β > 0`, and there is one `β' > 0` with `θ ≤ 0.3709` for `β < β'` and
`θ ≥ 0.6291` for `β ≥ β'`. The proof is the one of `PTMain` with the bound `0.25287` of the lattice Green function (`PT2Number`) and with the monotonicity of
`PT2Mono`.
-/

open Finset Filter Topology

namespace Potts

/-- The numbers: a value `w₀` where the closed formula works. -/
theorem numbers_18 {m : ℕ} (hm : 17 ≤ m) : ∃ w₀ : ℝ, 0 < w₀ ∧ 3 / 2 * (25287 / 100000) * (m : ℝ) ≤ (1 / 4 - (1291 / 10000) ^ 2) * (w₀ * (w₀ + m + 1))
    ∧ Tq (m + 1 : ℕ) w₀ < 6291 / 10000 := by
  rcases Nat.lt_or_ge m 24 with h | h
  · rcases (by omega : m = 17 ∨ m = 18 ∨ (19 ≤ m ∧ m < 24)) with rfl | rfl | h'
    · exact ⟨1423 / 1000, by norm_num, by norm_num, by norm_num [Tq]⟩
    · exact ⟨1450 / 1000, by norm_num, by norm_num, by norm_num [Tq]⟩
    · obtain ⟨h1, h2⟩ := h'
      refine ⟨1472 / 1000, by norm_num, ?_, ?_⟩ <;> interval_cases m <;> norm_num [Tq]
  · have hmr : (24 : ℝ) ≤ m := by exact_mod_cast h
    refine ⟨1630 / 1000, by norm_num, by nlinarith, ?_⟩
    have hq : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    rw [Tq, div_lt_iff₀ (by positivity)]
    set u : ℝ := 1630 / 1000 / (m + 1 : ℕ) with hu
    have hu0 : 0 ≤ u := by positivity
    have h1 : 1 + 3 * u ≤ (1 + u) ^ 3 := by nlinarith [mul_nonneg hu0 hu0, mul_nonneg (mul_nonneg hu0 hu0) hu0]
    have h2 : ((m + 1 : ℕ) : ℝ) * u = 1630 / 1000 := by rw [hu]; field_simp
    have h3 : ((m + 1 : ℕ) : ℝ) * (1 + 3 * u) ≤ ((m + 1 : ℕ) : ℝ) * (1 + u) ^ 3 := mul_le_mul_of_nonneg_left h1 hq.le
    have h4 : ((m + 1 : ℕ) : ℝ) * (1 + 3 * u) = (m : ℝ) + 1 + 3 * (1630 / 1000) := by rw [mul_add, mul_left_comm, h2]; push_cast; ring
    rw [h4] at h3
    nlinarith

/-- The forbidden interval, for every `q ≥ 18`. -/
theorem potts_weak_jump_18 {q : ℕ} (hq : 18 ≤ q) : WeakJumpStatement q (1291 / 10000) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have hm : 17 ≤ m := by omega
  have hmr : (17 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨p, hp⟩ := exists_pressure (q := m + 1) (by omega)
  obtain ⟨θ, hθ, hlow⟩ := exists_density hp
  obtain ⟨w₀, hw0, hK, hT⟩ := numbers_18 hm
  have hJ : ∀ᶠ k : ℕ in atTop, green (2 ^ k) ≤ 25287 / 100000 := by
    filter_upwards [eventually_ge_atTop 33] with k hk
    exact green_bound_sharp (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk))
  have gap : ∀ β, 0 < β → θ β * (1 - θ β) ≤ 3 / 2 * ((m : ℝ) / ((Real.exp β - 1) * (Real.exp β - 1 + m + 1))) * (25287 / 100000) :=
    fun β hβ => theta_gap (by omega) hp hθ hJ hβ
  have hexp : ∀ w : ℝ, 0 < w → Real.exp (Real.log (1 + w)) - 1 = w := fun w hw => by rw [Real.exp_log (by linarith)]; ring
  have hlog : ∀ w : ℝ, 0 < w → 0 < Real.log (1 + w) := fun w hw => Real.log_pos (by linarith)
  -- above `β₀` the interval is forbidden
  have dich : ∀ β, Real.log (1 + w₀) ≤ β → θ β ≤ 1 / 2 - 1291 / 10000 ∨ 1 / 2 + 1291 / 10000 ≤ θ β := by
    intro β hβ
    have hβ0 : 0 < β := (hlog w₀ hw0).trans_le hβ
    have hw : w₀ ≤ Real.exp β - 1 := by rw [← hexp w₀ hw0]; linarith [Real.exp_le_exp.2 hβ]
    have h1 := gap β hβ0
    set w := Real.exp β - 1
    have hwp : 0 < w := hw0.trans_le hw
    have h2 : 3 / 2 * ((m : ℝ) / (w * (w + m + 1))) * (25287 / 100000) ≤ 1 / 4 - (1291 / 10000) ^ 2 := by
      have h3 : w₀ * (w₀ + m + 1) ≤ w * (w + m + 1) := mul_le_mul hw (by linarith) (by positivity) hwp.le
      have h4 : 3 / 2 * ((m : ℝ) / (w * (w + m + 1))) * (25287 / 100000) = 3 / 2 * (25287 / 100000) * (m : ℝ) / (w * (w + m + 1)) := by ring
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
      have h3 : 3 / 2 * ((m : ℝ) / ((w₀ + ((m : ℝ) + 1)) * (w₀ + ((m : ℝ) + 1) + m + 1))) * (25287 / 100000) ≤ 38 / 100 * (1 / ((m : ℝ) + 1)) := by
        have h4 : (m : ℝ) / ((w₀ + ((m : ℝ) + 1)) * (w₀ + ((m : ℝ) + 1) + m + 1)) ≤ 1 / ((m : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_nonneg hw0.le hw0.le, mul_nonneg hw0.le (show (0 : ℝ) ≤ m by linarith)]
        have h5 : 0 < 1 / ((m : ℝ) + 1) := by positivity
        linarith
      have h5 : 0 < 1 / ((m : ℝ) + 1) := by positivity
      have h6 : 61 / 100 * (1 / ((m : ℝ) + 1)) ≤ t * (1 - t) := by nlinarith
      linarith
    · exact h

/-- **The jump of the nondecreasing density, for every `q ≥ 18`.** -/
theorem potts_jump_18 {q : ℕ} (hq : 18 ≤ q) : JumpStatement q (1291 / 10000) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  exact (potts_weak_jump_18 hq).jump (by norm_num)

end Potts

#print axioms Potts.theta_mono
#print axioms Potts.green_bound_sharp
#print axioms Potts.potts_jump_18
