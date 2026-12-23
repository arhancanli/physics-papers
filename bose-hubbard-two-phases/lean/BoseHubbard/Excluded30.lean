/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.Excluded35
import BoseHubbard.Moments

/-!
# The value `γ_0 = 0.30 N` is impossible for `0 < U ≤ 5.5`

Section 3.8 of the paper: `d = 3`, one particle per site, `L ≥ 30000`. As in the file `Excluded35`, but with the majorant `(T - ε) γ ≤ c/ε + q₀ + q₁ ε + q₂ ε²` (`point2`), which is
summed with `∑ 1/ε ≤ 0.295 V`, `∑ ε = 6V` and `∑ ε² = 42V` (`kill2`). The bond expectation `G ∈ [0,1]` is divided into four intervals, each with its own
rational constants (`excluded2`).
-/

namespace BoseHubbard
open Finset

variable {L : ℕ} [NeZero L]

theorem eps_le (p : Tor 3 L) : eps p ≤ 12 := by
  rw [eps_eq, Fin.sum_univ_three]
  have h : ∀ j, -1 ≤ (chr p (ev j)).re := fun j => (abs_le.mp ((Complex.abs_re_le_norm _).trans (chr_norm p (ev j)).le)).1
  linarith [h 0, h 1, h 2]

/-- One momentum: `(T - ε) γ ≤ c/ε + q₀ + q₁ ε + q₂ ε²`. -/
theorem point2 {ε γ K m l T a q A : ℝ} (hε : 0 < ε) (hγ : 0 ≤ γ) (hl : 0 < l) (hK : 0 ≤ K * m) (h : ε * (2 * γ + 1) ^ 2 ≤ K * (ε + m))
    (hA : A = 1 / (16 * l) - 1 / 2 + l * K) (hT : 0 < T) (hq : 0 ≤ q)
    (hq' : ε ≤ T ∨ A * T + l * (K * m) ≤ 4 * q * T * (T - a)) :
    (T - ε) * γ ≤ T * l * (K * m) * (1 / ε) + (T * A - l * (K * m) + q * a ^ 2) + (-A - 2 * a * q) * ε + q * ε ^ 2 := by
  have key : ε * ((T - ε) * γ) ≤ (T - ε) * (A * ε + l * (K * m)) + q * (ε - a) ^ 2 * ε := by
    have h0 : 0 ≤ q * (ε - a) ^ 2 * ε := by positivity
    have low : ε ≤ T → ε * ((T - ε) * γ) ≤ (T - ε) * (A * ε + l * (K * m)) + q * (ε - a) ^ 2 * ε := fun h1 => by
      have h2 : γ ≤ l * (2 * γ + 1) ^ 2 + 1 / (16 * l) - 1 / 2 := by
        have e : l * (2 * γ + 1) ^ 2 + 1 / (16 * l) - 1 / 2 - γ = (4 * l * (2 * γ + 1) - 1) ^ 2 / (16 * l) := by field_simp; ring
        have : 0 ≤ (4 * l * (2 * γ + 1) - 1) ^ 2 / (16 * l) := by positivity
        linarith
      have h3 : ε * γ ≤ A * ε + l * (K * m) := by
        rw [hA]
        have a1 := mul_le_mul_of_nonneg_left h hl.le
        have a2 := mul_le_mul_of_nonneg_left h2 hε.le
        linear_combination a1 + a2
      have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h1)
      linear_combination h4 + h0
    rcases le_total ε T with h1 | h1
    · exact low h1
    · rcases hq' with h2 | h2
      · exact low h2
      · have h3 : ε * ((T - ε) * γ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε.le (mul_nonpos_of_nonpos_of_nonneg (by linarith) hγ)
        -- `T (ε - T)(A ε + B) ≤ ε (ε - T)(A T + B) ≤ 4 q T (T - a)(ε - T) ε ≤ T q (ε - a)² ε`
        have hB : 0 ≤ l * (K * m) := mul_nonneg hl.le hK
        have h4 : (ε - T) * ε * (A * T + l * (K * m)) ≤ (ε - T) * ε * (4 * q * T * (T - a)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) hε.le)
        have h5 : 0 ≤ q * T * ε * (ε - 2 * T + a) ^ 2 := by positivity
        have h6 : 0 ≤ (ε - T) * (ε - T) * (l * (K * m)) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hB
        have h7 : 0 ≤ T * ((T - ε) * (A * ε + l * (K * m)) + q * (ε - a) ^ 2 * ε) := by linear_combination h4 + h5 + h6
        have h8 := nonneg_of_mul_nonneg_right h7 hT
        linarith
  have e : T * l * (K * m) * (1 / ε) + (T * A - l * (K * m) + q * a ^ 2) + (-A - 2 * a * q) * ε + q * ε ^ 2
      = ((T - ε) * (A * ε + l * (K * m)) + q * (ε - a) ^ 2 * ε) / ε := by field_simp; ring
  rw [e, le_div_iff₀ hε]; linarith

/-- The certificate for one interval of `G`. -/
theorem kill2 {γ : Tor 3 L → ℝ} {s G K m A : ℝ} (hL : 30000 ≤ L) (hγ : ∀ q, 0 ≤ γ q)
    (hE : ∀ q : Tor 3 L, q ≠ 0 → eps q * (2 * γ q + 1) ^ 2 ≤ K * (eps q + m)) (hK : 0 ≤ K) (hm : 0 ≤ m)
    (s1 : ∑ q ∈ univ.erase (0 : Tor 3 L), γ q = (L : ℝ) ^ 3 - s * (L : ℝ) ^ 3)
    (s2 : ∑ q ∈ univ.erase (0 : Tor 3 L), eps q * γ q = 6 * (L : ℝ) ^ 3 - 6 * (L : ℝ) ^ 3 * G)
    (l T a r : ℝ) (hl : 0 < l) (hT : 0 < T) (hr : 0 ≤ r) (hA : A = 1 / (16 * l) - 1 / 2 + l * K)
    (hq0 : 0 ≤ T * A - l * (K * m) + r * a ^ 2) (hq' : T = 12 ∨ A * T + l * (K * m) ≤ 4 * r * T * (T - a))
    (k : 295 / 1000 * (T * l * (K * m)) + (T * A - l * (K * m) + r * a ^ 2) + 6 * (-A - 2 * a * r) + 42 * r + 6 * (1 - G) < (1 - s) * T) :
    False := by
  have hV0 : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos Lpos 3
  have hgreen := green_le hL
  have hcard := card_erase_le (L := L)
  have hm1 := mom1 (L := L) (by omega)
  have hm2 := mom2 (L := L) (by omega)
  rw [← add_sum_erase _ _ (mem_univ (0 : Tor 3 L)), eps_zero, zero_add] at hm1
  rw [← add_sum_erase _ _ (mem_univ (0 : Tor 3 L)), eps_zero, zero_pow two_ne_zero, zero_add] at hm2
  have hKm : 0 ≤ K * m := mul_nonneg hK hm
  generalize (L : ℝ) ^ 3 = V at *
  have h1 : ∑ q ∈ univ.erase (0 : Tor 3 L), (T - eps q) * γ q ≤ ∑ q ∈ univ.erase (0 : Tor 3 L),
      (T * l * (K * m) * (1 / eps q) + (T * A - l * (K * m) + r * a ^ 2) + (-A - 2 * a * r) * eps q + r * eps q ^ 2) :=
    sum_le_sum fun q hq => point2 (eps_pos (ne_of_mem_erase hq)) (hγ q) hl hKm (hE q (ne_of_mem_erase hq)) hA hT hr
      (hq'.imp (fun h : T = 12 => (eps_le q).trans h.ge) id)
  have h2 : ∑ q ∈ univ.erase (0 : Tor 3 L), (T - eps q) * γ q = T * (V - s * V) - (6 * V - 6 * V * G) := by
    rw [← s1, ← s2, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun q _ => by ring
  rw [h2, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul, hm1, hm2] at h1
  have h3 := mul_le_mul_of_nonneg_left hgreen (show 0 ≤ T * l * (K * m) by positivity)
  have h4 := mul_le_mul_of_nonneg_right hcard hq0
  have h6 := mul_lt_mul_of_pos_left k hV0
  linarith
/-- **The excluded value for `U ≤ 5.5`.** -/
theorem excluded2 {U : ℝ} {hU : 0 ≤ U} {ψ : Fock (Tor 3 L)} (hL : 30000 ≤ L) (hUp : 0 < U) (hU4 : U ≤ 11 / 2)
    (hψ : (torus 3 L U hU).GS (L ^ 3) ψ) : gam ψ 0 ≠ 30 / 100 * ((L ^ 3 : ℕ) : ℝ) := by
  intro hg
  obtain ⟨G, hG0, hG1, hm, hE, s1, s2⟩ := facts (s := 30 / 100) (U0 := 11 / 2) (by norm_num) (by norm_num) hL hUp hU4 hψ hg
  rw [show G / ((30 / 100 : ℝ) - 1 / 10000) = 10000 / 2999 * G by ring] at hE
  have hK : 0 ≤ 10000 / 2999 * G := by positivity
  rcases le_total (65 / 100) G with h1 | h1
  · have hp := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hG1)
    refine kill2 hL gam_nonneg hE hK hm s1 s2 (65 / 1000) (746 / 100) (461 / 100) (881 / 10000) (by norm_num) (by norm_num) (by norm_num) rfl ?_ (Or.inr ?_) ?_
    · linear_combination (3900 / 2999) * hp + (4836 / 2999) * hG1
    · linear_combination (3900 / 2999) * hp + (14534 / 2999) * hG1
    · linear_combination (468273 / 299900) * hp + (10832441 / 5998000) * h1
  rcases le_total (56 / 100) G with h2 | h2
  · have hp := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)
    refine kill2 hL gam_nonneg hE hK hm s1 s2 (784 / 10000) (846 / 100) (499 / 100) (467 / 10000) (by norm_num) (by norm_num) (by norm_num) rfl ?_ (Or.inr ?_) ?_
    · linear_combination (4704 / 2999) * hp + (14896 / 14995) * h1
    · linear_combination (4704 / 2999) * hp + (406112 / 74975) * h1
    · linear_combination (4397358 / 1874375) * hp + (52779091 / 93718750) * h2
  rcases le_total (21 / 100) G with h3 | h3
  · have hp := mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h2)
    refine kill2 hL gam_nonneg hE hK hm s1 s2 (85 / 1000) (96 / 10) (5245 / 1000) (309 / 10000) (by norm_num) (by norm_num) (by norm_num) rfl ?_ (Or.inr ?_) ?_
    · linear_combination (5100 / 2999) * hp + (17 / 2999) * h2
    · linear_combination (5100 / 2999) * hp + (16337 / 2999) * h2
    · linear_combination (46716 / 14995) * hp + (5783 / 374875) * h2
  · have hp := mul_nonneg (sub_nonneg.mpr hG0) (sub_nonneg.mpr h3)
    refine kill2 hL gam_nonneg hE hK hm s1 s2 (1225 / 10000) 12 0 0 (by norm_num) (by norm_num) le_rfl rfl ?_ (Or.inl rfl) ?_
    · linear_combination (7350 / 2999) * hp + (14063 / 5998) * hG0
    · linear_combination (18669 / 2999) * hp + (883399 / 299900) * h3
end BoseHubbard
