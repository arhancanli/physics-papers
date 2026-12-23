/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.Condensate

/-!
# Control: a false statement with the same proof is refused

`accepted` is the theorem `excluded2` of the file `Excluded30` with its proof, word for word: `γ_0 = 0.30 N` is impossible for `0 < U ≤ 5.5`.
`refused` is the same text with `U ≤ 1000` in place of `U ≤ 5.5`. This statement is false for large `L`: `γ_0` depends continuously on `U`, it is `N` at
`U = 0`, and at `U = 1000` it is at most `2(U + 3)/(U - 220) < 3` by part (b) of the theorem on the insulator in the paper, so it takes the value
`0.30 N` in between. The compiler must report errors in `refused` and nowhere else.
-/

namespace BoseHubbard
open Finset
variable {L : ℕ} [NeZero L]

theorem accepted {U : ℝ} {hU : 0 ≤ U} {ψ : Fock (Tor 3 L)} (hL : 30000 ≤ L) (hUp : 0 < U) (hU4 : U ≤ 11 / 2)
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

theorem refused {U : ℝ} {hU : 0 ≤ U} {ψ : Fock (Tor 3 L)} (hL : 30000 ≤ L) (hUp : 0 < U) (hU4 : U ≤ 1000)
    (hψ : (torus 3 L U hU).GS (L ^ 3) ψ) : gam ψ 0 ≠ 30 / 100 * ((L ^ 3 : ℕ) : ℝ) := by
  intro hg
  obtain ⟨G, hG0, hG1, hm, hE, s1, s2⟩ := facts (s := 30 / 100) (U0 := 1000) (by norm_num) (by norm_num) hL hUp hU4 hψ hg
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
