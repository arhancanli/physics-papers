/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.Insulator

/-!
# Control: proofs of changed statements are refused

Each part repeats theorems of the project with their proofs, in a namespace of its own. In the parts `accepted_...` nothing is changed. In the parts `refused_...`
one number in the statements is changed and the proof is left as it is, except that `refused_condensate` changes the number also where the proof repeats it. The compiler must report no error in the former and at least one error in each of the latter.
-/

namespace BoseHubbard
open Finset
open scoped ComplexConjugate InnerProductSpace

/-! `accepted_condensate`: word for word the theorem `excluded2` of the file `Excluded30`: for `0 < U ≤ 5.5` the value `γ_0 = 0.30 N` is impossible. -/
namespace accepted_condensate
variable {L : ℕ} [NeZero L]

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

end accepted_condensate

/-! `refused_condensate`: the same with `U ≤ 1000`; false, since `γ_0/N` is a continuous function of `U` and goes from 1 to at most `2/N`. -/
namespace refused_condensate
variable {L : ℕ} [NeZero L]

theorem excluded2 {U : ℝ} {hU : 0 ≤ U} {ψ : Fock (Tor 3 L)} (hL : 30000 ≤ L) (hUp : 0 < U) (hU4 : U ≤ 1000)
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

end refused_condensate

/-! `accepted_insulator`: word for word three theorems of the file `Insulator`, for `U ≥ 468`. -/
namespace accepted_insulator
variable {d L : ℕ} [NeZero L] {U : ℝ}

theorem gap_up (hL : 2 ≤ L) (hU : 468 ≤ U) (hU0 : 0 ≤ U) :
    (torus 3 L U hU0).E (L ^ 3) + (U - 85) ≤ (torus 3 L U hU0).E (L ^ 3 + 1)
      ∧ (torus 3 L U hU0).E (L ^ 3) - 85 ≤ (torus 3 L U hU0).E (L ^ 3 - 1) := by
  have h1 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ (NeZero.pos L)
  have hk : ((2 * (3 : ℕ) : NNReal) : ℝ) = 6 := by push_cast; norm_num
  have hU' : 78 * ((2 * (3 : ℕ) : NNReal) : ℝ) ≤ U := by rw [hk]; linarith
  have a := Mott.gap (torus_unif (d := 3) hL hU0) hU' (by linarith) (N := L ^ 3 + 1) (by rw [card_tor]; omega)
  have b := Mott.gap (torus_unif (d := 3) hL hU0) hU' (by linarith) (N := L ^ 3 - 1) (by rw [card_tor]; omega)
  rw [card_tor, hk] at a b
  rw [Nat.cast_sub h1] at b
  push_cast at a b
  constructor <;> linarith

theorem gam_le (hL : 2 ≤ L) (hU : 468 ≤ U) (hU0 : 0 ≤ U) {ψ : Fock (Tor 3 L)} (hψ : (torus 3 L U hU0).GS (L ^ 3) ψ) : gam ψ 0 ≤ 2 := by
  have h1 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ (NeZero.pos L)
  obtain ⟨g1, g2⟩ := gap_up hL hU hU0
  have r := sum_rule_p hψ 0
  have e0 : eps (0 : Tor 3 L) = 0 := by simp [eps]
  have hV : (((L ^ 3 : ℕ) : ℝ) / Vol 3 L) = 1 := by
    rw [Vol_eq]; push_cast; exact div_self (pow_pos Lpos 3).ne'
  have a := (torus 3 L U hU0).E_le (L ^ 3 + 1) (adk 0 ψ) (ap_mem hψ.mem)
  have b := (torus 3 L U hU0).E_le (L ^ 3 - 1) (ak 0 ψ) (am_mem h1 hψ.mem)
  rw [adk_norm hψ.norm] at a r
  change _ * gam ψ 0 ≤ _ at b
  change _ + (_ - _ * gam ψ 0) = _ at r
  rw [e0, hV] at r
  have hg : 0 ≤ gam ψ 0 := by rw [gam]; positivity
  push_cast at r
  nlinarith [mul_le_mul_of_nonneg_right g1 (by linarith : (0 : ℝ) ≤ gam ψ 0 + 1), mul_le_mul_of_nonneg_right g2 hg]

theorem insulator (hL : 2 ≤ L) (hU : 468 ≤ U) {ψ : Fock (Tor 3 L)} (hψ : IsGround L U (L ^ 3) ψ) : gamma0 ψ ≤ 2 := by
  have hU0 : 0 ≤ U := by linarith
  obtain ⟨φ, hφ⟩ := (torus 3 L U hU0).exists_gs (L ^ 3)
  obtain ⟨r, hr, rfl⟩ := ground_gs hψ hφ
  have h3 : gam (r • φ) 0 = gam φ 0 := by rw [gam, gam, map_smul, norm_smul, hr, one_mul]
  rw [gamma0_eq, h3]
  exact gam_le hL hU hU0 hφ

end accepted_insulator

/-! `refused_insulator_1`: the same with `U ≥ 5`; the bound on `gamma0 ψ` is then false by `insulator_from_five_is_false`. -/
namespace refused_insulator_1
variable {d L : ℕ} [NeZero L] {U : ℝ}

theorem gap_up (hL : 2 ≤ L) (hU : 5 ≤ U) (hU0 : 0 ≤ U) :
    (torus 3 L U hU0).E (L ^ 3) + (U - 85) ≤ (torus 3 L U hU0).E (L ^ 3 + 1)
      ∧ (torus 3 L U hU0).E (L ^ 3) - 85 ≤ (torus 3 L U hU0).E (L ^ 3 - 1) := by
  have h1 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ (NeZero.pos L)
  have hk : ((2 * (3 : ℕ) : NNReal) : ℝ) = 6 := by push_cast; norm_num
  have hU' : 78 * ((2 * (3 : ℕ) : NNReal) : ℝ) ≤ U := by rw [hk]; linarith
  have a := Mott.gap (torus_unif (d := 3) hL hU0) hU' (by linarith) (N := L ^ 3 + 1) (by rw [card_tor]; omega)
  have b := Mott.gap (torus_unif (d := 3) hL hU0) hU' (by linarith) (N := L ^ 3 - 1) (by rw [card_tor]; omega)
  rw [card_tor, hk] at a b
  rw [Nat.cast_sub h1] at b
  push_cast at a b
  constructor <;> linarith

theorem gam_le (hL : 2 ≤ L) (hU : 5 ≤ U) (hU0 : 0 ≤ U) {ψ : Fock (Tor 3 L)} (hψ : (torus 3 L U hU0).GS (L ^ 3) ψ) : gam ψ 0 ≤ 2 := by
  have h1 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ (NeZero.pos L)
  obtain ⟨g1, g2⟩ := gap_up hL hU hU0
  have r := sum_rule_p hψ 0
  have e0 : eps (0 : Tor 3 L) = 0 := by simp [eps]
  have hV : (((L ^ 3 : ℕ) : ℝ) / Vol 3 L) = 1 := by
    rw [Vol_eq]; push_cast; exact div_self (pow_pos Lpos 3).ne'
  have a := (torus 3 L U hU0).E_le (L ^ 3 + 1) (adk 0 ψ) (ap_mem hψ.mem)
  have b := (torus 3 L U hU0).E_le (L ^ 3 - 1) (ak 0 ψ) (am_mem h1 hψ.mem)
  rw [adk_norm hψ.norm] at a r
  change _ * gam ψ 0 ≤ _ at b
  change _ + (_ - _ * gam ψ 0) = _ at r
  rw [e0, hV] at r
  have hg : 0 ≤ gam ψ 0 := by rw [gam]; positivity
  push_cast at r
  nlinarith [mul_le_mul_of_nonneg_right g1 (by linarith : (0 : ℝ) ≤ gam ψ 0 + 1), mul_le_mul_of_nonneg_right g2 hg]

theorem insulator (hL : 2 ≤ L) (hU : 5 ≤ U) {ψ : Fock (Tor 3 L)} (hψ : IsGround L U (L ^ 3) ψ) : gamma0 ψ ≤ 2 := by
  have hU0 : 0 ≤ U := by linarith
  obtain ⟨φ, hφ⟩ := (torus 3 L U hU0).exists_gs (L ^ 3)
  obtain ⟨r, hr, rfl⟩ := ground_gs hψ hφ
  have h3 : gam (r • φ) 0 = gam φ 0 := by rw [gam, gam, map_smul, norm_smul, hr, one_mul]
  rw [gamma0_eq, h3]
  exact gam_le hL hU hU0 hφ

end refused_insulator_1

/-! `refused_insulator_2`: the same with at most 1 particle at momentum zero instead of 2; false, since `γ_0 > 1` (Section 3.2 of the paper). -/
namespace refused_insulator_2
variable {d L : ℕ} [NeZero L] {U : ℝ}

theorem gap_up (hL : 2 ≤ L) (hU : 468 ≤ U) (hU0 : 0 ≤ U) :
    (torus 3 L U hU0).E (L ^ 3) + (U - 85) ≤ (torus 3 L U hU0).E (L ^ 3 + 1)
      ∧ (torus 3 L U hU0).E (L ^ 3) - 85 ≤ (torus 3 L U hU0).E (L ^ 3 - 1) := by
  have h1 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ (NeZero.pos L)
  have hk : ((2 * (3 : ℕ) : NNReal) : ℝ) = 6 := by push_cast; norm_num
  have hU' : 78 * ((2 * (3 : ℕ) : NNReal) : ℝ) ≤ U := by rw [hk]; linarith
  have a := Mott.gap (torus_unif (d := 3) hL hU0) hU' (by linarith) (N := L ^ 3 + 1) (by rw [card_tor]; omega)
  have b := Mott.gap (torus_unif (d := 3) hL hU0) hU' (by linarith) (N := L ^ 3 - 1) (by rw [card_tor]; omega)
  rw [card_tor, hk] at a b
  rw [Nat.cast_sub h1] at b
  push_cast at a b
  constructor <;> linarith

theorem gam_le (hL : 2 ≤ L) (hU : 468 ≤ U) (hU0 : 0 ≤ U) {ψ : Fock (Tor 3 L)} (hψ : (torus 3 L U hU0).GS (L ^ 3) ψ) : gam ψ 0 ≤ 1 := by
  have h1 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ (NeZero.pos L)
  obtain ⟨g1, g2⟩ := gap_up hL hU hU0
  have r := sum_rule_p hψ 0
  have e0 : eps (0 : Tor 3 L) = 0 := by simp [eps]
  have hV : (((L ^ 3 : ℕ) : ℝ) / Vol 3 L) = 1 := by
    rw [Vol_eq]; push_cast; exact div_self (pow_pos Lpos 3).ne'
  have a := (torus 3 L U hU0).E_le (L ^ 3 + 1) (adk 0 ψ) (ap_mem hψ.mem)
  have b := (torus 3 L U hU0).E_le (L ^ 3 - 1) (ak 0 ψ) (am_mem h1 hψ.mem)
  rw [adk_norm hψ.norm] at a r
  change _ * gam ψ 0 ≤ _ at b
  change _ + (_ - _ * gam ψ 0) = _ at r
  rw [e0, hV] at r
  have hg : 0 ≤ gam ψ 0 := by rw [gam]; positivity
  push_cast at r
  nlinarith [mul_le_mul_of_nonneg_right g1 (by linarith : (0 : ℝ) ≤ gam ψ 0 + 1), mul_le_mul_of_nonneg_right g2 hg]

theorem insulator (hL : 2 ≤ L) (hU : 468 ≤ U) {ψ : Fock (Tor 3 L)} (hψ : IsGround L U (L ^ 3) ψ) : gamma0 ψ ≤ 1 := by
  have hU0 : 0 ≤ U := by linarith
  obtain ⟨φ, hφ⟩ := (torus 3 L U hU0).exists_gs (L ^ 3)
  obtain ⟨r, hr, rfl⟩ := ground_gs hψ hφ
  have h3 : gam (r • φ) 0 = gam φ 0 := by rw [gam, gam, map_smul, norm_smul, hr, one_mul]
  rw [gamma0_eq, h3]
  exact gam_le hL hU hU0 hφ

end refused_insulator_2

/-! `refused_insulator_3`: the same with the full amount `U` for an added particle instead of `U - 85`; the proof does not give this. -/
namespace refused_insulator_3
variable {d L : ℕ} [NeZero L] {U : ℝ}

theorem gap_up (hL : 2 ≤ L) (hU : 468 ≤ U) (hU0 : 0 ≤ U) :
    (torus 3 L U hU0).E (L ^ 3) + U ≤ (torus 3 L U hU0).E (L ^ 3 + 1)
      ∧ (torus 3 L U hU0).E (L ^ 3) - 85 ≤ (torus 3 L U hU0).E (L ^ 3 - 1) := by
  have h1 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ (NeZero.pos L)
  have hk : ((2 * (3 : ℕ) : NNReal) : ℝ) = 6 := by push_cast; norm_num
  have hU' : 78 * ((2 * (3 : ℕ) : NNReal) : ℝ) ≤ U := by rw [hk]; linarith
  have a := Mott.gap (torus_unif (d := 3) hL hU0) hU' (by linarith) (N := L ^ 3 + 1) (by rw [card_tor]; omega)
  have b := Mott.gap (torus_unif (d := 3) hL hU0) hU' (by linarith) (N := L ^ 3 - 1) (by rw [card_tor]; omega)
  rw [card_tor, hk] at a b
  rw [Nat.cast_sub h1] at b
  push_cast at a b
  constructor <;> linarith

theorem gam_le (hL : 2 ≤ L) (hU : 468 ≤ U) (hU0 : 0 ≤ U) {ψ : Fock (Tor 3 L)} (hψ : (torus 3 L U hU0).GS (L ^ 3) ψ) : gam ψ 0 ≤ 2 := by
  have h1 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ (NeZero.pos L)
  obtain ⟨g1, g2⟩ := gap_up hL hU hU0
  have r := sum_rule_p hψ 0
  have e0 : eps (0 : Tor 3 L) = 0 := by simp [eps]
  have hV : (((L ^ 3 : ℕ) : ℝ) / Vol 3 L) = 1 := by
    rw [Vol_eq]; push_cast; exact div_self (pow_pos Lpos 3).ne'
  have a := (torus 3 L U hU0).E_le (L ^ 3 + 1) (adk 0 ψ) (ap_mem hψ.mem)
  have b := (torus 3 L U hU0).E_le (L ^ 3 - 1) (ak 0 ψ) (am_mem h1 hψ.mem)
  rw [adk_norm hψ.norm] at a r
  change _ * gam ψ 0 ≤ _ at b
  change _ + (_ - _ * gam ψ 0) = _ at r
  rw [e0, hV] at r
  have hg : 0 ≤ gam ψ 0 := by rw [gam]; positivity
  push_cast at r
  nlinarith [mul_le_mul_of_nonneg_right g1 (by linarith : (0 : ℝ) ≤ gam ψ 0 + 1), mul_le_mul_of_nonneg_right g2 hg]

theorem insulator (hL : 2 ≤ L) (hU : 468 ≤ U) {ψ : Fock (Tor 3 L)} (hψ : IsGround L U (L ^ 3) ψ) : gamma0 ψ ≤ 2 := by
  have hU0 : 0 ≤ U := by linarith
  obtain ⟨φ, hφ⟩ := (torus 3 L U hU0).exists_gs (L ^ 3)
  obtain ⟨r, hr, rfl⟩ := ground_gs hψ hφ
  have h3 : gam (r • φ) 0 = gam φ 0 := by rw [gam, gam, map_smul, norm_smul, hr, one_mul]
  rw [gamma0_eq, h3]
  exact gam_le hL hU hU0 hφ

end refused_insulator_3

end BoseHubbard
