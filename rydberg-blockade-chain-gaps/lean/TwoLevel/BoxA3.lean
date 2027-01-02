import TwoLevel.Row
import Mathlib.Tactic.NormNum

/-! Lemma 6, rows of the box 21 / 5000: exact numbers, written by programs/gen.py. -/

namespace TwoLevel

noncomputable def a6 : Row (14773 / 250000000) (14811 / 250000000) (2389 / 2000000) (5973 / 1250000) (12647 / 25000000000) (69739 / 10000000000) (1749 / 250000000) (6227 / 50000000) (49817 / 100000000) (6433 / 100000000000) (50581 / 10000) (8) where
  G := 26267 / 10000000; Sq := 999881 / 500000; s := 13203 / 5000000; σ := 7999 / 4000; A := 99985189 / 100000000
  B := 6399 / 6400; C := 3199 / 3200; x := 4999965021 / 5000000000; u₂ := 3301 / 1250000; d₂ := 1749 / 500000000
  G₂ := 3719 / 250000; Sq₂ := 124999 / 62500; s₂ := 15333 / 1000000; t := 50007 / 100000; ea := 2491 / 20000000
  Ra := 1583 / 100000000; ρa := 25059 / 50000000000000; v₂ := 1253 / 1250000000000; G₃ := 119 / 8000; Sq₃ := 999993 / 500000
  s₃ := 3833 / 250000; Rb := 1583 / 100000000; ρb := 25059 / 50000000000000; v₄ := 24999 / 100000000; t₄ := 12503 / 25000
  e₄ := 701 / 50000000; Rc := 317 / 2500000; ρc := 6433 / 200000000000; v₅ := 24999 / 100000000; t₅ := 50013 / 100000
  e₅ := 13153 / 100000000; R := 283 / 2000000; ρ := 8011 / 200000000000; g := 11473 / 1000000; δ := 11607 / 1000000
  P1 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hσ := by norm_num
  O := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  P2 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₂ := by norm_num
  ht := by norm_num
  ha := by norm_num
  Oa := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (1639 / 100000000) _ (.two (2613 / 5000000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv₂ := by norm_num
  P3 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₃ := by norm_num
  h1 := by norm_num
  Ob := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (1639 / 100000000) _ (.two (209 / 400000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  h2 := by norm_num
  hv₄ := by norm_num
  ht₄ := by norm_num
  he₄ := by norm_num
  Oc := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (1317 / 10000000) _ (.two (1561 / 1000000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv' := by norm_num
  hu' := by norm_num
  hd' := by norm_num
  hv₅ := by norm_num
  ht₅ := by norm_num
  he₅ := by norm_num
  Od := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (3 / 20000) _ (.two (2051 / 1000000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  g0 := by norm_num
  hg := by norm_num
  g1 := by norm_num
  hδ := by norm_num
  hγ := by norm_num
  δ0 := by norm_num
  hc := by norm_num

noncomputable def a7 : Row (69739 / 10000000000) (1749 / 250000000) (6227 / 50000000) (49817 / 100000000) (6433 / 100000000000) (76907 / 1000000000000) (7721 / 100000000000) (12883 / 10000000000) (51533 / 10000000000) (45543 / 50000000000000) (63961 / 2500) (16) where
  G := 5543 / 20000000; Sq := 1999971 / 1000000; s := 27731 / 100000000; σ := 199997 / 100000; A := 99998251 / 100000000
  B := 159997 / 160000; C := 79997 / 80000; x := 999999922791 / 1000000000000; u₂ := 6933 / 25000000; d₂ := 7721 / 200000000000
  G₂ := 3879 / 2500000; Sq₂ := 1999999 / 1000000; s₂ := 3113 / 2000000; t := 50001 / 100000; ea := 6443 / 5000000000
  Ra := 967 / 5000000000; ρa := 9351 / 125000000000000000; v₂ := 7481 / 50000000000000000; G₃ := 7757 / 5000000; Sq₃ := 1999999 / 1000000
  s₃ := 15563 / 10000000; Rb := 1933 / 10000000000; ρb := 7473 / 100000000000000000; v₄ := 3 / 100000; t₄ := 25001 / 50000
  e₄ := 15443 / 100000000000; Rc := 1509 / 100000000; ρc := 45543 / 100000000000000; v₅ := 3 / 100000; t₅ := 25001 / 50000
  e₅ := 2731 / 2000000000; R := 381 / 25000000; ρ := 46453 / 100000000000000; g := 1169 / 1000000; δ := 1463 / 1250000
  P1 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hσ := by norm_num
  O := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  P2 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₂ := by norm_num
  ht := by norm_num
  ha := by norm_num
  Oa := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (1439 / 250000000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv₂ := by norm_num
  P3 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₃ := by norm_num
  h1 := by norm_num
  Ob := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (1151 / 200000000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  h2 := by norm_num
  hv₄ := by norm_num
  ht₄ := by norm_num
  he₄ := by norm_num
  Oc := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (1807 / 10000000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv' := by norm_num
  hu' := by norm_num
  hd' := by norm_num
  hv₅ := by norm_num
  ht₅ := by norm_num
  he₅ := by norm_num
  Od := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (929 / 5000000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  g0 := by norm_num
  hg := by norm_num
  g1 := by norm_num
  hδ := by norm_num
  hγ := by norm_num
  δ0 := by norm_num
  hc := by norm_num

noncomputable def a8 : Row (76907 / 1000000000000) (7721 / 100000000000) (12883 / 10000000000) (51533 / 10000000000) (45543 / 50000000000000) (41671 / 5000000000000000) (327 / 39062500000000) (13769 / 100000000000000) (55077 / 100000000000000) (10033 / 100000000000000) (327281 / 500) (32) where
  G := 28867 / 10000000000; Sq := 1999999 / 1000000; s := 7217 / 2500000000; σ := 199999 / 100000; A := 99999980697 / 100000000000
  B := 159999 / 160000; C := 79999 / 80000; x := 999999999991629 / 1000000000000000; u₂ := 28869 / 10000000000; d₂ := 327 / 78125000000000
  G₂ := 16083 / 1000000000; Sq₂ := 1999999 / 1000000; s₂ := 4021 / 250000000; t := 50001 / 100000; ea := 3443 / 25000000000000
  Ra := 4727 / 10000000000000; ρa := 4469 / 10000000000000000000000; v₂ := 4469 / 5000000000000000000000; G₃ := 16081 / 1000000000; Sq₃ := 1999999 / 1000000
  s₃ := 8041 / 500000000; Rb := 4727 / 10000000000000; ρb := 4469 / 10000000000000000000000; v₄ := 1 / 100000; t₄ := 50001 / 100000
  e₄ := 16743 / 1000000000000000; Rc := 313 / 62500000; ρc := 50161 / 1000000000000000; v₅ := 1 / 100000; t₅ := 50001 / 100000
  e₅ := 7303 / 50000000000000; R := 313 / 62500000; ρ := 50161 / 1000000000000000; g := 15697 / 1000000000; δ := 7849 / 500000000
  P1 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hσ := by norm_num
  O := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  P2 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₂ := by norm_num
  ht := by norm_num
  ha := by norm_num
  Oa := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (151 / 25000000000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv₂ := by norm_num
  P3 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₃ := by norm_num
  h1 := by norm_num
  Ob := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (151 / 25000000000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  h2 := by norm_num
  hv₄ := by norm_num
  ht₄ := by norm_num
  he₄ := by norm_num
  Oc := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (6001 / 100000000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv' := by norm_num
  hu' := by norm_num
  hd' := by norm_num
  hv₅ := by norm_num
  ht₅ := by norm_num
  he₅ := by norm_num
  Od := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (6001 / 100000000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  g0 := by norm_num
  hg := by norm_num
  g1 := by norm_num
  hδ := by norm_num
  hγ := by norm_num
  δ0 := by norm_num
  hc := by norm_num

end TwoLevel
