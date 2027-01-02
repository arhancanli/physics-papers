import TwoLevel.Row
import Mathlib.Tactic.NormNum

/-! Lemma 6, rows of the box 21 / 5000: exact numbers, written by programs/gen.py. -/

namespace TwoLevel

noncomputable def a0 : Row (21 / 5000) (21 / 5000) (21 / 5000) (21 / 5000) (21 / 5000) (1629 / 1250000) (7097 / 5000000) (6383 / 1000000) (3209 / 125000) (3183 / 4000000) (20513 / 20000) (1 / 8) where
  G := 1673 / 50000; Sq := 98747 / 50000; s := 1793 / 50000; σ := 39473 / 20000; A := 989533 / 1000000
  B := 491779 / 500000; C := 967171 / 1000000; x := 9985807 / 10000000; u₂ := 36099 / 1000000; d₂ := 70991 / 100000000
  G₂ := 9133 / 100000; Sq₂ := 994387 / 500000; s₂ := 447 / 4000; t := 10091 / 20000; ea := 38369 / 5000000
  Ra := 1553 / 500000; ρa := 1211 / 62500000; v₂ := 1211 / 31250000; G₃ := 4151 / 50000; Sq₃ := 499271 / 250000
  s₃ := 1991 / 20000; Rb := 2937 / 1000000; ρb := 693 / 40000000; v₄ := 26177 / 1000000; t₄ := 25423 / 50000
  e₄ := 723 / 250000; Rc := 87 / 6250; ρc := 7959 / 20000000; v₅ := 13097 / 500000; t₅ := 25439 / 50000
  e₅ := 78119 / 10000000; R := 293 / 20000; ρ := 551 / 1250000; g := 46619 / 500000; δ := 643 / 6250
  P1 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hσ := by norm_num
  O := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  P2 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₂ := by norm_num
  ht := by norm_num
  ha := by norm_num
  Oa := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (1667 / 500000) _ (.two (27 / 2500) _ (.two (1513 / 25000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv₂ := by norm_num
  P3 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₃ := by norm_num
  h1 := by norm_num
  Ob := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (3099 / 1000000) _ (.two (4603 / 500000) _ (.two (2739 / 50000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  h2 := by norm_num
  hv₄ := by norm_num
  ht₄ := by norm_num
  he₄ := by norm_num
  Oc := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (1471 / 100000) _ (.two (307 / 12500) _ (.two (7263 / 100000) _ (.one (463 / 2500) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv' := by norm_num
  hu' := by norm_num
  hd' := by norm_num
  hv₅ := by norm_num
  ht₅ := by norm_num
  he₅ := by norm_num
  Od := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (317 / 20000) _ (.two (179 / 6250) _ (.two (4127 / 50000) _ (.one (2093 / 10000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  g0 := by norm_num
  hg := by norm_num
  g1 := by norm_num
  hδ := by norm_num
  hγ := by norm_num
  δ0 := by norm_num
  hc := by norm_num

noncomputable def a1 : Row (1629 / 1250000) (7097 / 5000000) (6383 / 1000000) (3209 / 125000) (3183 / 4000000) (21311 / 50000000) (5491 / 12500000) (72053 / 10000000) (28849 / 1000000) (64367 / 1000000000) (26299 / 25000) (1 / 4) where
  G := 19789 / 1000000; Sq := 1992743 / 1000000; s := 4121 / 200000; σ := 199231 / 100000; A := 1245569 / 1250000
  B := 248799 / 250000; C := 9903967 / 10000000; x := 49978037 / 50000000; u₂ := 4129 / 200000; d₂ := 10983 / 50000000
  G₂ := 95927 / 1000000; Sq₂ := 199753 / 100000; s₂ := 11871 / 100000; t := 50153 / 100000; ea := 37443 / 5000000
  Ra := 1347 / 1000000; ρa := 18159 / 5000000000; v₂ := 18159 / 2500000000; G₃ := 94351 / 1000000; Sq₃ := 1999107 / 1000000
  s₃ := 1163 / 10000; Rb := 1311 / 1000000; ρb := 17201 / 5000000000; v₄ := 76753 / 10000000; t₄ := 10057 / 20000
  e₄ := 97049 / 100000000; Rc := 999 / 250000; ρc := 4023 / 125000000; v₅ := 7677 / 1000000; t₅ := 6287 / 12500
  e₅ := 38239 / 5000000; R := 4879 / 1000000; ρ := 23989 / 500000000; g := 87999 / 1000000; δ := 6031 / 62500
  P1 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hσ := by norm_num
  O := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  P2 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₂ := by norm_num
  ht := by norm_num
  ha := by norm_num
  Oa := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (1383 / 1000000) _ (.two (521 / 125000) _ (.two (1837 / 50000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv₂ := by norm_num
  P3 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₃ := by norm_num
  h1 := by norm_num
  Ob := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (1343 / 1000000) _ (.two (3947 / 1000000) _ (.two (3553 / 100000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  h2 := by norm_num
  hv₄ := by norm_num
  ht₄ := by norm_num
  he₄ := by norm_num
  Oc := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (4143 / 1000000) _ (.two (9461 / 1000000) _ (.two (2581 / 50000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv' := by norm_num
  hu' := by norm_num
  hd' := by norm_num
  hv₅ := by norm_num
  ht₅ := by norm_num
  he₅ := by norm_num
  Od := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (1109 / 200000) _ (.two (1863 / 100000) _ (.two (807 / 10000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  g0 := by norm_num
  hg := by norm_num
  g1 := by norm_num
  hδ := by norm_num
  hγ := by norm_num
  δ0 := by norm_num
  hc := by norm_num

noncomputable def a2 : Row (21311 / 50000000) (5491 / 12500000) (72053 / 10000000) (28849 / 1000000) (64367 / 1000000000) (28319 / 100000000) (14223 / 50000000) (67707 / 10000000) (3387 / 125000) (27579 / 5000000000) (55331 / 50000) (1 / 2) where
  G := 1627 / 100000; Sq := 399623 / 200000; s := 8409 / 500000; σ := 199783 / 100000; A := 9989021 / 10000000
  B := 9986439 / 10000000; C := 4986441 / 5000000; x := 24992889 / 25000000; u₂ := 4207 / 250000; d₂ := 889 / 6250000
  G₂ := 46437 / 500000; Sq₂ := 999651 / 500000; s₂ := 11407 / 100000; t := 12513 / 25000; ea := 16981 / 2500000
  Ra := 4431 / 5000000; ρa := 15709 / 10000000000; v₂ := 15709 / 5000000000; G₃ := 92751 / 1000000; Sq₃ := 31241 / 15625
  s₃ := 2847 / 25000; Rb := 1767 / 2000000; ρb := 15613 / 10000000000; v₄ := 21689 / 10000000; t₄ := 6261 / 12500
  e₄ := 65323 / 100000000; Rc := 1173 / 1000000; ρc := 27579 / 10000000000; v₅ := 21691 / 10000000; t₅ := 10019 / 20000
  e₅ := 70571 / 10000000; R := 1983 / 1000000; ρ := 78817 / 10000000000; g := 84101 / 1000000; δ := 3673 / 40000
  P1 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hσ := by norm_num
  O := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  P2 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₂ := by norm_num
  ht := by norm_num
  ha := by norm_num
  Oa := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (4507 / 5000000) _ (.two (2631 / 1000000) _ (.two (289 / 10000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv₂ := by norm_num
  P3 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₃ := by norm_num
  h1 := by norm_num
  Ob := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (1797 / 2000000) _ (.two (2617 / 1000000) _ (.two (2881 / 100000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  h2 := by norm_num
  hv₄ := by norm_num
  ht₄ := by norm_num
  he₄ := by norm_num
  Oc := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (1679 / 1000000) _ (.two (1589 / 100000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv' := by norm_num
  hu' := by norm_num
  hd' := by norm_num
  hv₅ := by norm_num
  ht₅ := by norm_num
  he₅ := by norm_num
  Od := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (2049 / 1000000) _ (.two (2913 / 500000) _ (.two (2147 / 50000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  g0 := by norm_num
  hg := by norm_num
  g1 := by norm_num
  hδ := by norm_num
  hγ := by norm_num
  δ0 := by norm_num
  hc := by norm_num

end TwoLevel
