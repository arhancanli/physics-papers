import TwoLevel.Row
import Mathlib.Tactic.NormNum

/-! Lemma 6, rows of the box 3 / 1000: exact numbers, written by programs/gen.py. -/

namespace TwoLevel

noncomputable def b3 : Row (17127 / 2500000000) (69 / 10000000) (227 / 2000000) (45401 / 100000000) (7757 / 50000000000) (13001 / 200000000000) (653 / 10000000000) (1077 / 1000000000) (43081 / 10000000000) (45543 / 50000000000000) (255517 / 10000) (1) where
  G := 12741 / 50000000; Sq := 499993 / 250000; s := 5099 / 20000000; σ := 199997 / 100000; A := 3999931 / 4000000
  B := 159997 / 160000; C := 79997 / 80000; x := 999999934701 / 1000000000000; u₂ := 3187 / 12500000; d₂ := 653 / 20000000000
  G₂ := 7093 / 5000000; Sq₂ := 1999999 / 1000000; s₂ := 14227 / 10000000; t := 50001 / 100000; ea := 5387 / 5000000000
  Ra := 531 / 2500000000; ρa := 22557 / 250000000000000000; v₂ := 9023 / 50000000000000000; G₃ := 14183 / 10000000; Sq₃ := 1999999 / 1000000
  s₃ := 889 / 625000; Rb := 2123 / 10000000000; ρb := 90143 / 1000000000000000000; v₄ := 3 / 100000; t₄ := 25001 / 50000
  e₄ := 13061 / 100000000000; Rc := 1509 / 100000000; ρc := 45543 / 100000000000000; v₅ := 3 / 100000; t₅ := 25001 / 50000
  e₅ := 11423 / 10000000000; R := 761 / 50000000; ρ := 11583 / 25000000000000; g := 10693 / 10000000; δ := 2141 / 2000000
  P1 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hσ := by norm_num
  O := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  P2 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₂ := by norm_num
  ht := by norm_num
  ha := by norm_num
  Oa := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (5421 / 1000000000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv₂ := by norm_num
  P3 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₃ := by norm_num
  h1 := by norm_num
  Ob := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (271 / 50000000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  h2 := by norm_num
  hv₄ := by norm_num
  ht₄ := by norm_num
  he₄ := by norm_num
  Oc := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (903 / 5000000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv' := by norm_num
  hu' := by norm_num
  hd' := by norm_num
  hv₅ := by norm_num
  ht₅ := by norm_num
  he₅ := by norm_num
  Od := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (231 / 1250000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  g0 := by norm_num
  hg := by norm_num
  g1 := by norm_num
  hδ := by norm_num
  hγ := by norm_num
  δ0 := by norm_num
  hc := by norm_num

noncomputable def b4 : Row (13001 / 200000000000) (653 / 10000000000) (1077 / 1000000000) (43081 / 10000000000) (45543 / 50000000000000) (11681 / 2000000000000000) (14667 / 2500000000000000) (24083 / 250000000000000) (38533 / 100000000000000) (10033 / 100000000000000) (65289 / 100) (2) where
  G := 4833 / 2000000000; Sq := 1999999 / 1000000; s := 12083 / 5000000000; σ := 199999 / 100000; A := 3999999347 / 4000000000
  B := 159999 / 160000; C := 79999 / 80000; x := 9999999999941333 / 10000000000000000; u₂ := 24167 / 10000000000; d₂ := 14667 / 5000000000000000
  G₂ := 3363 / 250000000; Sq₂ := 1999999 / 1000000; s₂ := 13453 / 1000000000; t := 50001 / 100000; ea := 96359 / 1000000000000000
  Ra := 187 / 400000000000; ρa := 683 / 1562500000000000000000; v₂ := 683 / 781250000000000000000; G₃ := 269 / 20000000; Sq₃ := 1999999 / 1000000
  s₃ := 13451 / 1000000000; Rb := 187 / 400000000000; ρb := 683 / 1562500000000000000000; v₄ := 1 / 100000; t₄ := 50001 / 100000
  e₄ := 5867 / 500000000000000; Rc := 313 / 62500000; ρc := 50161 / 1000000000000000; v₅ := 1 / 100000; t₅ := 50001 / 100000
  e₅ := 511 / 5000000000000; R := 313 / 62500000; ρ := 50161 / 1000000000000000; g := 1779 / 125000000; δ := 14233 / 1000000000
  P1 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hσ := by norm_num
  O := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  P2 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₂ := by norm_num
  ht := by norm_num
  ha := by norm_num
  Oa := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (1467 / 250000000000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv₂ := by norm_num
  P3 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₃ := by norm_num
  h1 := by norm_num
  Ob := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (1467 / 250000000000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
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
