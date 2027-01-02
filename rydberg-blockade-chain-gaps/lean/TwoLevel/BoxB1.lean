import TwoLevel.Row
import Mathlib.Tactic.NormNum

/-! Lemma 6, rows of the box 3 / 1000: exact numbers, written by programs/gen.py. -/

namespace TwoLevel

noncomputable def b0 : Row (3 / 1000) (3 / 1000) (3 / 1000) (3 / 1000) (3 / 1000) (63757 / 100000000) (4349 / 6250000) (28239 / 10000000) (1419 / 125000) (37697 / 100000000) (149943 / 100000) (1 / 8) where
  G := 23929 / 1000000; Sq := 1982071 / 1000000; s := 6283 / 250000; σ := 198143 / 100000; A := 620323 / 625000
  B := 988407 / 1000000; C := 976841 / 1000000; x := 49965209 / 50000000; u₂ := 101 / 4000; d₂ := 17399 / 50000000
  G₂ := 15913 / 250000; Sq₂ := 498153 / 250000; s₂ := 36469 / 500000; t := 50317 / 100000; ea := 33581 / 10000000
  Ra := 387 / 200000; ρa := 7511 / 1000000000; v₂ := 7511 / 500000000; G₃ := 28843 / 500000; Sq₃ := 999289 / 500000
  s₃ := 6521 / 100000; Rb := 933 / 500000; ρb := 69849 / 10000000000; v₄ := 4621 / 250000; t₄ := 50603 / 100000
  e₄ := 7009 / 5000000; Rc := 4809 / 500000; ρc := 377 / 2000000; v₅ := 18493 / 1000000; t₅ := 50619 / 100000
  e₅ := 17609 / 5000000; R := 4957 / 500000; ρ := 5007 / 25000000; g := 62629 / 1000000; δ := 16707 / 250000
  P1 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hσ := by norm_num
  O := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  P2 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₂ := by norm_num
  ht := by norm_num
  ha := by norm_num
  Oa := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (393 / 200000) _ (.two (2103 / 500000) _ (.two (3323 / 100000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv₂ := by norm_num
  P3 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₃ := by norm_num
  h1 := by norm_num
  Ob := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (189 / 100000) _ (.two (153 / 40000) _ (.two (309 / 10000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  h2 := by norm_num
  hv₄ := by norm_num
  ht₄ := by norm_num
  he₄ := by norm_num
  Oc := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (489 / 50000) _ (.two (661 / 50000) _ (.two (4291 / 100000) _ (.two (311 / 2500) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv' := by norm_num
  hu' := by norm_num
  hd' := by norm_num
  hv₅ := by norm_num
  ht₅ := by norm_num
  he₅ := by norm_num
  Od := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (1013 / 100000) _ (.two (719 / 50000) _ (.two (593 / 12500) _ (.one (84 / 625) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  g0 := by norm_num
  hg := by norm_num
  g1 := by norm_num
  hδ := by norm_num
  hγ := by norm_num
  δ0 := by norm_num
  hc := by norm_num

noncomputable def b1 : Row (63757 / 100000000) (4349 / 6250000) (28239 / 10000000) (1419 / 125000) (37697 / 100000000) (42699 / 500000000) (88469 / 1000000000) (5571 / 5000000) (22293 / 5000000) (13637 / 1000000000) (22483 / 10000) (1 / 4) where
  G := 90653 / 10000000; Sq := 399293 / 200000; s := 92327 / 10000000; σ := 199637 / 100000; A := 9982613 / 10000000
  B := 9977317 / 10000000; C := 1990929 / 2000000; x := 249977883 / 250000000; u₂ := 92411 / 10000000; d₂ := 8847 / 200000000
  G₂ := 42281 / 1000000; Sq₂ := 1999069 / 1000000; s₂ := 46187 / 1000000; t := 6259 / 12500; ea := 361 / 312500
  Ra := 3339 / 10000000; ρa := 22307 / 100000000000; v₂ := 22307 / 50000000000; G₃ := 5191 / 125000; Sq₃ := 999911 / 500000
  s₃ := 4529 / 100000; Rb := 3287 / 10000000; ρb := 21617 / 100000000000; v₄ := 9067 / 2500000; t₄ := 2507 / 5000
  e₄ := 8953 / 50000000; Rc := 1843 / 1000000; ρc := 68181 / 10000000000; v₅ := 2267 / 625000; t₅ := 25071 / 50000
  e₅ := 3007 / 2500000; R := 987 / 500000; ρ := 39109 / 5000000000; g := 34907 / 1000000; δ := 3617 / 100000
  P1 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hσ := by norm_num
  O := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  P2 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₂ := by norm_num
  ht := by norm_num
  ha := by norm_num
  Oa := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (2189 / 5000000) _ (.two (7141 / 1000000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv₂ := by norm_num
  P3 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₃ := by norm_num
  h1 := by norm_num
  Ob := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (4277 / 10000000) _ (.two (871 / 125000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  h2 := by norm_num
  hv₄ := by norm_num
  ht₄ := by norm_num
  he₄ := by norm_num
  Oc := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (1853 / 1000000) _ (.two (1447 / 500000) _ (.two (571 / 25000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv' := by norm_num
  hu' := by norm_num
  hd' := by norm_num
  hv₅ := by norm_num
  ht₅ := by norm_num
  he₅ := by norm_num
  Od := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (1991 / 1000000) _ (.two (139 / 40000) _ (.two (2719 / 100000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  g0 := by norm_num
  hg := by norm_num
  g1 := by norm_num
  hδ := by norm_num
  hγ := by norm_num
  δ0 := by norm_num
  hc := by norm_num

noncomputable def b2 : Row (42699 / 500000000) (88469 / 1000000000) (5571 / 5000000) (22293 / 5000000) (13637 / 1000000000) (17127 / 2500000000) (69 / 10000000) (227 / 2000000) (45401 / 100000000) (7757 / 50000000000) (252743 / 50000) (1 / 2) where
  G := 13017 / 5000000; Sq := 999809 / 500000; s := 26171 / 10000000; σ := 199961 / 100000; A := 24994471 / 25000000
  B := 159961 / 160000; C := 24987813 / 25000000; x := 9999931001 / 10000000000; u₂ := 13087 / 5000000; d₂ := 69 / 20000000
  G₂ := 14213 / 1000000; Sq₂ := 999979 / 500000; s₂ := 14629 / 1000000; t := 5001 / 10000; ea := 11391 / 100000000
  Ra := 2107 / 100000000; ρa := 88791 / 100000000000000; v₂ := 17759 / 10000000000000; G₃ := 7093 / 500000; Sq₃ := 999993 / 500000
  s₃ := 14601 / 1000000; Rb := 1051 / 50000000; ρb := 8837 / 10000000000000; v₄ := 38997 / 100000000; t₄ := 25009 / 50000
  e₄ := 13823 / 1000000000; Rc := 1969 / 10000000; ρc := 7757 / 100000000000; v₅ := 38997 / 100000000; t₅ := 25009 / 50000
  e₅ := 301 / 2500000; R := 1051 / 5000000; ρ := 88403 / 1000000000000; g := 10981 / 1000000; δ := 11103 / 1000000
  P1 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hσ := by norm_num
  O := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  P2 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₂ := by norm_num
  ht := by norm_num
  ha := by norm_num
  Oa := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (217 / 10000000) _ (.two (1393 / 2500000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv₂ := by norm_num
  P3 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₃ := by norm_num
  h1 := by norm_num
  Ob := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (433 / 20000000) _ (.two (1111 / 2000000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  h2 := by norm_num
  hv₄ := by norm_num
  ht₄ := by norm_num
  he₄ := by norm_num
  Oc := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (2083 / 10000000) _ (.two (1201 / 500000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv' := by norm_num
  hu' := by norm_num
  hd' := by norm_num
  hv₅ := by norm_num
  ht₅ := by norm_num
  he₅ := by norm_num
  Od := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (283 / 1250000) _ (.two (2847 / 1000000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  g0 := by norm_num
  hg := by norm_num
  g1 := by norm_num
  hδ := by norm_num
  hγ := by norm_num
  δ0 := by norm_num
  hc := by norm_num

end TwoLevel
