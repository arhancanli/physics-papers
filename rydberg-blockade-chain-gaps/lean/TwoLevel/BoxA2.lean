import TwoLevel.Row
import Mathlib.Tactic.NormNum

/-! Lemma 6, rows of the box 21 / 5000: exact numbers, written by programs/gen.py. -/

namespace TwoLevel

noncomputable def a3 : Row (28319 / 100000000) (14223 / 50000000) (67707 / 10000000) (3387 / 125000) (27579 / 5000000000) (22919 / 100000000) (22973 / 100000000) (27853 / 5000000) (22291 / 1000000) (2293 / 1000000000) (122461 / 100000) (1) where
  G := 459 / 31250; Sq := 1998851 / 1000000; s := 15133 / 1000000; σ := 99931 / 50000; A := 999289 / 1000000
  B := 99913757 / 100000000; C := 311961 / 312500; x := 24994257 / 25000000; u₂ := 15139 / 1000000; d₂ := 11487 / 100000000
  G₂ := 85641 / 1000000; Sq₂ := 1999529 / 1000000; s₂ := 2067 / 20000; t := 10007 / 20000; ea := 55717 / 10000000
  Ra := 3511 / 5000000; ρa := 49309 / 50000000000; v₂ := 4931 / 2500000000; G₃ := 42817 / 500000; Sq₃ := 124971 / 62500
  s₃ := 5167 / 50000; Rb := 7021 / 10000000; ρb := 9859 / 10000000000; v₄ := 3449 / 2500000; t₄ := 50057 / 100000
  e₄ := 51661 / 100000000; Rc := 3783 / 5000000; ρc := 2293 / 2000000000; v₅ := 13797 / 10000000; t₅ := 50063 / 100000
  e₅ := 1813 / 312500; R := 89 / 62500; ρ := 10153 / 2500000000; g := 38111 / 500000; δ := 5157 / 62500
  P1 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hσ := by norm_num
  O := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  P2 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₂ := by norm_num
  ht := by norm_num
  ha := by norm_num
  Oa := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (887 / 1250000) _ (.two (23 / 12500) _ (.two (2337 / 100000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv₂ := by norm_num
  P3 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₃ := by norm_num
  h1 := by norm_num
  Ob := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (1419 / 2000000) _ (.two (1839 / 1000000) _ (.two (73 / 3125) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  h2 := by norm_num
  hv₄ := by norm_num
  ht₄ := by norm_num
  he₄ := by norm_num
  Oc := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (9777 / 10000000) _ (.two (21 / 2000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv' := by norm_num
  hu' := by norm_num
  hd' := by norm_num
  hv₅ := by norm_num
  ht₅ := by norm_num
  he₅ := by norm_num
  Od := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (1449 / 1000000) _ (.two (1823 / 500000) _ (.two (409 / 12500) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  g0 := by norm_num
  hg := by norm_num
  g1 := by norm_num
  hδ := by norm_num
  hγ := by norm_num
  δ0 := by norm_num
  hc := by norm_num

noncomputable def a4 : Row (22919 / 100000000) (22973 / 100000000) (27853 / 5000000) (22291 / 1000000) (2293 / 1000000000) (3059 / 20000000) (15329 / 100000000) (34771 / 10000000) (1739 / 125000) (13573 / 10000000000) (149967 / 100000) (2) where
  G := 377 / 31250; Sq := 499769 / 250000; s := 12363 / 1000000; σ := 49973 / 25000; A := 99942577 / 100000000
  B := 12491563 / 12500000; C := 9986501 / 10000000; x := 3124521 / 3125000; u₂ := 12367 / 1000000; d₂ := 76643 / 1000000000
  G₂ := 70099 / 1000000; Sq₂ := 249961 / 125000; s₂ := 8153 / 100000; t := 50027 / 100000; ea := 17387 / 5000000
  Ra := 2193 / 5000000; ρa := 1539 / 4000000000; v₂ := 1539 / 2000000000; G₃ := 4381 / 62500; Sq₃ := 1999691 / 1000000
  s₃ := 40763 / 500000; Rb := 2193 / 5000000; ρb := 1539 / 4000000000; v₄ := 5399 / 5000000; t₄ := 25023 / 50000
  e₄ := 32871 / 100000000; Rc := 2911 / 5000000; ρc := 13573 / 20000000000; v₅ := 5399 / 5000000; t₅ := 1001 / 2000
  e₅ := 36309 / 10000000; R := 9977 / 10000000; ρ := 1993 / 1000000000; g := 60291 / 1000000; δ := 401 / 6250
  P1 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hσ := by norm_num
  O := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  P2 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₂ := by norm_num
  ht := by norm_num
  ha := by norm_num
  Oa := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (1753 / 2000000) _ (.two (91 / 6250) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv₂ := by norm_num
  P3 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₃ := by norm_num
  h1 := by norm_num
  Ob := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (1753 / 2000000) _ (.two (91 / 6250) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  h2 := by norm_num
  hv₄ := by norm_num
  ht₄ := by norm_num
  he₄ := by norm_num
  Oc := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (7067 / 10000000) _ (.two (493 / 62500) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv' := by norm_num
  hu' := by norm_num
  hd' := by norm_num
  hv₅ := by norm_num
  ht₅ := by norm_num
  he₅ := by norm_num
  Od := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (201 / 200000) _ (.two (1973 / 1000000) _ (.two (87 / 4000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  g0 := by norm_num
  hg := by norm_num
  g1 := by norm_num
  hδ := by norm_num
  hγ := by norm_num
  δ0 := by norm_num
  hc := by norm_num

noncomputable def a5 : Row (3059 / 20000000) (15329 / 100000000) (34771 / 10000000) (1739 / 125000) (13573 / 10000000000) (14773 / 250000000) (14811 / 250000000) (2389 / 2000000) (5973 / 1250000) (12647 / 25000000000) (112451 / 50000) (4) where
  G := 75693 / 10000000; Sq := 249923 / 125000; s := 76857 / 10000000; σ := 49983 / 25000; A := 99961681 / 100000000
  B := 99957501 / 100000000; C := 99915007 / 100000000; x := 999940757 / 1000000000; u₂ := 76871 / 10000000; d₂ := 14811 / 500000000
  G₂ := 43503 / 1000000; Sq₂ := 999939 / 500000; s₂ := 47649 / 1000000; t := 50017 / 100000; ea := 5973 / 5000000
  Ra := 1503 / 10000000; ρa := 45181 / 1000000000000; v₂ := 45181 / 500000000000; G₃ := 43501 / 1000000; Sq₃ := 1999881 / 1000000
  s₃ := 47647 / 1000000; Rb := 1503 / 10000000; ρb := 45181 / 1000000000000; v₄ := 67989 / 100000000; t₄ := 50031 / 100000
  e₄ := 3027 / 25000000; Rc := 711 / 2000000; ρc := 12647 / 50000000000; v₅ := 67991 / 100000000; t₅ := 50033 / 100000
  e₅ := 6269 / 5000000; R := 4981 / 10000000; ρ := 9931 / 20000000000; g := 1107 / 31250; δ := 1469 / 40000
  P1 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hσ := by norm_num
  O := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  P2 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₂ := by norm_num
  ht := by norm_num
  ha := by norm_num
  Oa := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (1009 / 5000000) _ (.two (2499 / 500000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv₂ := by norm_num
  P3 := ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  hs₃ := by norm_num
  h1 := by norm_num
  Ob := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (2017 / 10000000) _ (.two (2499 / 500000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  h2 := by norm_num
  hv₄ := by norm_num
  ht₄ := by norm_num
  he₄ := by norm_num
  Oc := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (3977 / 10000000) _ (.two (4599 / 1000000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  hv' := by norm_num
  hu' := by norm_num
  hd' := by norm_num
  hv₅ := by norm_num
  ht₅ := by norm_num
  he₅ := by norm_num
  Od := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (.two (6753 / 10000000) _ (.two (4671 / 500000) _ (.one (2 / 5) _ .start (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)), by norm_num, by norm_num⟩
  g0 := by norm_num
  hg := by norm_num
  g1 := by norm_num
  hδ := by norm_num
  hγ := by norm_num
  δ0 := by norm_num
  hc := by norm_num

end TwoLevel
