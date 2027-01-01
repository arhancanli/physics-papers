/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.EarsD01
import KagomeFront.EarsD02
import KagomeFront.EarsD03
import KagomeFront.EarsD04
import KagomeFront.EarsD05
import KagomeFront.EarsD06
import KagomeFront.EarsD07
import KagomeFront.EarsD08
import KagomeFront.EarsD09
import KagomeFront.EarsD10
import KagomeFront.EarsD11
import KagomeFront.EarsD12
import KagomeFront.EarsD13
import KagomeFront.EarsD14
import KagomeFront.EarsD15
import KagomeFront.EarsD16
import KagomeFront.EarsD17
import KagomeFront.EarsD18
import KagomeFront.EarsD19
import KagomeFront.EarsD20
import KagomeFront.EarsD21
import KagomeFront.EarsD22
import KagomeFront.EarsD23
import KagomeFront.EarsD24
import KagomeFront.EarsD25
import KagomeFront.EarsD26
import KagomeFront.EarsD27
import KagomeFront.EarsD28
import KagomeFront.EarsD29
import KagomeFront.EarsD30
import KagomeFront.EarsD31
/-! # Lemma 9.2: the premise `Ears` is a theorem
All 2976 windows with something cut at `O`: some `f < 1`.  Linear algebra in EarCore and EarForm, finite check by the kernel in EarsD01 to EarsD31. -/
namespace KagomeFront.Ear
def AL : List (List ℕ) := [[1], [2], [3], [4], [5], [1, 2], [1, 3], [1, 4], [1, 5], [2, 3], [2, 4], [2, 5], [3, 4], [3, 5], [4, 5], [1, 2, 3], [1, 2, 4], [1, 2, 5], [1, 3, 4], [1, 3, 5], [1, 4, 5], [2, 3, 4], [2, 3, 5], [2, 4, 5], [3, 4, 5], [1, 2, 3, 4], [1, 2, 3, 5], [1, 2, 4, 5], [1, 3, 4, 5], [2, 3, 4, 5], [1, 2, 3, 4, 5]]
theorem ears : Ears := fun A B j ok X hX => by
  have hA : A ∈ AL := (by decide +kernel : ∀ A ∈ [1, 2, 3, 4, 5].sublists, A ≠ [] → A ∈ AL) A ok.1 ok.2.1
  simp only [AL, List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [of_runs ok01 ok.2.2.1 ok.2.2.2 hX, of_runs ok02 ok.2.2.1 ok.2.2.2 hX, of_runs ok03 ok.2.2.1 ok.2.2.2 hX, of_runs ok04 ok.2.2.1 ok.2.2.2 hX, of_runs ok05 ok.2.2.1 ok.2.2.2 hX, of_runs ok06 ok.2.2.1 ok.2.2.2 hX, of_runs ok07 ok.2.2.1 ok.2.2.2 hX, of_runs ok08 ok.2.2.1 ok.2.2.2 hX, of_runs ok09 ok.2.2.1 ok.2.2.2 hX, of_runs ok10 ok.2.2.1 ok.2.2.2 hX, of_runs ok11 ok.2.2.1 ok.2.2.2 hX, of_runs ok12 ok.2.2.1 ok.2.2.2 hX, of_runs ok13 ok.2.2.1 ok.2.2.2 hX, of_runs ok14 ok.2.2.1 ok.2.2.2 hX, of_runs ok15 ok.2.2.1 ok.2.2.2 hX, of_runs ok16 ok.2.2.1 ok.2.2.2 hX, of_runs ok17 ok.2.2.1 ok.2.2.2 hX, of_runs ok18 ok.2.2.1 ok.2.2.2 hX, of_runs ok19 ok.2.2.1 ok.2.2.2 hX, of_runs ok20 ok.2.2.1 ok.2.2.2 hX, of_runs ok21 ok.2.2.1 ok.2.2.2 hX, of_runs ok22 ok.2.2.1 ok.2.2.2 hX, of_runs ok23 ok.2.2.1 ok.2.2.2 hX, of_runs ok24 ok.2.2.1 ok.2.2.2 hX, of_runs ok25 ok.2.2.1 ok.2.2.2 hX, of_runs ok26 ok.2.2.1 ok.2.2.2 hX, of_runs ok27 ok.2.2.1 ok.2.2.2 hX, of_runs ok28 ok.2.2.1 ok.2.2.2 hX, of_runs ok29 ok.2.2.1 ok.2.2.2 hX, of_runs ok30 ok.2.2.1 ok.2.2.2 hX, of_runs ok31 ok.2.2.1 ok.2.2.2 hX]
end KagomeFront.Ear
#print axioms KagomeFront.Ear.ears
