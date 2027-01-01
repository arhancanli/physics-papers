/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LineB.Step
import KagomeFront.LineB.Turn
import KagomeFront.LineB.Upper
import KagomeFront.LineB.SameLegal

/-! # Section 9 for the lines B and C

`fareG`: the costs of a line of the paper have the three properties `Fare`; the finite lists below length `8` are decided by the kernel, then the period.  `numB`, `numC`: every unit earns at least `800` thousandths on average, in exact
integers; `num_sharp`: `880` is false for the unit `K_3` of line C.  `unitStateB`, `unitStateC`: the statement about one unit (`UnitF`) from the trees.  `steps_from_three`: what is left of `Steps` for a line: `LastF`, `BeginsF`, `CloseF`. -/

namespace KagomeFront

open Pic Cost

variable {ℓ : Gen.Line}

/-- the finite lists for the upper bound of a ray and of a run at a tip -/
structure Pic.Gen.Line.Above (ℓ : Gen.Line) : Prop where
  r1 : ∀ T < 2, ∀ L < 8, ray ℓ.w T L ≤ ℓ.eta * L + 6 * ℓ.eta
  t1 : ∀ T < 2, ∀ N < 4, 1 ≤ N → ∀ L < 8, tip ℓ.w T N L ≤ ℓ.eta * L + 6 * ℓ.eta

theorem aboveA : Gen.lA.Above := ⟨by decide +kernel, by decide +kernel⟩
theorem aboveB : Gen.lineB.Above := ⟨by decide +kernel, by decide +kernel⟩
theorem aboveC : Gen.lineC.Above := ⟨by decide +kernel, by decide +kernel⟩

theorem ray_leG (F : ℓ.Full) (A : ℓ.Above) {T : ℕ} (hT : T = 0 ∨ T = 1) (L : ℕ) : ray ℓ.w T L ≤ ℓ.eta * L + 6 * ℓ.eta :=
  Gen.per_le F (f := ray ℓ.w T) (fun _ hL => ray_per F.per hT hL) (A.r1 T (by omega)) L

theorem tip_leG (F : ℓ.Full) (A : ℓ.Above) {T N : ℕ} (hT : T = 0 ∨ T = 1) (n1 : 1 ≤ N) (n3 : N ≤ 3) (L : ℕ) : tip ℓ.w T N L ≤ ℓ.eta * L + 6 * ℓ.eta :=
  Gen.per_le F (f := tip ℓ.w T N) (fun _ hL => tip_per F.per hT n1 hL) (A.t1 T (by omega) N (by omega) n1) L

theorem lray_leG (F : ℓ.Full) (U : ℓ.Upper) {T : ℕ} (hT : T = 0 ∨ T = 1) (L : ℕ) : lray ℓ.w T L ≤ ℓ.eta * L + 3 * ℓ.eta :=
  Gen.per_le F (f := lray ℓ.w T) (fun _ hL => Gen.lray_two F.toGood hT hL) (U.lone T (by omega)) L

theorem rest_leG (F : ℓ.Full) (U : ℓ.Upper) (A : ℓ.Above) : ∀ l : List ℕ, Gen.restCost ℓ true 0 l ≤ ℓ.eta * l.sum + 6 * ℓ.eta * l.length
  | [] => by simp [Gen.restCost]
  | [L] => by
    have a := lray_leG F U (T := 1) (Or.inr rfl) L
    change lray ℓ.w 1 L ≤ _
    rw [List.sum_singleton, List.length_singleton]; omega
  | L :: L' :: R => by
    have a := ray_leG F A (T := 1) (Or.inr rfl) L
    have b := rest_leG F U A (L' :: R)
    change ray ℓ.w 1 L + Gen.restCost ℓ true 0 (L' :: R) ≤ _
    rw [List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_add]; omega

/-- **The costs of a line of the paper have the three properties that Section 9 uses.** -/
theorem fareG (F : ℓ.Full) (U : ℓ.Upper) (A : ℓ.Above) : Fare (costG ℓ) ℓ.eta where
  pos := F.pos
  ge l _ _ h h2 := Gen.old_ge F ⟨true, l, 0⟩ h h2
  le l T N hT hN := by
    rcases l with _ | ⟨L, _ | ⟨L', r⟩⟩
    · simp [Gen.oldCost]
    · have a := Gen.lone_le F U hT hN L
      change Gen.oldCost ℓ ⟨true, [L], 0⟩ T N ≤ _
      rw [List.sum_singleton, List.length_singleton]; omega
    · have b := rest_leG F U A (L' :: r)
      change Gen.oldCost ℓ ⟨true, L :: L' :: r, 0⟩ T N ≤ _
      rw [Board.old_moreG, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_add]
      split_ifs with h
      · have := ray_leG F A hT L; omega
      · have := tip_leG F A hT (by omega) hN L; omega

theorem fareB : Fare (costG Gen.lineB) 152669 := fareG Gen.fullB Gen.upperB aboveB
theorem fareC : Fare (costG Gen.lineC) 118881 := fareG Gen.fullC Gen.upperC aboveC
theorem costG_lA : costG Gen.lA = costA := by funext l T N; exact Gen.oldCost_lA _ _ _

/-! ## The gain of a unit, in exact integers -/

theorem num_of (h : ∀ K < 4, 10000 ^ (Gen.losses ℓ K).length ≤ 10 ^ 24 ∧ 800 * 10000 ^ (Gen.losses ℓ K).length ≤ full (Gen.losses ℓ K) * (1000 * edgesK K) ∧ (probs (Gen.losses ℓ K)).length ≤ 6) : ℓ.Num := fun K => by
  rcases K with _ | _ | _ | K
  · exact h 0 (by omega)
  · exact h 1 (by omega)
  · exact h 2 (by omega)
  · exact h 3 (by omega)

theorem numA : Gen.lA.Num := num_of (by decide +kernel)
theorem numB : Gen.lineB.Num := num_of (by decide +kernel)
theorem numC : Gen.lineC.Num := num_of (by decide +kernel)
/-- the smallest gain of the three lines, `K_3` of line C, lies between `873` and `874` thousandths -/
theorem num_sharp : 873 * 10000 ^ 3 ≤ full (Gen.losses Gen.lineC 3) * (1000 * edgesK 3) ∧ full (Gen.losses Gen.lineC 3) * (1000 * edgesK 3) < 874 * 10000 ^ 3 := by decide +kernel

/-! ## One unit -/

/-- `At.unit` for the line `ℓ` -/
def UnitStateG (ℓ : Gen.Line) : Prop := ∃ J₀ J₁ : ℕ, ∀ (c : Params) (K Kf : ℝ), Room c K Kf → c.η = ℓ.eta → 14 * (ℓ.eta : ℝ) ≤ K → 0 ≤ c.K₂ → (J₀ : ℝ) ≤ c.J + c.K₁ + c.K₃ → (J₁ : ℝ) ≤ c.J → c.p₀ ≤ 1 / 10 ^ 24 → c.q ≤ 800 →
  73 * 1048576 ≤ c.n → UnitF (costG ℓ) c K Kf

/-- from `UnitG`, which knows nothing of the law of the walk: when the law changes no tree has to be computed again -/
theorem unitStateU (F : ℓ.Full) (U : ℓ.Upper) (A : ℓ.Above) (Nu : ℓ.Num) (hu : UnitG ℓ) : UnitStateG ℓ := unit_stateF (fareG F U A) (fallF_G F Nu hu)

theorem unitStateG (F : ℓ.Full) (Mo : Cost.Mono ℓ.w) (U : ℓ.Upper) (A : ℓ.Above) (Nu : ℓ.Num) (hb : Gen.BeginningsK ℓ) : UnitStateG ℓ := unitStateU F U A Nu (unit_wholeG F Mo hb)

theorem unitStateB (hb : Gen.BeginningsK Gen.lineB) : UnitStateG Gen.lineB := unitStateG Gen.fullB Cost.monoB Gen.upperB aboveB numB hb
theorem unitStateC (hb : Gen.BeginningsK Gen.lineC) : UnitStateG Gen.lineC := unitStateG Gen.fullC Cost.monoC Gen.upperC aboveC numC hb
/-- line A once more, from the generic text -/
theorem unitStateA (hb : KagomeFront.BeginningsK) : UnitStateG Gen.lA := unitStateG Gen.fulllA Cost.monoA Gen.upperlA aboveA numA (Gen.beginningsK_lA.2 hb)

/-- **What is left of `Steps` for a line**: the three statements `LastF`, `BeginsF`, `CloseF` -/
theorem steps_from_three {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} (P : Fare f η) {c : Params} {K Kf : ℝ} (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (K3 : 0 ≤ c.K₃) (hf : K ≤ c.η * Kf) (h2 : 8 + K ≤ c.K₂)
    (C₀ : Coins (State c K Kf (lawF f c.n)) (Fin 7)) (h1 : UnitF f c K Kf) (h3 : LastF f c K Kf (Fin 7)) (h4 : BeginsF f c K Kf (Fin 7)) (h6 : CloseF f c K Kf (Fin 7)) : ∀ s : State c K Kf (lawF f c.n), (s.start → s.ph = 0) → ∃ D : Coins (State c K Kf (lawF f c.n)) (Fin 7), At D s :=
  steps_of_leftF C₀ h1 (turned_f P Rm hη hK K3 hf h2 (Fin 7)) h3 h4 fails_f h6

end KagomeFront

#print axioms KagomeFront.unitStateB
#print axioms KagomeFront.unitStateC
#print axioms KagomeFront.unitStateA
#print axioms KagomeFront.steps_from_three
#print axioms KagomeFront.fareB
#print axioms KagomeFront.fareC
#print axioms KagomeFront.numC
#print axioms KagomeFront.num_sharp
#print axioms KagomeFront.turnedF_A
