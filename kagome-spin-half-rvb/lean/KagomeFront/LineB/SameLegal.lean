/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LineB.Next
import KagomeFront.LineB.Same

/-! # Section 7 for the three lines; line A is the instance `lA` -/

namespace KagomeFront

open Cost Pic

theorem nextG_lA {B : Board} {v : ℕ} : B.NextG Gen.lA v ↔ B.Next v := by
  unfold Board.NextG Board.Next
  simp only [Gen.oldCost_lA]

theorem lossG_lA {B : Board} {J : ℕ} {l : List ℕ} {T N i x : ℕ} (H : B.Loss J l T N i x) : B.LossG Gen.lA J l T N i x := by
  obtain ⟨m, kd, P, d, R, K, hm, p⟩ := H.picture
  have e : ((Gen.lA.eta : ℕ) : ℤ) = 616177 := by have := Gen.eta_lA; omega
  exact { fine := H.fine, room := H.room, plan := H.plan, pos := H.pos, pos' := H.pos', cheap := by rw [Gen.oldCost_lA, e]; exact H.cheap, cheap' := by rw [e]; exact H.cheap', step := H.step
          picture := ⟨m, kd, P, d, R, K, hm, Gen.plan_lA.2 p⟩ }

/-- `Legalise` of line A from the statement for every line -/
theorem legalise_lA : Legalise := ⟨20 * 616177, fun B l T N i x H => nextG_lA.1 (legaliseG Gen.fulllA monoA B l T N i x (by rw [Gen.eta_lA]; exact lossG_lA H))⟩

/-- `Legalise` with the line as a parameter -/
def LegaliseG (ℓ : Gen.Line) : Prop := ∃ J : ℕ, ∀ (B : Board) (l : List ℕ) (T N i x : ℕ), B.LossG ℓ J l T N i x → B.NextG ℓ (x + ℓ.allow)

/-- the same for whole plans -/
def LegaliseWholeG (ℓ : Gen.Line) : Prop := ∃ J : ℕ, ∀ (B : Board) (l : List ℕ) (r T N i x : ℕ), B.Fine → 9 ≤ B.rr → B.GoodL ℓ l r T N J → i < 6 →
  ((x + J : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) → B.PlanWG ℓ l r T N i x → B.NextG ℓ (x + ℓ.allow)

theorem legalise_B : LegaliseG Gen.lineB := ⟨_, legaliseG Gen.fullB monoB⟩
theorem legalise_C : LegaliseG Gen.lineC := ⟨_, legaliseG Gen.fullC monoC⟩
theorem legalise_whole_B : LegaliseWholeG Gen.lineB := ⟨_, legalise_wholeG Gen.fullB monoB⟩
theorem legalise_whole_C : LegaliseWholeG Gen.lineC := ⟨_, legalise_wholeG Gen.fullC monoC⟩

/-- one unit of line A from `BeginningsK` of line A -/
theorem unitG_lA (hb : KagomeFront.BeginningsK) : UnitG Gen.lA := unit_wholeG Gen.fulllA monoA (Gen.beginningsK_lA.2 hb)

end KagomeFront

#print axioms KagomeFront.legalise_lA
#print axioms KagomeFront.unitG_lA
#print axioms KagomeFront.legalise_whole_B
#print axioms KagomeFront.legalise_whole_C
#print axioms KagomeFront.unit_wholeG
