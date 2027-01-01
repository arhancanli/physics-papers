/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LineB.Rest

/-! # Line A is an instance of the statements for every line

`lA`: line A with one allowance for all starts, exactly the numbers in `Pictures`.  Every certificate, `Solved`, `BeginningsK`, `SolvedW` for line A is the statement for `lA`; nothing has to be computed again.
 -/

namespace KagomeFront.Pic.Gen

open Cost

theorem restCost_lA (last : Bool) : ∀ (R : List ℕ) (k : ℕ), restCost lA last k R = Pic.restCost last k R
  | [], _ => rfl
  | [_], _ => rfl
  | L :: L' :: R, k => by
    change Pic.runCost (k == 1) (X wA false 1) L + restCost lA last (k - 1) (L' :: R) = Pic.runCost (k == 1) (X wA false 1) L + Pic.restCost last (k - 1) (L' :: R)
    rw [restCost_lA last (L' :: R)]

theorem oldCost_lA (b : Beg) (T N : ℕ) : oldCost lA b T N = Pic.oldCost b T N := by
  obtain ⟨last, l, lg⟩ := b
  cases l with
  | nil => rfl
  | cons L Ls =>
    change (_ : ℕ) + restCost lA last 0 Ls = _ + Pic.restCost last 0 Ls
    rw [restCost_lA] <;> rfl

theorem plan_lA {b : Beg} {A : ℕ → ℤ} {m T N i c kd : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} : Plan lA b A m T N i c kd P d R ↔ Pic.Plan b A m T N i c kd P d R :=
  ⟨fun p => ⟨p.fits, p.first, p.two, by rw [← newCost_lA]; exact p.cost_eq, p.long, p.start, p.alive⟩, fun p => ⟨p.fits, p.first, p.two, by rw [newCost_lA]; exact p.cost_eq, p.long, p.start, p.alive⟩⟩

theorem solved_lA {b : Beg} {A : ℕ → ℤ} {m T N : ℕ} : Solved lA b A m T N ↔ Pic.Solved b A m T N := by
  unfold Solved Pic.Solved
  simp only [losses_lA, oldCost_lA, plan_lA] <;> exact Iff.rfl

theorem solvedR_lA {C : ℕ} {b : Beg} {A : ℕ → ℤ} {m T N : ℕ} : SolvedR lA C b A m T N ↔ Pic.SolvedR C b A m T N := by
  unfold SolvedR Pic.SolvedR
  simp only [losses_lA, oldCost_lA, plan_lA] <;> exact Iff.rfl

theorem decided_lA {b : Beg} : Decided lA b ↔ Pic.Decided b := by
  unfold Decided Pic.Decided
  simp only [solved_lA]

theorem eta_lA : lA.eta = 616177 := by first | decide | rfl

theorem beginningsK_lA : BeginningsK lA ↔ KagomeFront.BeginningsK := by
  unfold BeginningsK KagomeFront.BeginningsK
  simp only [solvedR_lA, oldCost_lA, eta_lA, Nat.cast_ofNat] <;> exact Iff.rfl

theorem goodL_lA {B : Board} {l : List ℕ} {r T N J₀ : ℕ} : B.GoodL lA l r T N J₀ ↔ B.Good l r T N J₀ :=
  ⟨fun h => ⟨h.rays, h.tips, h.lengths, h.far, h.legal, h.chain, h.cls, by have c := h.cheap; rw [oldCost_lA, eta_lA] at c; exact_mod_cast c⟩,
    fun h => ⟨h.rays, h.tips, h.lengths, h.far, h.legal, h.chain, h.cls, by rw [oldCost_lA, eta_lA]; exact_mod_cast h.cheap⟩⟩

theorem planW_lA {B : Board} {l : List ℕ} {r T N i x : ℕ} : B.PlanWG lA l r T N i x ↔ B.PlanW l r T N i x := by
  unfold Board.PlanWG Board.PlanW
  simp only [plan_lA, restCost_lA]

theorem solvedW_lA {B : Board} {C : ℕ} {l : List ℕ} {r T N : ℕ} : B.SolvedWG lA C l r T N ↔ B.SolvedW C l r T N := by
  unfold Board.SolvedWG Board.SolvedW
  simp only [losses_lA, oldCost_lA, planW_lA] <;> exact Iff.rfl

set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 1000000

theorem goodlA : lA.Good := ⟨by decide +kernel, by decide, by decide +kernel,
  loopP_of (h := lA.h) (T := tA) (U := uA) (by decide +kernel) (price_own _) (fun l x _ hL => price_per (by decide +kernel) l x hL)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

theorem fulllA : lA.Full := { goodlA with pos := by decide, mid := by decide +kernel, a1 := by decide +kernel, a2 := by decide +kernel, b1 := by decide +kernel, b2 := by decide +kernel, unit := by decide +kernel }

/-- (8.1) for whole plans of line A, as an instance -/
theorem whole_w_lA (hb : KagomeFront.BeginningsK) : ∃ J₀ C : ℕ, ∀ (B : Board) (l : List ℕ) (r T N : ℕ), B.Good l r T N J₀ → B.SolvedW C l r T N := by
  obtain ⟨J₀, C, h⟩ := whole_w fulllA (beginningsK_lA.2 hb)
  exact ⟨J₀, C, fun B l r T N g => solvedW_lA.1 (h B l r T N (goodL_lA.2 g))⟩

end KagomeFront.Pic.Gen

#print axioms KagomeFront.Pic.Gen.whole_w
#print axioms KagomeFront.Pic.Gen.beginnings_of
#print axioms KagomeFront.Pic.Gen.whole_w_lA
#print axioms KagomeFront.Pic.Gen.fullA
#print axioms KagomeFront.Pic.Gen.fullB
#print axioms KagomeFront.Pic.Gen.fullC
#print axioms KagomeFront.rest_usable_room
#print axioms KagomeFront.Board.Good.room
