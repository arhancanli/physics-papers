/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Invariant

/-! # `InvE`: the invariant `InvW` and two more clauses

`endsL`: in the phases 5 and 6 the nodes of the chain behind `p a` and the ends of the older lines (`Board.Ends`) lie strictly on the left of `K'`.  The law says it for the chain only.  Without it the field `sees` is false as worded (PAPER):
`K'` through (0,1), (0,0), (1,-1), chain (-2,0), (-1,0), right corner, (0,-1); the end of the older line is (0,0), on `K'`; a new plan that starts there by 120 degrees has the step (0,0) to (0,1) of `K'` between its two lines (`Board.Off` fails).
Supply: phase 5 from `FrontF.num` (the front before a unit is not late, so all nodes within 3 steps are left of `K'`), also in the unit that makes the raise to 6 due; raise 4 to 5: `ends_left_raise_five` (every end is one step from a chain node, and `Round` puts these at `x ≤ -30` or `y ≥ 30`), also when the overshoot belongs to the unit before the raise,
because in phase 4 the front itself has `x ≤ -30`; phase 6: `go_ends` and `ends_geo` (SeesInv.lean).
`memS`: the memory is a simple path.  Use: with the repaired clause `lostL` the memory may cross the half-row on the left of a recorded point, so it needs a function of the points of its own (`mem_fun`, HangPot.lean).  Supply: raise 3 to 4 (the memory is a piece of a simple path); later it does not change. -/

namespace KagomeFront

open Win

structure InvE (x : ℕ → ℤ) (n : ℝ) (ph : ℕ) (A : Past) (B : Board) (L : Set (ℤ × ℤ)) : Prop extends InvW x n ph A B L where
  endsL : 5 ≤ ph → ∀ v, B.Ends v → LeftK x v
  memS : 4 ≤ ph → ∀ i j, i < j → j ≤ A.e → A.p i ≠ A.p j

/-- up to phase 3 nothing is added -/
theorem InvW.toE {x : ℕ → ℤ} {n : ℝ} {ph : ℕ} {A : Past} {B : Board} {L : Set (ℤ × ℤ)} (h : InvW x n ph A B L) (p : ph ≤ 3) : InvE x n ph A B L := ⟨h, fun q => absurd q (by omega), fun q => absurd q (by omega)⟩

theorem invE_ex4 : InvE x4 100 4 mem4 ex4 {((-14 : ℤ), (6 : ℤ))} := ⟨inv_ex4, fun q => absurd q (by norm_num), fun _ i j ij hj => by
  have hj : j ≤ 2 := hj
  interval_cases j <;> interval_cases i <;> decide⟩

/-- step (f) keeps it: same chain -/
theorem cut_E {x : ℕ → ℤ} {n : ℝ} (A : Past) (B t : Board) (L : Set (ℤ × ℤ)) (h : InvE x n 5 A B L) (c : CutOff B t) : InvE x n 6 A t L :=
  ⟨cut_I A B t L h.toInvW c, fun _ v hv => h.endsL le_rfl v (by unfold Board.Ends Walk.fin at hv ⊢; simp only [c.a, c.o, c.p, c.D] at hv; exact hv), fun _ => h.memS (by norm_num)⟩

end KagomeFront

#print axioms KagomeFront.invE_ex4
#print axioms KagomeFront.cut_E
