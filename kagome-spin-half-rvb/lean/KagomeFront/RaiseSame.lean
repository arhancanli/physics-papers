/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RaiseSeen

/-! # The straight board and the old one (split off from RaiseMake.lean because of the memory) -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

theorem pre_of {c : Params} {K Kf : ℝ} {Λ : Law} {s : State c K Kf Λ} (F : s.B.Fine) {B₁ : Board} {z A M : ℕ} {b : Walk A} (Q : RaiseCorner s B₁ z) (T : B₁.Turn b s.B.a (z - s.B.a) M) (M2 : 2 ≤ M) : Pre s.B T.board B₁.o z (A + (z - s.B.a)) := by
  have a2 := Q.a2
  have o1 := Q.o1
  have o2 := Q.o2
  have z1 := Q.z1
  have a6 : s.B.a < B₁.o := by clear * - a2 o2; omega
  have at' : s.B.o = z → s.B.Γ.D (z - 1) = s.B.g + 1 := fun e => by
    rcases Nat.lt_or_ge B₁.o z with q | q
    · exact Q.z4 q
    · exact Q.zf (by clear * - e q o1 z1; omega)
  exact Pre.of_turn T Q.hp Q.hD Q.hg F a6 o1 o2 z1 Q.zn (fun e => (Q.zo e).symm) Q.z3 Q.b1 Q.b2 Q.z4 at' M2 Q.ray

/-- the far end of the straight plan -/
theorem end_of {c : Params} {K Kf : ℝ} {Λ : Law} {s : State c K Kf Λ} {B₁ : Board} {z A M : ℕ} {b : Walk A} (Q : RaiseCorner s B₁ z) (T : B₁.Turn b s.B.a (z - s.B.a) M) (a : s.B.a ≤ z) :
    advance (s.B.g + 1) (T.board.Γ.p T.board.n) = advance (s.B.g + 1) (s.B.Γ.p z) + M := by
  change advance (s.B.g + 1) ((T.sp.walk M).p (A + (z - s.B.a) + M)) = _
  rw [T.ray M, show s.B.a + (z - s.B.a) = z by omega, Q.hp, Q.hg, (adv_ku_self (s.B.g + 1) (s.B.Γ.p z) M).1]

end KagomeFront

#print axioms KagomeFront.pre_of
#print axioms KagomeFront.end_of
