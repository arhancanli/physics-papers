/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.StrandUse
import KagomeFront.DeadStart
import KagomeFront.Splice

/-! # The premise `Board.Low` in `LegalisesG`

`GeoDead.other`, and with it `GeoDead`, is false for some boards that satisfy `Fine` and the picture conditions near the front but not `Board.Low`.  So the addition is `QLow`: under `B.Low` the geometry `Geo`, and the new board is `Low` again.
**`legalisesG_low`**: `LegalisesG ℓ QLow` from the one field `other`, which may now use `B.Low` and `t.Low`.
`Board.Turn.low`: a raise gives a board with `Low` if the first direction that is kept is at most `g + 3`: `a' = a` and `Low` (raises 0 to 3, 4 to 6), or `2 ≤ D a' ≤ 6`, `g = 3` (raise 3 to 4, hypothesis `dir` of `turn_h`).  `ex_low`: an example. -/

namespace KagomeFront

open Win

def QLow (B : Board) (_ : List ℕ) (_ i : ℕ) (t : Board) (_ : List ℕ) : Prop := B.Low → Geo B t i ∧ t.Low

theorem legalisesG_low {ℓ : Pic.Gen.Line} (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) (other : ∃ J : ℕ, ∀ (B : Board) (l : List ℕ) (r T N i x : ℕ), B.Fine → 9 ≤ B.rr → B.GoodL ℓ l r T N J → i < 6 →
    ((x + J : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) → ∀ (t : Board) (l' : List ℕ), t.Fine → B.Low → t.Low → Bk.QNew B l N i t l' →
    ∀ X d, d < 6 → ¬ t.Right X → ¬ t.Right (X + Win.U d) → ¬ t.ChainEdge X d → B.dead T N i X ∨ B.dead T N i (X + Win.U d) → ∀ j, j < 3 → (B.bare i).Apart (B.stepAt i) (own X d j) (Win.org X d j, d)) : LegalisesG ℓ QLow := by
  obtain ⟨J₁, H⟩ := Bk.legalisesG_new (ℓ := ℓ) Fl Mo
  obtain ⟨J₂, L⟩ := other
  refine ⟨J₁ + J₂ + 26 * ℓ.eta, fun B l r T N i x F room h i6 ch p => ?_⟩
  have c1 : ((x + J₁ : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) := le_trans (by push_cast; omega) ch
  have c2 : ((x + J₂ : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) := le_trans (by push_cast; omega) ch
  obtain ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, q⟩ := H B l r T N i x F room (h.mono (by omega)) i6 c1 p
  refine ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, fun low => ?_⟩
  have q' := q
  obtain ⟨r', T', σ, y, C, Dead, hD, n⟩ := q
  have tl := n.low low
  have O := L B l r T N i x F room (h.mono (by omega)) i6 c2 t l₁ Ft low tl q'
  have n' := n.old.old
  have fr := n'.front F i6 C hD (n.back F i6 C hD)
  have on : B.o + 1 < B.n := by
    obtain ⟨q1, q2, -, -⟩ := B.plan_num
    omega
  have N₂ : B.NearD i Dead := by
    rcases hD with rfl | rfl
    · exact Board.nearD_dead F i6 C
    · exact Board.nearD_deadB F i6 C
  have W := n.whole F i6 on N₂ (fun i3 e => by
    rcases hD with rfl | rfl
    · exact Board.far_dead i6 i3 C e
    · exact Board.far_deadB i6 i3 e) (by have := fr y n'.renew; omega)
  have G₀ : GeoDead B t i T N := ⟨n.kept F i6 on N₂ (fr y n'.renew), W, fun X d p dd => by
    obtain ⟨d6, p1, p2, p3⟩ := Board.plan_free Ft p
    exact O X d d6 p1 p2 p3 dd, O⟩
  have G₁ := G₀.four (h.room Fl (by omega)) i6 n.old.left n.old.tips
  exact ⟨n'.geo i6 (n'.core ⟨fr, G₁.kept, n'.ends F, G₁.whole, n.old.left, G₁.new, G₁.other⟩), tl⟩

/-- a success: the front goes on along the same path -/
theorem Ahead.low {s t : Board} (h : Ahead s t) (g : t.g = s.g) (low : s.Low) : t.Low := by
  have a := s.a_le
  have o := s.o_lt
  unfold Board.Low at low ⊢
  rw [h.a, h.D s.a (by omega), g]
  exact low

/-- a raise -/
theorem Board.Turn.low {B : Board} {A a' m M : ℕ} {b : Walk A} (T : B.Turn b a' m M) (h : B.Γ.D a' ≤ B.g + 3) : (Board.Turn.board T).Low := by
  have k := spD_mid B.Γ b a' m (B.g + 1) (j := 0) T.sp.m1
  rw [Nat.add_zero, Nat.add_zero] at k
  show spD B.Γ b a' m (B.g + 1) A ≤ B.g + 1 + 2
  omega

/-- an example: the board of the test files -/
theorem ex_low : exOld.Low := by
  unfold Board.Low
  decide

end KagomeFront
#print axioms KagomeFront.legalisesG_low
#print axioms KagomeFront.Ahead.low
#print axioms KagomeFront.Board.Turn.low
#print axioms KagomeFront.ex_low
