/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.NoChord
import KagomeFront.Away
import KagomeFront.DeadLow

/-! # The field `other` on the right side of a common node

**`Bk.NewPath.other_right`**: an edge on the right side (of the NEW path) of a common node `p m`, `m ≤ y`, whose other end is not right of the new path, is not touched by the lost window.  Every `m ≥ a`, every start, every step `i < 6`.
No table of dead nodes is used.  Left open in `other`: the edges on the left side and the first edges at the start. -/

namespace KagomeFront

open Win Finset

theorem Bk.NewPath.other_right {B t : Board} {i σ y : ℕ} {Dead : ℤ × ℤ → Prop} (h : Bk.NewPath B t (B.o + i / 3) σ Dead y) (i6 : i < 6) (F : B.Fine) (Ft : t.Fine) (low : B.Low) (o2 : B.o + 2 < B.n)
    (aw : advance B.g (B.Γ.p B.a) + 8 ≤ advance B.g (B.Γ.p B.o)) {m : ℕ} {e : ℤ} (am : t.a ≤ m) (my : m ≤ y) (e1 : t.Γ.D (m - 1) - 3 < e) (e2 : e < t.Γ.D m) (no : ¬ t.Right (t.Γ.p m + u e))
    {X : ℤ × ℤ} {d : ℕ} (d6 : d < 6) (hX : X = t.Γ.p m ∧ X + U d = t.Γ.p m + u e ∨ X = t.Γ.p m + u e ∧ X + U d = t.Γ.p m) {j : ℕ} (j3 : j < 3) :
    (B.bare i).Apart (B.stepAt i) (own X d j) (Win.org X d j, d) := by
  obtain ⟨l, ly, hl⟩ := h.right_edge Ft low am my e1 e2 no
  have R := h.renew
  have yo : y ≤ B.o + i / 3 := h.full.y_le
  have yt : y < t.n := lt_of_le_of_lt R.o_ge t.o_lt
  have ap := B.a_pos
  have ta := R.a
  have tu := t.Γ.turn (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at tu
  rw [← hl] at hX
  have near : ∀ k k', k ≤ B.a → k ≤ y → k' ≤ y → B.Γ.p k' = B.Γ.p k + u (if k = m then e else e + 3) → (X = B.Γ.p k ∧ X + U d = B.Γ.p k' ∨ X = B.Γ.p k' ∧ X + U d = B.Γ.p k) →
      (B.bare i).Apart (B.stepAt i) (own X d j) (Win.org X d j, d) := fun k k' ka _ _ q hx => by
    have s := B.slit k ka
    have n := (Board.adv_nb B.g (B.Γ.p k) (if k = m then e else e + 3)).2
    rw [← q] at n
    rcases hx with ⟨x1, x2⟩ | ⟨x1, x2⟩
    · exact Board.base_apart aw d6 (by rw [x1]; omega) (by rw [x2]; omega) j3
    · exact Board.base_apart aw d6 (by rw [x1]; omega) (by rw [x2]; omega) j3
  have pm := R.p m my
  have pl := R.p l ly
  have back : t.Γ.p m = t.Γ.p l + u (e + 3) := by rw [hl, (u_base e).2.2.1]; abel
  rcases lt_trichotomy m l with c | c | c
  · have Dm := R.D m (by omega)
    have Dm' := R.D (m - 1) (by omega)
    have ml : m + 1 < l := by
      by_contra z
      obtain rfl : l = m + 1 := by omega
      have s := t.Γ.step m (by omega)
      rw [hl] at s
      exact u_ne (by omega) (add_left_cancel s)
    rw [pm, pl] at hX hl
    rw [Dm'] at e1
    rw [Dm] at e2
    rcases (show B.a ≤ m by omega).lt_or_eq with a | a
    · have lo : l ≤ B.o := by
        by_contra z
        have := (Board.strand F low a.le ml (by omega) (by omega) hl e1 e2).1
        omega
      exact Board.no_chord F low o2 aw ⟨a, ml, lo, hl, e1, e2⟩ d6 hX j3
    · exact near m l a.ge my ly (by rw [if_pos rfl]; exact hl) hX
  · subst c
    exact (u_zero (left_eq_add.1 hl)).elim
  · have lm : l + 1 < m := by
      by_contra z
      obtain rfl : m = l + 1 := by omega
      have s := t.Γ.step l (by omega)
      rw [back] at s
      rw [Nat.add_sub_cancel] at e1 tu
      exact u_ne (by omega) (add_left_cancel s)
    have back' := back
    rw [pm, pl] at hX back'
    rcases Nat.lt_or_ge B.a l with a | a
    · obtain ⟨f, f1, f2, f3, f4, f5, f6, f7, f8⟩ := Board.pair (B := t) (by omega) lm (by omega) back
      have lt : f < t.Γ.D l := by
        rcases lt_or_gt_of_ne f2 with z | z
        · exact z
        · have := f6 z; omega
      rw [R.D l (by omega)] at lt
      rw [R.D (l - 1) (by omega)] at f3 f4
      rw [← u_congr f1] at back'
      have mo : m ≤ B.o := by
        by_contra z
        have := (Board.strand F low a.le lm (by omega) (by omega) back' (by omega) lt).1
        omega
      exact Board.no_chord F low o2 aw ⟨a, lm, mo, back', by omega, lt⟩ d6 hX.symm j3
    · exact near l m a ly my (by rw [if_neg (by omega)]; exact back') hX.symm

end KagomeFront
#print axioms KagomeFront.Bk.NewPath.other_right
