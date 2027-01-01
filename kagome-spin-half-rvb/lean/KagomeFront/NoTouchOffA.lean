/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WallDoor

/-! # The third corner beside a right chord is off the path

The window stands at an outer edge of the right chord `p l = p m + u e`.  If no chord with a longer pocket is touched, then `w = p m + u (e - 1)` is not a node of the path (`offA`; at the edge A only if `D (m-1) ≠ e + 2`; `offB`).
Premise `aw`: the front is at least 8 further ahead than `p a`; so no node of the base path is near the window (`late`). -/

namespace KagomeFront

open Win Finset

theorem tri_turn2 (X : ℤ × ℤ) (f : ℤ) : tri (X + u (f + 1)) (dir6 (f + 4)) = tri X (dir6 f) := by
  have h1 := tri_turn X f
  have h2 := tri_turn (X + u f) (f + 2)
  rw [show X + u f + u (f + 2) = X + u (f + 1) by rw [(u_base f).1, (u_base f).2.1]; abel, show f + 2 + 2 = f + 4 by ring] at h2
  rw [h2, h1]

namespace Board

/-- the window touches the chord: it has the triangle in the pocket at the chord, or one beside it -/
def Touch (B : Board) (i m l : ℕ) (e : ℤ) : Prop := ∃ T ∈ (B.bare i).win (B.stepAt i), co T = tri (B.Γ.p m) (dir6 e) ∨ B.Beside m l e (co T)

variable {B : Board} {m l i : ℕ} {e : ℤ}

theorem late (aw : advance B.g (B.Γ.p B.a) + 8 ≤ advance B.g (B.Γ.p B.o)) {T : Tri} (h : T ∈ (B.bare i).win (B.stepAt i)) {v : ℤ × ℤ} (hv : v ∈ corners (co T)) {j : ℕ}
    (d : advance B.g v - 3 ≤ advance B.g (B.Γ.p j)) : B.a < j := by
  by_contra n
  have := B.slit j (by omega)
  have := (front_near B.g h hv).1
  omega

theorem early (F : B.Fine) {T : Tri} (h : T ∈ (B.bare i).win (B.stepAt i)) {v : ℤ × ℤ} (hv : v ∈ corners (co T)) {j : ℕ} (jn : j ≤ B.n)
    (d : advance B.g (B.Γ.p j) ≤ advance B.g v + 3) : j < B.n := by
  rcases jn.lt_or_eq with c | c
  · exact c
  · have := (front_near B.g h hv).2
    have := far7 F (le_refl B.o)
    rw [show B.Γ.p j = B.Γ.p B.n from congrArg B.Γ.p c] at d
    omega

/-- an edge with a step that is not cut is no edge of the chain -/
theorem uncut_edge {v : ℤ × ℤ} {f : ℤ} {s : Win.Step} (hs : s ∈ fine v (dir6 f)) (cut : s ∉ (B.bare i).M) {k : ℕ} (ak : B.a ≤ k) (ko : k < B.o) : ¬ Uses (Win.stp v (dir6 f)) (B.Γ.p k) (B.Γ.p (k + 1)) := by
  intro hu
  have on := B.o_lt
  have st := B.Γ.step k (by omega)
  rw [w_uses_stp (dir6_lt _), ← u_dir6] at hu
  rcases hu with ⟨q1, q2⟩ | ⟨q1, q2⟩
  · rw [q2, ← q1] at st
    have : (f - B.Γ.D k) % 6 = 0 := by
      by_contra z
      exact u_ne z (add_left_cancel st)
    exact cut (cut_edge ak ko (by rw [q1, show dir6 (B.Γ.D k) = dir6 f by unfold dir6; omega]; exact hs))
  · rw [q1, q2, add_assoc] at st
    have z0 : u f + u (B.Γ.D k) = 0 := (left_eq_add.1 st)
    have : (f - (B.Γ.D k - 3)) % 6 = 0 := by
      by_contra z
      refine u_ne z ?_
      rw [(u_base (B.Γ.D k)).2.2.2.2.1]
      exact eq_neg_of_add_eq_zero_left z0
    exact cut (cut_back ak ko (by rw [q1, show dir6 (B.Γ.D k - 3) = dir6 f by unfold dir6; omega]; exact hs))

theorem offA (F : B.Fine) (low : B.Low) (aw : advance B.g (B.Γ.p B.a) + 8 ≤ advance B.g (B.Γ.p B.o)) (C : B.RC m l e) (a3 : B.Γ.D (l - 1) = e - 1) (a4 : B.Γ.D l ≠ e - 2) {T : Tri}
    (h : T ∈ (B.bare i).win (B.stepAt i)) {s : Win.Step} (cut : s ∉ (B.bare i).M) (fs : s ∈ fine (B.Γ.p m + u (e - 1)) (dir6 e)) (cT : co T = tri (B.Γ.p m + u (e - 1)) (dir6 (e - 1)))
    (IH : ∀ m' l' e', B.RC m' l' e' → l - m < l' - m' → ¬ B.Touch i m' l' e') (ne : B.Γ.D (m - 1) ≠ e + 2) : ∀ j, j ≤ B.n → B.Γ.p j ≠ B.Γ.p m + u (e - 1) := by
  intro j hj q
  have hw : B.Γ.p m + u (e - 1) ∈ corners (co T) := by rw [cT]; exact tri_self _ (dir6_lt _)
  have aj := late aw h hw (j := j) (by rw [q]; omega)
  have jn := early F h hw hj (by rw [q]; omega)
  have on := B.o_lt
  obtain ⟨am, ml, lo, he, e1, e2⟩ := C
  obtain ⟨cm, -⟩ := chord_ends F am.le ml (by omega) he e1 e2
  have cm := cm am
  have nl := chord_numbers am.le ml (by omega) he e1 e2
  have tm := B.Γ.turn (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at tm
  have lw : B.Γ.p l = B.Γ.p j + u (e + 1) := by rw [q, he, (u_base e).1]; abel
  have w1 := third_node he
  rcases lt_trichotomy j m with c | c | c
  · rcases Nat.lt_or_ge (j + 1) m with c1 | c1
    · obtain ⟨f, f1, f2, f3, f4, f5, f6, f7, f8⟩ := pair aj.le (by omega : j + 1 < l) (by omega) lw
      have f9 : f = e + 1 ∧ f < B.Γ.D j := by
        rcases lt_or_gt_of_ne f2 with z | z
        · have := f5 z; omega
        · have := f6 z; omega
      obtain ⟨rfl, f9⟩ := f9
      have C' : B.RC j l (e + 1) := ⟨aj, by omega, lo, lw, by omega, f9⟩
      obtain ⟨cj, -⟩ := chord_ends F aj.le C'.ml (by omega) lw C'.e1 C'.e2
      have j1 : j - 1 + 1 = j := by omega
      rcases cj aj with z | z | z
      · exact cut (cut_tip (k := j - 1) (by omega) (by omega) (by rw [j1]; omega) (by rw [j1, z, q, add_sub_cancel_right]; exact fs))
      · exact IH j l (e + 1) C' (by omega) ⟨T, h, .inr (.inr (.inr ⟨z, by rw [cT, q, show e + 1 - 2 = e - 1 by ring]⟩))⟩
      · exact cut (cut_back (k := j - 1) (by omega) (by omega) (by rw [j1, z, q, show e + 1 + 2 - 3 = e by ring]; exact fs))
    · obtain rfl : j = m - 1 := by omega
      have st := B.Γ.step (m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega, q, add_assoc] at st
      have z0 : u (e - 1) + u (B.Γ.D (m - 1)) = 0 := left_eq_add.1 st
      refine u_ne (a := B.Γ.D (m - 1)) (b := e + 2) (by omega) ?_
      rw [(u_base e).2.1]
      exact eq_neg_of_add_eq_zero_right z0
  · subst c
    exact u_zero (left_eq_add.1 q)
  rcases lt_trichotomy j l with c' | c' | c'
  · have m2 : m + 1 < j := by
      by_contra z
      obtain rfl : j = m + 1 := by omega
      rw [B.Γ.step m (by omega)] at q
      exact u_ne (by omega) (add_left_cancel q)
    have nj := chord_numbers am.le m2 jn q (by omega) (by omega)
    rcases Nat.lt_or_ge (j + 1) l with c1 | c1
    · obtain ⟨f, f1, f2, f3, f4, f5, f6, f7, f8⟩ := pair aj.le c1 (by omega) lw
      rcases lt_or_gt_of_ne f2 with z | z
      · have := f5 z; omega
      · have := f6 z; omega
    · obtain rfl : l = j + 1 := by omega
      rw [B.Γ.step j (by omega)] at lw
      rw [Nat.add_sub_cancel] at a3
      exact u_ne (by omega) (add_left_cancel lw)
  · subst c'
    rw [he] at q
    exact u_ne (by omega) (add_left_cancel q)
  · have jo : j ≤ B.o := by
      by_contra z
      have := (strand F low am.le (l := j) (by omega) (by omega) jn q (by omega) (by omega)).1
      omega
    have C' : B.RC m j (e - 1) := ⟨am, by omega, jo, q, by omega, by omega⟩
    have n1 : windT (co T) (ringP B.Γ m j) (j - m + 1) = windT (tri (B.Γ.p l) (dir6 (e - 2))) (ringP B.Γ m j) (j - m + 1) := by
      refine num_edge C' (x := Win.stp (B.Γ.p m + u (e - 1)) (dir6 e)) ?_ ?_ (fun k k1 k2 => uncut_edge fs cut (by omega) (by omega)) ?_
      · have := tri_b (B.Γ.p m + u (e - 1)) (dir6_lt (e - 1))
        rwa [← dir6_succ, sub_add_cancel, ← cT] at this
      · have := tri_turn (B.Γ.p l) (e - 2)
        rw [w1, sub_add_cancel] at this
        rw [← this]; exact tri_a _ (dir6_lt _)
      · rw [w_uses_stp (dir6_lt _), ← u_dir6, q]
        rintro (⟨-, z⟩ | ⟨z, -⟩)
        · rw [add_assoc] at z; exact u_two (by rw [add_comm]; exact left_eq_add.1 z)
        · exact u_zero (left_eq_add.1 z)
    have n2 : windT (tri (B.Γ.p l) (dir6 (e - 2))) (ringP B.Γ m j) (j - m + 1) = windT (tri (B.Γ.p m) (dir6 (e - 1))) (ringP B.Γ m j) (j - m + 1) := by
      refine num_edge C' (x := Win.stp (B.Γ.p l) (dir6 (e - 2))) (tri_a _ (dir6_lt _)) ?_ (fun k k1 k2 => ?_) ?_
      · have t := tri_turn2 (B.Γ.p m) (e - 1)
        rw [sub_add_cancel, ← he] at t
        rw [← t]
        have := tri_b (B.Γ.p l) (dir6_lt (e - 1 + 4))
        rwa [← dir6_succ, show dir6 (e - 1 + 4 + 1) = dir6 (e - 2) by unfold dir6; omega] at this
      · rw [w_uses_stp (dir6_lt _), ← u_dir6, w1, ← q]
        have inj : ∀ x y, x ≤ B.n → y ≤ B.n → B.Γ.p x = B.Γ.p y → x = y := fun x y hx hy z => by
          rcases lt_trichotomy x y with w | w | w
          · exact absurd z (B.Γ.simple x y w hy)
          · exact w
          · exact absurd z.symm (B.Γ.simple y x w hx)
        rintro (⟨z1, z2⟩ | ⟨z1, z2⟩)
        · have := inj _ _ (by omega) (by omega) z1
          subst this
          have st := B.Γ.step k (by omega)
          rw [z2, q, ← w1] at st
          have : ¬ (e - 2 - B.Γ.D k) % 6 ≠ 0 := fun z => u_ne z (add_left_cancel st)
          omega
        · have := inj _ _ (by omega) (by omega) z1
          have := inj _ _ (by omega) (by omega) z2
          omega
      · rw [w_uses_stp (dir6_lt _), ← u_dir6]
        rintro (⟨z, -⟩ | ⟨z, -⟩)
        · exact B.Γ.simple l j c' (by omega) z.symm
        · exact B.Γ.simple m l (by omega) (by omega) z
    obtain ⟨T₁, g1, g2⟩ := crossed F C' h (by rw [n1, n2]; exact up_ne F C')
    exact IH m j (e - 1) C' (by omega) ⟨T₁, walled_le g1, .inr (.inl g2)⟩

end Board

end KagomeFront
#print axioms KagomeFront.Board.offA
