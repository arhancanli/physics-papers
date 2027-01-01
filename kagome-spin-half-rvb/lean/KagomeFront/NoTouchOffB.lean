/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.NoTouchOffA

/-! # The third corner is off the path: the edge B: see NoTouchOffA.lean -/

namespace KagomeFront

open Win Finset

namespace Board

variable {B : Board} {m l i : ℕ} {e : ℤ}

theorem offB (F : B.Fine) (low : B.Low) (aw : advance B.g (B.Γ.p B.a) + 8 ≤ advance B.g (B.Γ.p B.o)) (C : B.RC m l e) (a3 : B.Γ.D (m - 1) = e + 1) {T : Tri}
    (h : T ∈ (B.bare i).win (B.stepAt i)) {s : Win.Step} (cut : s ∉ (B.bare i).M) (fs : s ∈ fine (B.Γ.p (m - 1)) (dir6 e)) (cT : co T = tri (B.Γ.p (m - 1)) (dir6 (e - 1)))
    (IH : ∀ m' l' e', B.RC m' l' e' → l - m < l' - m' → ¬ B.Touch i m' l' e') : ∀ j, j ≤ B.n → B.Γ.p j ≠ B.Γ.p m + u (e - 1) := by
  intro j hj q
  have on := B.o_lt
  obtain ⟨am, ml, lo, he, e1, e2⟩ := C
  have m1 : m - 1 + 1 = m := by omega
  have bk := back_p B.Γ (k := m - 1) (by omega)
  rw [m1, a3, show e + 1 - 3 = e - 2 by ring] at bk
  have yw : B.Γ.p (m - 1) + u e = B.Γ.p m + u (e - 1) := by rw [← bk, (u_base e).2.2.2.1]; abel
  have hw : B.Γ.p m + u (e - 1) ∈ corners (co T) := by
    have t := tri_corner' (B.Γ.p (m - 1)) (dir6_lt (e - 1))
    rw [← dir6_succ, sub_add_cancel, ← u_dir6, yw, ← cT] at t
    exact t
  have aj := late aw h hw (j := j) (by rw [q]; omega)
  have jn := early F h hw hj (by rw [q]; omega)
  obtain ⟨-, cl⟩ := chord_ends F am.le ml (by omega) he e1 e2
  have nl := chord_numbers am.le ml (by omega) he e1 e2
  have tm := B.Γ.turn (m - 1) (by omega)
  rw [m1] at tm
  have lw : B.Γ.p l = B.Γ.p j + u (e + 1) := by rw [q, he, (u_base e).1]; abel
  have inj : ∀ x y, x ≤ B.n → y ≤ B.n → B.Γ.p x = B.Γ.p y → x = y := fun x y hx hy z => by
    rcases lt_trichotomy x y with w | w | w
    · exact absurd z (B.Γ.simple x y w hy)
    · exact w
    · exact absurd z.symm (B.Γ.simple y x w hx)
  rcases lt_trichotomy j m with c | c | c
  · rcases Nat.lt_or_ge (j + 1) m with c1 | c1
    · obtain ⟨f, f1, f2, f3, f4, f5, f6, f7, f8⟩ := pair aj.le (by omega : j + 1 < l) (by omega) lw
      have f9 : f = e + 1 ∧ f < B.Γ.D j := by
        rcases lt_or_gt_of_ne f2 with z | z
        · have := f5 z; omega
        · have := f6 z; omega
      obtain ⟨rfl, f9⟩ := f9
      have C' : B.RC j l (e + 1) := ⟨aj, by omega, lo, lw, by omega, f9⟩
      have n1 : windT (co T) (ringP B.Γ j l) (l - j + 1) = windT (tri (B.Γ.p m) (dir6 (e - 2))) (ringP B.Γ j l) (l - j + 1) := by
        refine num_edge C' (x := Win.stp (B.Γ.p (m - 1)) (dir6 e)) ?_ ?_ (fun k k1 k2 => uncut_edge fs cut (by omega) (by omega)) ?_
        · have := tri_b (B.Γ.p (m - 1)) (dir6_lt (e - 1))
          rwa [← dir6_succ, sub_add_cancel, ← cT] at this
        · have := tri_turn (B.Γ.p m) (e - 2)
          rw [bk, sub_add_cancel] at this
          rw [← this]; exact tri_a _ (dir6_lt _)
        · rw [w_uses_stp (dir6_lt _)]
          rintro (⟨z, -⟩ | ⟨z, -⟩)
          · have := inj _ _ (by omega) (by omega) z; omega
          · have := inj _ _ (by omega) (by omega) z; omega
      have n2 : windT (tri (B.Γ.p m) (dir6 (e - 2))) (ringP B.Γ j l) (l - j + 1) = windT (tri (B.Γ.p j) (dir6 (e + 1))) (ringP B.Γ j l) (l - j + 1) := by
        refine num_edge C' (x := Win.stp (B.Γ.p m) (dir6 (e - 1))) ?_ ?_ (fun k k1 k2 => ?_) ?_
        · have := tri_b (B.Γ.p m) (dir6_lt (e - 2))
          rwa [← dir6_succ, show e - 2 + 1 = e - 1 by ring] at this
        · have := tri_turn (B.Γ.p m) (e - 1)
          rw [← q, show e - 1 + 2 = e + 1 by ring] at this
          rw [this]; exact tri_a _ (dir6_lt _)
        · rw [w_uses_stp (dir6_lt _), ← u_dir6, ← q]
          rintro (⟨z1, z2⟩ | ⟨z1, z2⟩)
          · have := inj _ _ (by omega) (by omega) z1
            have := inj _ _ (by omega) (by omega) z2
            omega
          · have := inj _ _ (by omega) (by omega) z1
            have := inj _ _ (by omega) (by omega) z2
            omega
        · rw [w_uses_stp (dir6_lt _)]
          rintro (⟨z, -⟩ | ⟨z, -⟩)
          · have := inj _ _ (by omega) (by omega) z; omega
          · have := inj _ _ (by omega) (by omega) z; omega
      obtain ⟨T₁, g1, g2⟩ := crossed F C' h (by rw [n1, n2]; exact up_ne F C')
      exact IH j l (e + 1) C' (by omega) ⟨T₁, walled_le g1, .inr (.inl g2)⟩
    · obtain rfl : j = m - 1 := by omega
      rw [← yw] at q
      exact u_zero (left_eq_add.1 q)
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
      rw [Nat.add_sub_cancel] at cl
      exact u_ne (by omega) (add_left_cancel lw)
  · subst c'
    rw [he] at q
    exact u_ne (by omega) (add_left_cancel q)
  · have jo : j ≤ B.o := by
      by_contra z
      have := (strand F low am.le (l := j) (by omega) (by omega) jn q (by omega) (by omega)).1
      omega
    have C' : B.RC m j (e - 1) := ⟨am, by omega, jo, q, by omega, by omega⟩
    have j1 : j - 1 + 1 = j := by omega
    have wy : B.Γ.p j + u (e - 3) = B.Γ.p (m - 1) := by rw [q, ← yw, (u_base e).2.2.2.2.1]; abel
    have fs' : s ∈ fine (B.Γ.p j) (dir6 (e - 3)) := w_fine_back (by rw [wy, show dir6 (e - 3 - 3) = dir6 e by unfold dir6; omega]; exact fs)
    have dj : B.Γ.D j ≠ e - 3 := fun z => by
      have st := B.Γ.step j (by omega)
      rw [z, wy] at st
      exact B.Γ.simple (m - 1) (j + 1) (by omega) (by omega) st.symm
    obtain ⟨-, cj⟩ := chord_ends F am.le C'.ml jn q C'.e1 C'.e2
    rcases cj with z | z | z
    · refine IH m j (e - 1) C' (by omega) ⟨T, h, .inr (.inr (.inl ⟨z, by omega, ?_⟩))⟩
      have t := tri_turn2 (B.Γ.p (m - 1)) (e - 1)
      rw [sub_add_cancel, yw, ← q] at t
      rw [cT, ← t]
      congr 1
      unfold dir6; omega
    · exact cut (cut_tip (k := j - 1) (by omega) (by omega) (by rw [j1]; omega) (by rw [j1, z, show e - 1 - 2 = e - 3 by ring]; exact fs'))
    · omega

end Board

end KagomeFront
#print axioms KagomeFront.Board.offB
