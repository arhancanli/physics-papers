/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.NoTouchOffB

/-! # The window does not stand at the outer edge A of a right chord: `Board.stepA` -/

namespace KagomeFront

open Win Finset

namespace Board

variable {B : Board} {m l i : ℕ} {e : ℤ}

theorem inj_p {x y : ℕ} (hx : x ≤ B.n) (hy : y ≤ B.n) (z : B.Γ.p x = B.Γ.p y) : x = y := by
  rcases lt_trichotomy x y with w | w | w
  · exact absurd z (B.Γ.simple x y w hy)
  · exact w
  · exact absurd z.symm (B.Γ.simple y x w hx)

theorem stepA (F : B.Fine) (low : B.Low) (o2 : B.o + 2 < B.n) (aw : advance B.g (B.Γ.p B.a) + 8 ≤ advance B.g (B.Γ.p B.o)) (C : B.RC m l e) {T : Tri} (h : T ∈ (B.bare i).win (B.stepAt i)) {s : Win.Step} (cut : s ∉ (B.bare i).M) (dr : B.DoorA m l e s (co T))
    (IH : ∀ m' l' e', B.RC m' l' e' → l - m < l' - m' → ¬ B.Touch i m' l' e') : False := by
  have C₀ := C
  obtain ⟨a3, a4, fs, cT⟩ := dr
  obtain ⟨am, ml, lo, he, e1, e2⟩ := C
  have on := B.o_lt
  have ap := B.a_pos
  have m1 : m - 1 + 1 = m := by omega
  have l1 : l - 1 + 1 = l := by omega
  obtain ⟨cm', -⟩ := chord_ends F am.le ml (by omega) he e1 e2
  have cm := cm' am
  have nl := chord_numbers am.le ml (by omega) he e1 e2
  have sl : B.o = l → B.Γ.D (l - 1) < B.Γ.D l := fun q => by
    have := (strand F low am.le ml q.le (by omega) he e1 e2).2
    rwa [q] at this
  have bk := back_p B.Γ (k := m - 1) (by omega)
  rw [m1] at bk
  have tm := B.Γ.turn (m - 1) (by omega)
  rw [m1] at tm
  have tl := turn4 F (k := l - 1) (by omega) (by omega)
  rw [l1] at tl
  have hw : B.Γ.p m + u (e - 1) ∈ corners (co T) := by rw [cT]; exact tri_self _ (dir6_lt _)
  have hz : B.Γ.p m + u (e - 1) + u e ∈ corners (co T) := by
    have t := tri_corner' (B.Γ.p m + u (e - 1)) (dir6_lt (e - 1))
    rw [← dir6_succ, sub_add_cancel, ← u_dir6, ← cT] at t
    exact t
  have lz : B.Γ.p l + u (e - 1) = B.Γ.p m + u (e - 1) + u e := by rw [he]; abel
  have sl0 := B.slit 0 (by omega)
  have fo := far7 F (le_refl B.o)
  have pn := B.plan_num.1
  have nw := front_near B.g h hw
  obtain ⟨v, hv, fv⟩ := front_node o2 h
  have nv := front_near B.g h hv
  have hv' := hv
  rw [cT] at hv'
  have tv := tri_mem (dir6_lt _) hv'
  rw [← u_dir6, ← dir6_succ, sub_add_cancel, ← u_dir6] at tv
  rcases cm with z | z | z
  · have dm : B.Γ.D m = e + 1 := by omega
    have st := B.Γ.step m (by omega)
    rw [dm] at st
    have bl := back_p B.Γ (k := l - 1) (by omega)
    rw [l1, a3, show e - 1 - 3 = e - 4 by ring, he] at bl
    have q := inj_p (by omega) (by omega) (show B.Γ.p (m + 1) = B.Γ.p (l - 1) by rw [st, ← bl, (u_base e).1, (u_base e).2.2.2.2.2.1]; abel)
    have t := turn4 F (k := m) am.le (by omega)
    rw [q, a3, dm] at t
    omega
  · have off := offA F low aw C₀ a3 a4 h cut fs cT IH (by omega)
    have zl : B.Γ.D l = e - 1 → B.Γ.p (l + 1) = B.Γ.p m + u (e - 1) + u e := fun z1 => by rw [B.Γ.step l (by omega), z1]; exact lz
    have zn : B.Γ.D l ≠ e - 1 → ∀ j, j ≤ B.n → B.Γ.p j ≠ B.Γ.p m + u (e - 1) + u e := fun z1 j hj q =>
      F.ends_ (l - 1) (by omega) (by omega) (by rw [l1]; omega) j hj (by unfold Walk.fin; rw [l1, a3, lz]; exact q)
    rw [z, show e + 1 - 3 = e - 2 by ring] at bk
    have yw : B.Γ.p (m - 1) + u e = B.Γ.p m + u (e - 1) := by rw [← bk, (u_base e).2.2.2.1]; abel
    rcases fv with ⟨k, k1, k2, rfl, k4⟩ | ⟨c, rfl⟩
    · have ok1 : B.o - 1 + 1 = B.o := by omega
      have tfr := B.Γ.turn (B.o - 1) (by omega)
      rw [ok1] at tfr
      rcases tv with q | q | q
      · exact off k (by omega) q
      · obtain ⟨W, H, hW⟩ := leg am.le (by omega) (ε := e - 1) (by omega) (by omega) off (by omega) (by omega)
        have hh := H.hit (by omega) (f := e - 1) hW (by omega) (by omega) (k := k) (by omega) (by omega) q
        have am1 : B.a < m - 1 := late aw h hw (by have := adv_nb B.g (B.Γ.p (m - 1)) e; rw [yw] at this; omega)
        have m2 : m - 1 - 1 + 1 = m - 1 := by omega
        have t2 := turn4 F (k := m - 1 - 1) (by omega) (by omega)
        rw [m2] at t2
        have kk : k - 1 + 1 = k := by omega
        have nx : B.Γ.D k ≠ e - 3 := by
          intro z3
          have st := B.Γ.step k (by omega)
          rw [z3, q] at st
          have st' : B.Γ.p (k + 1) = B.Γ.p (m - 1) + u (e - 1) := by rw [st, ← yw, (u_base e).2.2.2.2.1]; abel
          by_cases z4 : B.Γ.D (m - 1 - 1) = e + 2
          · have b2 := back_p B.Γ (k := m - 1 - 1) (by omega)
            rw [m2, z4, show e + 2 - 3 = e - 1 by ring] at b2
            exact B.Γ.simple (m - 1 - 1) (k + 1) (by omega) (by omega) (b2.symm.trans st'.symm)
          · have := (strand F low am1.le (l := k + 1) (by omega) (by omega) (by omega) st' (by omega) (by omega)).1
            omega
        by_cases y1 : B.Γ.D (k - 1) = e - 2
        · have b3 := back_p B.Γ (k := k - 1) (by omega)
          rw [kk, y1, q, show e - 2 - 3 = e - 5 by ring] at b3
          have b4 : B.Γ.p (k - 1) = B.Γ.p m + u (e - 1) + u e := by rw [← b3, (u_base e).2.2.2.2.2.2]; abel
          by_cases z1 : B.Γ.D l = e - 1
          · have kl := inj_p (by omega) (by omega) (b4.trans (zl z1).symm)
            by_cases big : e - 2 < B.Γ.D k
            · have ko : k = B.o := by
                by_contra n
                have := B.right (k - 1) (by omega) (by omega)
                rw [kk] at this
                omega
              subst ko
              have lh := left_half F.a_lt (k4 rfl) (by omega) (by omega) h _ hw
              rw [y1, show e - 2 + 2 = e by ring, q, adv_step, adv_dir, if_pos (by omega)] at lh
              omega
            · have d1 : B.Γ.D (l + 1) = e - 2 := by rw [← kl]; exact y1
              have d2 : B.Γ.D (l + 1 + 1) = B.Γ.D k := by rw [← kl, kk]
              have := back_strand F low am.le ml lo (fun j j1 j2 => by
                rcases Nat.lt_or_ge j k with c | c
                · rcases (show j = l ∨ j = l + 1 by omega) with rfl | rfl <;> omega
                · exact B.right j (by omega) j2) he e1 e2
              omega
          · exact zn z1 (k - 1) (by omega) b4
        · have ko : k = B.o := by
            by_contra n
            have := B.right (k - 1) (by omega) (by omega)
            rw [kk] at this
            omega
          subst ko
          have lh := left_half F.a_lt (k4 rfl) (by omega) (by omega) h _ hz
          rw [q, adv_step _ (B.Γ.p m + u (e - 1)) (e - 1), adv_step _ (B.Γ.p m + u (e - 1)) e, adv_dir, adv_dir] at lh
          split_ifs at lh <;> omega
      · by_cases z1 : B.Γ.D l = e - 1
        · have kl := inj_p (by omega) (by omega) (q.trans (zl z1).symm)
          have ol : B.o = l + 1 := by
            by_contra n
            have := sl (by omega)
            omega
          have d0 : B.Γ.D (B.o - 1) = e - 1 := by rw [ol, Nat.add_sub_cancel]; exact z1
          have d1 : B.Γ.D (l + 1) = B.Γ.D B.o := by rw [ol]
          by_cases big : e - 1 < B.Γ.D B.o
          · have lh := left_half F.a_lt (k4 (by omega)) (by omega) (by omega) h _ hw
            have po : B.Γ.p B.o = B.Γ.p m + u (e - 1) + u e := by rw [ol]; exact zl z1
            rw [d0, show e - 1 + 2 = e + 1 by ring, po, adv_step, adv_dir, if_pos (by omega)] at lh
            omega
          · have t3 := turn4 F (k := l) (by omega) (by omega)
            have := back_strand F low am.le ml lo (fun j j1 j2 => by
              rcases Nat.lt_or_ge j B.o with c | c
              · obtain rfl : j = l := by omega
                omega
              · exact B.right j c j2) he e1 e2
            omega
        · exact zn z1 k (by omega) q
    · rcases tv with q | q | q
      · exact beta F low o2 am.le (by omega) (by omega) (by omega) c q
      · exact beta2 F o2 am.le (by omega) (by omega) (by omega) c off q (by omega) (by omega)
      · by_cases z1 : B.Γ.D l = e - 1
        · exact F.ends_ B.o B.a_le (by omega) c (l + 1) (by omega) ((zl z1).trans q.symm)
        · exact beta F low o2 (μ := l) (ε := e - 1) (by omega) lo (by omega) (by omega) c (q.trans lz.symm)
  · rw [z, show e + 2 - 3 = e - 1 by ring] at bk
    have am1 : B.a < m - 1 := late aw h hw (by rw [bk]; omega)
    have m2 : m - 1 - 1 + 1 = m - 1 := by omega
    have t2 := turn4 F (k := m - 1 - 1) (by omega) (by omega)
    rw [m2] at t2
    rw [bk] at tv cT fs
    have b2 := back_p B.Γ (k := m - 1 - 1) (by omega)
    rw [m2] at b2
    have z3 : B.Γ.D (m - 1 - 1) ≠ e + 3 := fun y => cut (cut_back (k := m - 1 - 1) (by omega) (by omega) (by rw [m2, y, show e + 3 - 3 = e by ring]; exact fs))
    have z4 : B.Γ.D (m - 1 - 1) ≠ e := fun y => cut (cut_tip (k := m - 1 - 1) (by omega) (by omega) (by rw [m2]; omega) (by rw [m2, y]; exact fs))
    rcases fv with ⟨k, k1, k2, rfl, k4⟩ | ⟨c, rfl⟩ <;> rcases tv with q | q | q
    · have := inj_p (by omega) (by omega) q; omega
    · by_cases y : B.Γ.D (m - 1 - 1) = e + 2
      · rw [y, show e + 2 - 3 = e - 1 by ring] at b2
        have := inj_p (by omega) (by omega) (q.trans b2); omega
      · have ko := (strand F low am1.le (l := k) (by omega) (by omega) (by omega) q (by omega) (by omega)).1
        subst ko
        exact IH (m - 1) B.o (e - 1) ⟨am1, by omega, le_rfl, q, by omega, by omega⟩ (by omega) ⟨T, h, .inl cT⟩
    · have ko := (strand F low am1.le (l := k) (by omega) (by omega) (by omega) q (by omega) (by omega)).1
      subst ko
      exact IH (m - 1) B.o e ⟨am1, by omega, le_rfl, q, by omega, by omega⟩ (by omega) ⟨T, h, .inr (.inl cT)⟩
    · exact F.ends_ B.o B.a_le (by omega) c (m - 1) (by omega) q.symm
    · by_cases y : B.Γ.D (m - 1 - 1) = e + 2
      · rw [y, show e + 2 - 3 = e - 1 by ring] at b2
        exact F.ends_ B.o B.a_le (by omega) c (m - 1 - 1) (by omega) (b2.symm.trans q.symm)
      · exact beta F low o2 (μ := m - 1) (ε := e - 1) am1.le (by omega) (by omega) (by omega) c q
    · exact beta F low o2 (μ := m - 1) (ε := e) am1.le (by omega) (by omega) (by omega) c q

end Board

end KagomeFront
#print axioms KagomeFront.Board.stepA
