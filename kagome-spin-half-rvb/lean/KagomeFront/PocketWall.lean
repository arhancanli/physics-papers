/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.OtherEnd

/-! # The lost window does not enter a left pocket

`Board.pocket_all : B.Pocket i Dead`.  The loop `p m ... p l p m` has winding number 0 around every triangle of the lost window: the window starts outside, the edges of the chain are cut, and the chord can only be crossed from a triangle whose
third corner is not reached.  The triangles at `p l` inside the pocket have winding number 1 or -1. -/

namespace KagomeFront

open Win Finset

namespace Board

variable {B : Board}

theorem pocket_all {i : ℕ} {Dead : ℤ × ℤ → Prop} (F : B.Fine) (i6 : i < 6) (o2 : B.o + 2 < B.n) (N : B.NearD i Dead) : B.Pocket i Dead := by
  intro T' hT' m l f g am ml lo he f1 f2 un g1 g2 gT
  have on := B.o_lt
  have tm := B.Γ.turn (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at tm
  have ln : l < B.n := by omega
  obtain ⟨f', p1, p2, p3, p4, p5, p6, p7, p8⟩ := pairW B.base B.target' (by omega) ml ln he
  obtain rfl : f' = f := by omega
  have p6 := p6 f1
  have st := ring_st (P := B.Γ) (by omega : m < l) (by omega) he
  have cl := ring_cl (P := B.Γ) (by omega : m < l)
  have hm : B.Γ.p m = B.Γ.p l + u (f' + 3) := by rw [he]; exact (u_opp (by omega)).symm
  have bk := back_step B.Γ (i := l - 1) (by omega)
  rw [show l - 1 + 1 = l by omega] at bk
  have idx : ∀ {a b : ℕ}, a ≤ B.n → b ≤ B.n → (B.Γ.p a = B.Γ.p b ∨ B.Γ.p b = B.Γ.p a) → a = b := fun ha hb q => by
    rcases q with q | q
    · exact B.Γ.index_eq ha hb q
    · exact (B.Γ.index_eq hb ha q).symm
  have free0 : ∀ h : ℤ, (h - (B.Γ.D (l - 1) + 3)) % 6 ≠ 0 → ∀ j, j < l - m → ¬ Uses (Win.stp (B.Γ.p l) (dir6 h)) (ringP B.Γ m l j) (ringP B.Γ m l (j + 1)) := by
    intro h h1 j hj hu
    rw [ringP_in (by omega), ringP_in (by omega), w_uses_stp (dir6_lt _), ← u_dir6] at hu
    rcases hu with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · have : m + j = l := idx (by omega) (by omega) (by first | exact .inl q1 | exact .inr q1)
      omega
    · have e : m + (j + 1) = l := idx (by omega) (by omega) (by first | exact .inl q1 | exact .inr q1)
      have q3 : B.Γ.p (m + j) = B.Γ.p l + u h := by first | exact q2 | exact q2.symm
      rw [show m + j = l - 1 by omega, ← bk] at q3
      have := same_dir q3; omega
  have free : ∀ h : ℤ, (h - (B.Γ.D (l - 1) + 3)) % 6 ≠ 0 → (h - (f' + 3)) % 6 ≠ 0 → ∀ j, j < l - m + 1 → ¬ Uses (Win.stp (B.Γ.p l) (dir6 h)) (ringP B.Γ m l j) (ringP B.Γ m l (j + 1)) := by
    intro h h1 h2 j hj hu
    rcases Nat.lt_or_ge j (l - m) with c | c
    · exact free0 h h1 j c hu
    obtain rfl : j = l - m := by omega
    rw [ringP_in (by omega), ringP_end (by omega), show m + (l - m) = l by omega, w_uses_stp (dir6_lt _), ← u_dir6] at hu
    rcases hu with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · have q3 : B.Γ.p m = B.Γ.p l + u h := by first | exact q2 | exact q2.symm
      rw [hm] at q3
      have := same_dir q3; omega
    · have : m = l := idx (by omega) (by omega) (by first | exact .inl q1 | exact .inr q1)
      omega
  have step : ∀ h : ℤ, (h - (B.Γ.D (l - 1) + 3)) % 6 ≠ 0 → (h - (f' + 3)) % 6 ≠ 0 →
      windT (tri (B.Γ.p l) (dir6 (h - 1))) (ringP B.Γ m l) (l - m + 1) = windT (tri (B.Γ.p l) (dir6 h)) (ringP B.Γ m l) (l - m + 1) := fun h h1 h2 =>
    windT_cross st cl (by have := tri_b (B.Γ.p l) (dir6_lt (h - 1)); rwa [← dir6_succ, sub_add_cancel] at this) (tri_a _ (dir6_lt _)) (free h h1 h2)
  have base0 : windT (tri (B.Γ.p l) (dir6 (B.Γ.D l))) (ringP B.Γ m l) (l - m + 1) = 0 := by
    have c : B.Γ.p (l + 1) ∈ corners (tri (B.Γ.p l) (dir6 (B.Γ.D l))) := by rw [B.Γ.step l ln, u_dir6]; exact tri_corner _ (dir6_lt _)
    exact (windT_corner st cl c (fun j _ => ring_ne (by omega) (by omega) (by omega) (.inr (by omega)) j)).trans (wind_later (by omega) (by omega) he B.target (by omega) (by omega))
  have up : ∀ c : ℕ, B.Γ.D l + c ≤ f' + 2 → windT (tri (B.Γ.p l) (dir6 (B.Γ.D l + c))) (ringP B.Γ m l) (l - m + 1) = 0 := by
    intro c
    induction c with
    | zero => intro _; rw [Nat.cast_zero, add_zero]; exact base0
    | succ c ih =>
      intro hc
      push_cast at hc ⊢
      have tl := B.Γ.turn (l - 1) (by omega)
      rw [show l - 1 + 1 = l by omega] at tl
      rw [← step _ (by omega) (by omega), show B.Γ.D l + (c + 1) - 1 = B.Γ.D l + (c : ℤ) by ring]
      exact ih (by omega)
  have tl := B.Γ.turn (l - 1) (by omega)
  rw [show l - 1 + 1 = l by omega] at tl
  have down : ∀ c : ℕ, B.Γ.D (l - 1) - 3 ≤ B.Γ.D l - c → windT (tri (B.Γ.p l) (dir6 (B.Γ.D l - c))) (ringP B.Γ m l) (l - m + 1) = 0 := by
    intro c
    induction c with
    | zero => intro _; rw [Nat.cast_zero, sub_zero]; exact base0
    | succ c ih =>
      intro hc
      push_cast at hc ⊢
      rw [show B.Γ.D l - ((c : ℤ) + 1) = B.Γ.D l - (c : ℤ) - 1 by ring, step _ (by omega) (by omega)]
      exact ih (by omega)
  have zero : ∀ h : ℤ, B.Γ.D (l - 1) - 3 ≤ h → h ≤ f' + 2 → windT (tri (B.Γ.p l) (dir6 h)) (ringP B.Γ m l) (l - m + 1) = 0 := fun h h1 h2 => by
    rcases le_total (B.Γ.D l) h with c | c
    · have := up (h - B.Γ.D l).toNat (by omega)
      rwa [show B.Γ.D l + ((h - B.Γ.D l).toNat : ℤ) = h by omega] at this
    · have := down (B.Γ.D l - h).toNat (by omega)
      rwa [show B.Γ.D l - ((B.Γ.D l - h).toNat : ℤ) = h by omega] at this
  have jump : windT (tri (B.Γ.p l) (dir6 (f' + 3))) (ringP B.Γ m l) (l - m + 1) ≠ 0 := by
    have j := windT_jump (q := ringP B.Γ m l) (M := l - m) st cl (T := tri (B.Γ.p l) (dir6 (f' + 3))) (T' := tri (B.Γ.p l) (dir6 (f' + 3 - 1))) (s := Win.stp (B.Γ.p l) (dir6 (f' + 3))) (tri_a _ (dir6_lt _))
      (by have := tri_b (B.Γ.p l) (dir6_lt (f' + 3 - 1)); rwa [← dir6_succ, sub_add_cancel] at this) (by have := tri_ne (B.Γ.p l) (dir6_lt (f' + 3 - 1)); rwa [← dir6_succ, sub_add_cancel] at this)
      (free0 (f' + 3) (by omega))
      (by rw [ringP_in (by omega), ringP_end (by omega), show m + (l - m) = l by omega, w_uses_stp (dir6_lt _), ← u_dir6]; exact .inl ⟨rfl, hm⟩)
      (by rw [ringP_in (by omega), ringP_end (by omega), show m + (l - m) = l by omega]; exact fun q => B.Γ.simple m l (by omega) (by omega) q.symm)
    rw [zero (f' + 3 - 1) (by omega) (by omega)] at j
    omega
  have inside : ∀ c : ℕ, f' + 3 + c ≤ B.Γ.D (l - 1) + 2 → windT (tri (B.Γ.p l) (dir6 (f' + 3 + c))) (ringP B.Γ m l) (l - m + 1) ≠ 0 := by
    intro c
    induction c with
    | zero => intro _; rw [Nat.cast_zero, add_zero]; exact jump
    | succ c ih =>
      intro hc
      push_cast at hc ⊢
      rw [← step _ (by omega) (by omega), show f' + 3 + ((c : ℤ) + 1) - 1 = f' + 3 + (c : ℤ) by ring]
      exact ih (by omega)
  have key : ∀ T, InWin (B.bare i).M (B.stepAt i).1 (B.stepAt i).2 T → windT (co T) (ringP B.Γ m l) (l - m + 1) = 0 := by
    intro T h
    induction h with
    | seed T nr sd =>
      rcases Nat.lt_or_ge B.o l with c | c
      · -- the chord ends at the front of the second edge
        have i3 : i / 3 = 1 := by omega
        obtain rfl : l = B.o + 1 := by omega
        have e1 : B.Γ.p B.o + (if i / 3 = 0 then 0 else u (B.Γ.D B.o)) = B.Γ.p (B.o + 1) := by rw [if_neg (by omega), B.Γ.step B.o on]
        obtain ⟨c1, c2⟩ := at_fine (dir6_lt (B.Γ.D B.o)) (mem_fine (X := B.Γ.p B.o + if i / 3 = 0 then 0 else u (B.Γ.D B.o)) (d := dir6 (B.Γ.D B.o)) (Nat.mod_lt i (by norm_num : 0 < 3))) sd
        rw [← u_dir6, e1] at c2
        rw [e1] at c1
        rw [Nat.add_sub_cancel] at zero tl p6
        have rt := B.right B.o le_rfl (by omega)
        have ne : B.Γ.D B.o ≠ f' + 3 := fun z => one_off F i6 (by omega) m (by omega) (by rw [i3, z]; exact hm)
        rcases tri_of' (at_co c1) (at_co c2) with q | q <;> rw [q]
        · exact zero _ (by omega) (by omega)
        · exact zero _ (by omega) (by omega)
      · exact (windT_corner st cl (front_corner sd) (fun j _ => ring_ne (by omega) (by omega) (by omega) (.inr (by omega)) j)).trans (wind_later (by omega) (by omega) he B.target (by omega) (by omega))
    | pass T T' s w h1 h2 h3 nr ih =>
      rcases co_pass h1 h3 with q | ⟨X, d, d3, fs, a1, a2⟩
      · rw [← q]; exact ih
      rw [← windT_cross st cl a1 a2 (fun j hj hu => ?_)]
      · exact ih
      rcases Nat.lt_or_ge (m + j) l with c | c
      · rw [ringP_in (by omega), ringP_in (by omega)] at hu
        have hu' : Uses (X, d) (B.Γ.p (m + j)) (B.Γ.p (m + j + 1)) := hu
        rw [B.Γ.step (m + j) (by omega)] at hu'
        exact h2 (cut_old (by omega) (by omega) i6 (fine_use d3 hu' fs))
      · obtain rfl : j = l - m := by omega
        rw [ringP_in (by omega), ringP_end (by omega), show m + (l - m) = l by omega, he] at hu
        have hs : s ∈ fine (B.Γ.p m) (dir6 f') := fine_use d3 (Or.symm hu) fs
        obtain ⟨c1, c2⟩ := at_fine (dir6_lt _) hs h1
        rw [← u_dir6] at c2
        rcases tri_of' (at_co c1) (at_co c2) with q | q
        · exact un (win_reach' F i6 (by omega) N w (co_at (by rw [q]; exact tri_far _ _))).2
        · have r := tri_turn2 (B.Γ.p m) (f' - 1)
          rw [sub_add_cancel, ← he, show f' - 1 + 4 = f' + 3 by ring] at r
          rw [q, ← r] at ih
          exact jump ih
  have a := key T' hT'
  rw [gT] at a
  have b := inside (g - (f' + 3)).toNat (by omega)
  rw [show f' + 3 + ((g - (f' + 3)).toNat : ℤ) = g by omega] at b
  exact b a

end Board

end KagomeFront
#print axioms KagomeFront.Board.pocket_all
