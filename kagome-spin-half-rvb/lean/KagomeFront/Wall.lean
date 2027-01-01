/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WallRing
import KagomeFront.WallFan

/-! # The winding lemma for a right chord

A right chord of a board: nodes `p m`, `p l = p m + u e` of the chain at distance 1, on the right side of the path.  The loop `p m ... p l p m`.
**`Board.wall`**: a coarse triangle that the lost window reaches without crossing the chord has winding number 0 with respect to the loop.
**`Board.wall_below`**: so if the lost window has a triangle at the chord, it has one at the chord on the side away from the pocket.  Any number of pockets, any front; no list of cases. -/

namespace KagomeFront

open Win Finset

namespace Board

variable {B : Board}

/-- the lost cell with the chord cut too -/
def walled (B : Board) (i m : ℕ) (e : ℤ) : Cell := (B.bare i).add {s | s ∈ fine (B.Γ.p m) (dir6 e)}

theorem walled_le {i m : ℕ} {e : ℤ} {T : Tri} (h : T ∈ (B.walled i m e).win (B.stepAt i)) : T ∈ (B.bare i).win (B.stepAt i) := InWin.mono (fun _ k => Or.inl k) h

/-- the node behind the front is a corner of every coarse triangle at the lost step -/
theorem front_corner {i : ℕ} {T : Tri} (sd : Win.stp (B.stepAt i).1 (B.stepAt i).2 ∈ sides T) : B.Γ.p (B.o + 1) ∈ corners (co T) := by
  have on := B.o_lt
  apply at_co
  have f := mem_fine (X := B.Γ.p B.o + if i / 3 = 0 then 0 else u (B.Γ.D B.o)) (d := dir6 (B.Γ.D B.o)) (Nat.mod_lt i (by omega : 0 < 3))
  obtain ⟨c1, c2⟩ := at_fine (dir6_lt _) f sd
  by_cases i3 : i / 3 = 0
  · rw [if_pos i3, add_zero, ← u_dir6, ← B.Γ.step B.o on] at c2; exact c2
  · rw [if_neg i3, ← B.Γ.step B.o on] at c1; exact c1

/-- **The winding lemma.**  A coarse triangle that the lost window reaches without crossing the chord has winding number 0 with respect to the loop `p m ... p l p m`. -/
theorem wall {m l i : ℕ} {e : ℤ} (am : B.a ≤ m) (ml : m + 1 < l) (lo : l ≤ B.o) (he : B.Γ.p l = B.Γ.p m + u e) {T : Tri} (h : T ∈ (B.walled i m e).win (B.stepAt i)) :
    windT (co T) (ringP B.Γ m l) (l - m + 1) = 0 := by
  have on := B.o_lt
  have st := ring_st (P := B.Γ) (by omega : m < l) (by omega) he
  have cl := ring_cl (P := B.Γ) (by omega : m < l)
  change InWin (B.walled i m e).M (B.stepAt i).1 (B.stepAt i).2 T at h
  induction h with
  | seed T nr sd =>
    exact (windT_corner st cl (front_corner sd) (fun j _ => ring_ne (by omega) (by omega) (by omega) (.inr (by omega)) j)).trans (wind_later (by omega) (by omega) he B.target (by omega) (by omega))
  | pass T T' s w h1 h2 h3 nr ih =>
    rcases co_pass h1 h3 with q | ⟨X, d, d3, fs, a1, a2⟩
    · rw [← q]; exact ih
    rw [← windT_cross st cl a1 a2 (fun j hj hu => ?_)]
    · exact ih
    rcases Nat.lt_or_ge (m + j) l with c | c
    · rw [ringP_in (by omega), ringP_in (by omega)] at hu
      have hu' : Uses (X, d) (B.Γ.p (m + j)) (B.Γ.p (m + j + 1)) := hu
      rw [B.Γ.step (m + j) (by omega)] at hu'
      exact h2 (Or.inl (Or.inl ⟨m + j, by omega, by omega, .inl (fine_use d3 hu' fs)⟩))
    · obtain rfl : j = l - m := by omega
      rw [ringP_in (by omega), ringP_end (by omega), show m + (l - m) = l by omega, he] at hu
      exact h2 (Or.inr (fine_use d3 (uses_swap hu) fs))

theorem wall_or {m i : ℕ} {e : ℤ} {T : Tri} (h : T ∈ (B.bare i).win (B.stepAt i)) :
    T ∈ (B.walled i m e).win (B.stepAt i) ∨ ∃ T₁ ∈ (B.walled i m e).win (B.stepAt i), ∃ s ∈ fine (B.Γ.p m) (dir6 e), s ∈ sides T₁ := by
  change InWin (B.bare i).M (B.stepAt i).1 (B.stepAt i).2 T at h
  induction h with
  | seed T nr sd => exact .inl (InWin.seed T nr sd)
  | pass T T' s w h1 h2 h3 nr ih =>
    rcases ih with ih | ih
    · by_cases k : s ∈ fine (B.Γ.p m) (dir6 e)
      · exact .inr ⟨T, ih, s, k, h1⟩
      · exact .inl (InWin.pass T T' s ih h1 (fun z => z.elim h2 k) h3 nr)
    · exact .inr ih

theorem fan_free {m l : ℕ} {e : ℤ} (am : B.a ≤ m) (ml : m + 1 < l) (ln : l ≤ B.n) (he : B.Γ.p l = B.Γ.p m + u e) (e2 : e < B.Γ.D m) {f : ℤ} (f1 : B.Γ.D (m - 1) - 3 < f) (f2 : f ≤ e) :
    ∀ j, j < l - m + 1 → (f = e → j < l - m) → ¬ Uses (Win.stp (B.Γ.p m) (dir6 f)) (ringP B.Γ m l j) (ringP B.Γ m l (j + 1)) := by
  intro j hj hf hu
  have ap := B.a_pos
  have tu := B.Γ.turn (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at tu
  rw [w_uses_stp (dir6_lt _), ← u_dir6] at hu
  rcases Nat.lt_or_ge (m + j) l with c | c
  · rw [ringP_in (by omega), ringP_in (by omega)] at hu
    rcases hu with ⟨q1, q2⟩ | ⟨q1, -⟩
    · obtain rfl : j = 0 := by
        by_contra j0
        exact B.Γ.simple m (m + j) (by omega) (by omega) q1.symm
      have s := B.Γ.step m (by omega)
      have q3 : B.Γ.p (m + 1) = B.Γ.p m + u f := q2
      rw [s] at q3
      exact u_ne (by omega) (add_left_cancel q3)
    · exact B.Γ.simple m (m + (j + 1)) (by omega) (by omega) q1.symm
  · obtain rfl : j = l - m := by omega
    rw [ringP_in (by omega), ringP_end (by omega), show m + (l - m) = l by omega] at hu
    rcases hu with ⟨q1, -⟩ | ⟨-, q2⟩
    · exact B.Γ.simple m l (by omega) (by omega) q1.symm
    · rw [he] at q2
      have fe : f ≠ e := fun z => by have := hf z; omega
      exact u_ne (by omega) (add_left_cancel q2)

/-- the side of the chord away from the pocket has winding number 0 -/
theorem below_zero (F : B.Fine) {m l : ℕ} {e : ℤ} (am : B.a ≤ m) (ml : m + 1 < l) (ln : l ≤ B.n) (he : B.Γ.p l = B.Γ.p m + u e) (e2 : e < B.Γ.D m) : ∀ j : ℕ, B.Γ.D (m - 1) - 3 + j < e →
    windT (tri (B.Γ.p m) (dir6 (B.Γ.D (m - 1) - 3 + j))) (ringP B.Γ m l) (l - m + 1) = 0 := by
  have ap := B.a_pos
  have st := ring_st (P := B.Γ) (by omega : m < l) ln he
  have cl := ring_cl (P := B.Γ) (by omega : m < l)
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
    have c := tri_corner (B.Γ.p (M + 1)) (dir6_lt (B.Γ.D M - 3))
    rw [← u_dir6, show B.Γ.p (M + 1) + u (B.Γ.D M - 3) = B.Γ.p M by
      obtain ⟨a1, a2⟩ := B.Γ.pt (i := M) (by omega)
      have b1 := ux_add_three (B.Γ.D M - 3)
      have b2 := uy_add_three (B.Γ.D M - 3)
      rw [sub_add_cancel] at b1 b2
      refine Prod.ext ?_ ?_
      · change (B.Γ.p (M + 1)).1 + ux (B.Γ.D M - 3) = _; omega
      · change (B.Γ.p (M + 1)).2 + uy (B.Γ.D M - 3) = _; omega] at c
    rw [Nat.add_sub_cancel, Nat.cast_zero, add_zero]
    exact (windT_corner st cl c (fun j _ => ring_ne (by omega) ln (by omega) (.inl (by omega)) j)).trans
      (wind_earlier (g := B.g) (by omega) ln he (fun k k1 k2 => by have := F.deep k (by omega) (by omega); omega) (by omega))
  | succ j ih =>
    intro hj
    push_cast at hj ⊢
    have i0 := ih (by omega)
    have d6 := dir6_lt (B.Γ.D (m - 1) - 3 + j)
    rw [← add_assoc, dir6_succ]
    rw [← windT_cross st cl (tri_b _ d6) (tri_a _ (Nat.mod_lt _ (by omega))) (fun k hk => by
      rw [← dir6_succ]; exact fan_free am ml ln he e2 (by omega) (by omega) k hk (fun z => by omega))]
    exact i0

/-- **The lost window at a right chord**: if it has a triangle at the chord, it has one at the chord on the side away from the pocket -/
theorem wall_below (F : B.Fine) {m l i : ℕ} {e : ℤ} (am : B.a ≤ m) (ml : m + 1 < l) (lo : l ≤ B.o) (he : B.Γ.p l = B.Γ.p m + u e) (e1 : B.Γ.D (m - 1) - 3 < e) (e2 : e < B.Γ.D m) {T : Tri}
    (h : T ∈ (B.bare i).win (B.stepAt i)) {s : Win.Step} (hs : s ∈ fine (B.Γ.p m) (dir6 e)) (hT : s ∈ sides T) :
    ∃ T₁ ∈ (B.walled i m e).win (B.stepAt i), co T₁ = tri (B.Γ.p m) (dir6 (e - 1)) ∧ ∃ s₁ ∈ fine (B.Γ.p m) (dir6 e), s₁ ∈ sides T₁ := by
  have on := B.o_lt
  have st := ring_st (P := B.Γ) (by omega : m < l) (by omega) he
  have cl := ring_cl (P := B.Γ) (by omega : m < l)
  have low := below_zero F am ml (by omega) he e2 (e - 1 - (B.Γ.D (m - 1) - 3)).toNat (by omega)
  rw [show B.Γ.D (m - 1) - 3 + ((e - 1 - (B.Γ.D (m - 1) - 3)).toNat : ℤ) = e - 1 by omega] at low
  have up : windT (tri (B.Γ.p m) (dir6 e)) (ringP B.Γ m l) (l - m + 1) ≠ 0 := by
    have j := windT_jump (q := ringP B.Γ m l) (M := l - m) st cl (T := tri (B.Γ.p m) (dir6 e)) (T' := tri (B.Γ.p m) (dir6 (e - 1))) (s := Win.stp (B.Γ.p m) (dir6 e)) (tri_a _ (dir6_lt _))
      (by have := tri_b (B.Γ.p m) (dir6_lt (e - 1)); rwa [← dir6_succ, sub_add_cancel] at this) (by have := tri_ne (B.Γ.p m) (dir6_lt (e - 1)); rwa [← dir6_succ, sub_add_cancel] at this)
      (fun k hk => fan_free am ml (by omega) he e2 e1 le_rfl k (by omega) (fun _ => hk))
      (by rw [ringP_in (by omega), ringP_end (by omega), show m + (l - m) = l by omega, w_uses_stp (dir6_lt _), ← u_dir6]; exact .inr ⟨rfl, he⟩)
      (by rw [ringP_in (by omega), ringP_end (by omega), show m + (l - m) = l by omega]; exact fun q => B.Γ.simple m l (by omega) (by omega) q.symm)
    rw [low] at j
    omega
  have key : ∀ A : Tri, ∀ x ∈ fine (B.Γ.p m) (dir6 e), x ∈ sides A → windT (co A) (ringP B.Γ m l) (l - m + 1) = 0 → co A = tri (B.Γ.p m) (dir6 (e - 1)) := fun A x x1 x2 z => by
    obtain ⟨c1, c2⟩ := at_fine (dir6_lt _) x1 x2
    rcases tri_of (dir6_lt e) (at_co c1) (at_co c2) with q | q
    · exact absurd (q ▸ z) up
    · rw [q, dir6_pred]
  rcases wall_or (m := m) (e := e) h with h | ⟨T₁, h1, s₁, k1, k2⟩
  · exact ⟨T, h, key T s hs hT (wall am ml lo he h), s, hs, hT⟩
  · exact ⟨T₁, h1, key T₁ s₁ k1 k2 (wall am ml lo he h1), s₁, k1, k2⟩

end Board

end KagomeFront
#print axioms KagomeFront.Board.wall
#print axioms KagomeFront.Board.wall_below
