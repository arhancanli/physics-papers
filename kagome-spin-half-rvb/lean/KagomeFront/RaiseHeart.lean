/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LastGeo
import KagomeFront.LegalFirst
import KagomeFront.LeftPlan

/-! # THE HEART OF A RAISE: the right side goes over to another board, up to a set `L`

**Statement (`Board.carry`).**  `B` the old board, `t` the new one, `L` a set of nodes, free.  Let `v` be right of `B` by a way all of whose nodes have advances at most `N` (`RightN`; for finitely many `v` one `N` is enough, `right_bound`).  If
* `first`: the first node of a way, `p_y + u(e)` with `a ≤ y ≤ o`, `e` to the right of the path, lies in `L` or right of `t`;
* `leave`: a step of a way out of `L` ends in `L` or right of `t`;
* `off`: no node right of `B` and not in `L` lies on the path of `t`;
* `strip`: such a node, if its advances are at most `N`, lies in the strip of `t`,
then `v` lies in `L` or right of `t`.
PAPER PROOF.  Follow the old way `W` from its first node behind the path.  This node is in `L` or right of `t` by `first`.  Every later node is right of `B` too (the way, cut off there).  If the node before it is in `L`, use `leave`.
If the node before it is right of `t` and the node itself is not in `L`, then it is off the path of `t` and in its strip, and the right side is closed under such a step (`OnRight.next`).  Nothing is cut and glued, no winding number occurs.
USE.  Raises to 2, 3, 5: `L = ∅`.  Raise to 1 with the column `x = x_A` below `A` as base path: `L = {row below A, x ≤ x_A}`.  Raise to 4:  -/

set_option maxHeartbeats 800000

namespace KagomeFront

open Win Pic Cost

/-- all six advances are at most `N` -/
def Bd (N : ℤ) (v : ℤ × ℤ) : Prop := ∀ j : ℤ, advance j v ≤ N

theorem Bd.mono {N N' : ℤ} {v : ℤ × ℤ} (h : Bd N v) (l : N ≤ N') : Bd N' v := fun j => (h j).trans l

/-- right of the board by a way whose nodes have advances at most `N` -/
def Board.RightN (B : Board) (N : ℤ) (v : ℤ × ℤ) : Prop := ∃ y, B.a ≤ y ∧ y ≤ B.o ∧ ∃ m, ∃ W : Walk m, Flood B.Γ B.g y v m W ∧ ∀ i, i ≤ m → Bd N (W.p i)

theorem Board.RightN.right {B : Board} {N : ℤ} {v : ℤ × ℤ} (h : B.RightN N v) : B.Right v := by
  obtain ⟨y, y1, y2, m, W, F, -⟩ := h; exact ⟨y, y1, y2, m, W, F⟩

theorem Board.RightN.mono {B : Board} {N N' : ℤ} {v : ℤ × ℤ} (h : B.RightN N v) (l : N ≤ N') : B.RightN N' v := by
  obtain ⟨y, y1, y2, m, W, F, b⟩ := h; exact ⟨y, y1, y2, m, W, F, fun i hi => (b i hi).mono l⟩

theorem advance_abs (j : ℤ) (v : ℤ × ℤ) : advance j v ≤ |v.1| + |v.2| := by
  have a1 := le_abs_self v.1; have a2 := neg_abs_le v.1; have b1 := le_abs_self v.2; have b2 := neg_abs_le v.2
  generalize |v.1| = a at *; generalize |v.2| = b at *
  unfold advance adv; split_ifs <;> omega

theorem Board.Right.bound {B : Board} {v : ℤ × ℤ} (h : B.Right v) : ∃ N : ℤ, B.RightN N v := by
  obtain ⟨y, y1, y2, m, W, F⟩ := h
  refine ⟨|(W.p 0).1| + |(W.p 0).2| + m, y, y1, y2, m, W, F, fun i hi j => ?_⟩
  have l := (W.lip j 0 i (by omega)).2
  rw [Nat.zero_add] at l
  have a := advance_abs j (W.p 0)
  have c : (i : ℤ) ≤ m := by exact_mod_cast hi
  linarith

/-- **one `N` for finitely many nodes** -/
theorem Board.right_bound (B : Board) {V : Set (ℤ × ℤ)} (hV : V.Finite) : ∃ N : ℤ, ∀ v ∈ V, B.Right v → B.RightN N v := by
  have q : ∀ v, ∃ N : ℤ, B.Right v → B.RightN N v := fun v => by
    by_cases h : B.Right v
    · obtain ⟨N, hN⟩ := h.bound; exact ⟨N, fun _ => hN⟩
    · exact ⟨0, fun q => absurd q h⟩
  choose f hf using q
  obtain ⟨N, hN⟩ := (hV.image f).bddAbove
  exact ⟨N, fun v hv r => (hf v r).mono (hN (Set.mem_image_of_mem f hv))⟩

/-- **THE HEART**: what is right of the old board lies in `L` or right of the new one -/
theorem Board.carry {B t : Board} {N : ℤ} (L : Set (ℤ × ℤ))
    (first : ∀ (y : ℕ) (e : ℤ), B.a ≤ y → y ≤ B.o → -2 ≤ e - B.Γ.D (y - 1) → e - B.Γ.D (y - 1) ≤ 2 → e < B.Γ.D y → Bd N (B.Γ.p y + u e) → B.Right (B.Γ.p y + u e) → B.Γ.p y + u e ∈ L ∨ t.Right (B.Γ.p y + u e))
    (leave : ∀ (v : ℤ × ℤ) (e : ℤ), v ∈ L → B.Right v → B.Right (v + u e) → Bd N (v + u e) → v + u e ∈ L ∨ t.Right (v + u e))
    (off : ∀ v, B.Right v → v ∉ L → ∀ j, j ≤ t.n → t.Γ.p j ≠ v)
    (strip : ∀ v, B.Right v → v ∉ L → Bd N v → advance t.g (t.Γ.p 0) ≤ advance t.g v ∧ advance t.g v ≤ advance t.g (t.Γ.p t.n))
    {v : ℤ × ℤ} (h : B.RightN N v) : v ∈ L ∨ t.Right v := by
  obtain ⟨y, y1, y2, m, W, F, b⟩ := h
  have lt := F.lt; have a1 := B.a_pos
  have R : ∀ i, y < i → i ≤ m → B.Right (W.p i) := fun i p q => ⟨y, y1, y2, F.take p q⟩
  have key : ∀ k, y + 1 + k ≤ m → W.p (y + 1 + k) ∈ L ∨ t.Right (W.p (y + 1 + k)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [Nat.add_zero] at hk ⊢
      have st : W.p (y + 1) = B.Γ.p y + u (W.D y) := by rw [W.step y lt, F.same_p y le_rfl]
      have tr := W.turn (y - 1) (by omega)
      rw [show y - 1 + 1 = y by omega, F.same_D (y - 1) (by omega)] at tr
      have r := R (y + 1) (by omega) hk
      have bd := b (y + 1) hk
      rw [st] at r bd ⊢
      exact first y _ y1 y2 tr.1 tr.2 F.right bd r
    | succ k ih =>
      intro hk
      have st : W.p (y + 1 + (k + 1)) = W.p (y + 1 + k) + u (W.D (y + 1 + k)) := W.step (y + 1 + k) (by omega)
      have r := R (y + 1 + (k + 1)) (by omega) hk
      have bd := b (y + 1 + (k + 1)) hk
      have r0 := R (y + 1 + k) (by omega) (by omega)
      rw [st] at r bd ⊢
      by_cases c : W.p (y + 1 + k) + u (W.D (y + 1 + k)) ∈ L
      · exact Or.inl c
      rcases ih (by omega) with q | q
      · exact leave _ _ q r0 r bd
      · obtain ⟨s1, s2⟩ := strip _ r c bd
        exact Or.inr (q.step _ (off _ r c) s2 s1)
  have q := key (m - (y + 1)) (by omega)
  rwa [show y + 1 + (m - (y + 1)) = m by omega, F.ends] at q

/-- the form for a whole region -/
theorem Board.carry_reg {B t : Board} {N : ℤ} {L V : Set (ℤ × ℤ)} (bound : ∀ v ∈ V, B.Right v → B.RightN N v) (H : ∀ v, B.RightN N v → v ∈ L ∨ t.Right v) (dis : ∀ v ∈ V, v ∉ L) : ∀ v ∈ V, B.Right v → t.Right v :=
  fun v hv r => (H v (bound v hv r)).resolve_left (dis v hv)

end KagomeFront

#print axioms KagomeFront.Board.right_bound
#print axioms KagomeFront.Board.carry
