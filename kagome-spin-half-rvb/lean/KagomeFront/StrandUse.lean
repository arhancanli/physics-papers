/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Strand

/-! # Uses of Lemma S

* `Board.start_right`: the neighbour of a chain node on the right side is a node of the path or right of it.
* **`Bk.NewPath.right_edge`**: an edge that leaves a common node `p m`, `m ≤ y`, on the right side and does not end right of the new path ends in a COMMON node.  So in the field `other` of `GeoDead` only right chords of the old chain are left at such a node.
* `Board.inner`: no later node lies inside the pocket behind a right chord, next to both ends of the chord.
* `Board.chord_ends`: the directions at the two ends of a right chord: 3 cases at `p m`, 3 at `p l`. -/

namespace KagomeFront

theorem adv_u_abs (g d : ℤ) : -1 ≤ adv g (ux d) (uy d) ∧ adv g (ux d) (uy d) ≤ 1 := by
  rcases u_cases d with k | k | k | k | k | k <;> unfold adv <;> split_ifs <;> omega

namespace Board

variable {B : Board}

theorem adv_nb (g : ℤ) (v : ℤ × ℤ) (e : ℤ) : advance g v - 1 ≤ advance g (v + u e) ∧ advance g (v + u e) ≤ advance g v + 1 := by
  have h := adv_u_abs g e
  have k : advance g (v + u e) = advance g v + adv g (ux e) (uy e) := adv_add g v.1 v.2 (ux e) (uy e)
  omega

theorem far7 (F : B.Fine) {m : ℕ} (mo : m ≤ B.o) : advance B.g (B.Γ.p m) + 7 ≤ advance B.g (B.Γ.p B.n) := by
  have ao := F.a_lt
  have on := B.o_lt
  rcases mo.lt_or_eq with h | h
  · have := F.far m h; omega
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have f := F.far k (by omega)
    rw [B.Γ.step k (by omega)]
    have := adv_nb B.g (B.Γ.p k) (B.Γ.D k)
    omega

theorem start_right (F : B.Fine) {m : ℕ} {e : ℤ} (am : B.a ≤ m) (mo : m ≤ B.o) (e1 : B.Γ.D (m - 1) - 3 < e) (e2 : e < B.Γ.D m) (off : ∀ j, j ≤ B.n → B.Γ.p j ≠ B.Γ.p m + u e) :
    B.Right (B.Γ.p m + u e) := by
  have ap := B.a_pos
  have on := B.o_lt
  have tu := B.Γ.turn (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at tu
  have d := F.deep m am (by omega)
  have f := far7 F mo
  have k := adv_nb B.g (B.Γ.p m) e
  exact ⟨m, am, mo, OnRight.start B.base B.target' (by omega) (by omega) ⟨by omega, by omega⟩ e2 off (by omega) (by omega)⟩

/-- the two ends of a right chord: the path comes into `p m` in one of three directions (`a < m`), and into `p l` in one of three -/
theorem chord_ends (F : B.Fine) {m l : ℕ} {e : ℤ} (am : B.a ≤ m) (ml : m + 1 < l) (ln : l < B.n) (he : B.Γ.p l = B.Γ.p m + u e) (e1 : B.Γ.D (m - 1) - 3 < e) (e2 : e < B.Γ.D m) :
    (B.a < m → B.Γ.D (m - 1) = e - 1 ∨ B.Γ.D (m - 1) = e + 1 ∨ B.Γ.D (m - 1) = e + 2) ∧
      (B.Γ.D (l - 1) = e - 1 ∨ B.Γ.D (l - 1) = e - 2 ∨ B.Γ.D (l - 1) = e - 4 ∧ B.Γ.D l = e - 2) := by
  obtain ⟨n1, n2, n3, n4⟩ := chord_numbers am ml ln he e1 e2
  constructor
  · intro h
    obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel] at e1 ⊢
    have t := turn4 F (k := M) (by omega) (by omega)
    by_cases q : B.Γ.D (M + 1) = B.Γ.D M
    · omega
    · have f : B.Γ.D M ≠ e := fun z => F.ends_ M (by omega) (by omega) q l ln.le (by unfold Walk.fin; rw [z]; exact he)
      omega
  · obtain ⟨L, rfl⟩ : ∃ L, l = L + 1 := ⟨l - 1, by omega⟩
    rw [Nat.add_sub_cancel] at n1 n2 ⊢
    have t := turn4 F (k := L) (by omega) ln
    have opp : B.Γ.D L ≠ e - 3 ∨ B.Γ.D (L + 1) ≠ e - 3 := by omega
    by_cases q : B.Γ.D (L + 1) = B.Γ.D L
    · omega
    · have f : B.Γ.D L ≠ e - 3 := fun z => F.ends_ L (by omega) ln q m (by omega) (by
        unfold Walk.fin
        rw [z, he]
        have d1 := ux_add_three (e - 3)
        have d2 := uy_add_three (e - 3)
        rw [sub_add_cancel] at d1 d2
        refine Prod.ext ?_ ?_
        · change _ = (B.Γ.p m).1 + ux e + ux (e - 3); omega
        · change _ = (B.Γ.p m).2 + uy e + uy (e - 3); omega)
      omega

/-- the two neighbours of a right chord inside its pocket are not met later -/
theorem inner {m l k : ℕ} {e : ℤ} (am : B.a ≤ m) (ml : m + 1 < l) (lk : l < k) (kn : k < B.n) (he : B.Γ.p l = B.Γ.p m + u e) (e1 : B.Γ.D (m - 1) - 3 < e) (e2 : e + 1 < B.Γ.D m)
    (hk : B.Γ.p k = B.Γ.p m + u (e + 1)) : False := by
  obtain ⟨n1, -, n3, -⟩ := chord_numbers am ml (by omega) he e1 (by omega)
  obtain ⟨-, q2, -, -⟩ := chord_numbers am (by omega : m + 1 < k) kn hk (by omega) e2
  obtain ⟨L, rfl⟩ : ∃ L, l = L + 1 := ⟨l - 1, by omega⟩
  rw [Nat.add_sub_cancel] at n1
  have h1 : (B.Γ.p (L + 1)).1 = (B.Γ.p m).1 + ux e := congrArg Prod.fst he
  have h2 : (B.Γ.p (L + 1)).2 = (B.Γ.p m).2 + uy e := congrArg Prod.snd he
  have g1 : (B.Γ.p k).1 = (B.Γ.p m).1 + ux (e + 1) := congrArg Prod.fst hk
  have g2 : (B.Γ.p k).2 = (B.Γ.p m).2 + uy (e + 1) := congrArg Prod.snd hk
  obtain ⟨b1, b2⟩ := u_sum (e + 2)
  rw [show e + 2 - 2 = e by ring, show e + 2 - 1 = e + 1 by ring] at b1 b2
  obtain ⟨c1, c2⟩ := u_mod (a := e - 4) (b := e + 2) (by omega)
  have hq : B.Γ.p k = B.Γ.p (L + 1) + u (e - 4) := by
    refine Prod.ext ?_ ?_
    · change _ = (B.Γ.p (L + 1)).1 + ux (e - 4); omega
    · change _ = (B.Γ.p (L + 1)).2 + uy (e - 4); omega
  have n5 : B.Γ.D L ≠ e - 1 := fun z => by
    obtain ⟨l1, l2⟩ := B.Γ.pt (i := L) (by omega)
    rw [z] at l1 l2
    have d1 := ux_add_three (e - 1)
    have d2 := uy_add_three (e - 1)
    rw [show e - 1 + 3 = e + 2 by ring] at d1 d2
    exact B.Γ.simple L k (by omega) kn.le (Prod.ext (by omega) (by omega))
  have tu := B.Γ.turn L (by omega)
  have lk2 : L + 1 + 1 < k := by
    by_contra z
    obtain rfl : k = L + 1 + 1 := by omega
    have s := B.Γ.step (L + 1) (by omega)
    rw [hq] at s
    have s1 : u (e - 4) = u (B.Γ.D (L + 1)) := add_left_cancel s
    exact u_ne (by omega) s1
  obtain ⟨r1, -, -, -⟩ := chord_numbers (m := L + 1) (l := k) (e := e - 4) (by omega) lk2 kn hq (by rw [Nat.add_sub_cancel]; omega) (by omega)
  omega

end Board

variable {B t : Board} {o' σ y : ℕ} {Dead : ℤ × ℤ → Prop}

/-- **an edge on the right side of a common node that does not end right of the new path ends in a common node** -/
theorem Bk.NewPath.right_edge (h : Bk.NewPath B t o' σ Dead y) (F : t.Fine) (low : B.Low) {m : ℕ} {e : ℤ} (am : t.a ≤ m) (my : m ≤ y) (e1 : t.Γ.D (m - 1) - 3 < e) (e2 : e < t.Γ.D m)
    (no : ¬ t.Right (t.Γ.p m + u e)) : ∃ l, l ≤ y ∧ t.Γ.p l = t.Γ.p m + u e := by
  have mo : m ≤ t.o := le_trans my h.renew.o_ge
  have on := t.o_lt
  have ap := t.a_pos
  by_contra q
  refine no (Board.start_right F am mo e1 e2 fun l ln he => ?_)
  rcases Nat.lt_or_ge y l with yl | yl
  swap
  · exact q ⟨l, yl, he⟩
  rcases Nat.lt_or_ge (m + 1) l with a | a
  · rcases ln.lt_or_eq with b | b
    · exact h.no_later F low am a yl b he e1 e2
    · have f := Board.far7 F mo
      have k := Board.adv_nb t.g (t.Γ.p m) e
      rw [← he, show t.Γ.p l = t.Γ.p t.n from congrArg t.Γ.p b] at k
      omega
  · obtain rfl : l = m + 1 := by omega
    have s := t.Γ.step m (by omega)
    rw [he] at s
    have tu := t.Γ.turn (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega] at tu
    exact u_ne (by omega) (add_left_cancel s)

end KagomeFront
#print axioms KagomeFront.Board.chord_ends
#print axioms KagomeFront.Board.inner
#print axioms KagomeFront.Bk.NewPath.right_edge
