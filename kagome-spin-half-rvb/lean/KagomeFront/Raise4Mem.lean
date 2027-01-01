/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Raise4Cut
import KagomeFront.Raise4Wedge

/-! # `MemOut` at the raise to 4, and the theorem without it

Every step of the memory has a triangle that is not left of `K'`: the one on the right of an edge whose second node is strictly right of `K'`. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

variable {x : ℕ → ℤ} {w : ℤ}

theorem kf_b (k : KLine x w) {m j : ℕ} (h : m ≤ 3 * j) : kf x m ≤ 3 * x j := by
  have := kf_add k (m := m) (3 * j - m)
  rwa [Nat.add_sub_cancel' h, kf0] at this

theorem memOut_right (k : KLine x w) {A : Past} (h0 : ∀ i, i ≤ A.e → ∀ j : ℕ, (A.p i).2 = -(j : ℤ) → x j ≤ (A.p i).1) (h1 : ∀ i, 1 ≤ i → i ≤ A.e → NodeRight x (A.p i)) : MemOut x A := by
  rintro q ⟨i, d, hi, hd, e, hq⟩
  obtain ⟨r, r3, rfl⟩ := fine_iff.1 hq
  have a0 := h0 i hi.le
  have b0 := h1 (i + 1) (by omega) hi
  rw [e] at b0
  clear e hq h0 h1
  generalize A.p i = a at a0 b0 ⊢
  obtain ⟨a1, a2⟩ := a
  unfold NodeRight at b0
  have row : ∀ z : ℤ, z ≤ 0 → ∃ j : ℕ, z = -(j : ℤ) := fun z h => ⟨(-z).toNat, by omega⟩
  -- a triangle with the point `s` at its foot: above row 0, or beyond the bound
  have up : ∀ (s1 s2 : ℤ) (j : ℕ), s2 < 0 → -s2 ≤ 3 * (j : ℤ) → 3 * x j < s1 + 1 → ¬ LeftTri x ((s1, s2), true) := fun s1 s2 j h h' b l => by
    have q1 := (l.2 (-s2 - 1).toNat (by dsimp only; omega)).1 rfl
    have q2 := kf_b k (m := (-s2 - 1).toNat + 1) (j := j) (by omega)
    dsimp only at q1; omega
  have dn : ∀ (s1 s2 : ℤ) (j : ℕ), s2 < 0 → -s2 - 1 ≤ 3 * (j : ℤ) → 3 * x j < s1 → ¬ LeftTri x ((s1, s2), false) := fun s1 s2 j h h' b l => by
    have q1 := (l.2 (-s2 - 1).toNat (by dsimp only; omega)).2 rfl
    have q2 := kf_b k (m := (-s2 - 1).toNat) (j := j) (by omega)
    dsimp only at q1; omega
  have hi' : ∀ T : Tri, 0 ≤ T.1.2 → ¬ LeftTri x T := fun T h l => absurd l.1 (not_lt.2 h)
  interval_cases d
  · have E : Win.stp (Win.org (a1, a2) 0 r) 0 = ((3 * a1 + r, 3 * a2), 0) := Prod.ext (Prod.ext (by simp [Win.stp, Win.org, Win.go, Win.U]) (by simp [Win.stp, Win.org, Win.go, Win.U])) (by simp [Win.stp])
    refine ⟨((3 * a1 + r, 3 * a2), true), by rw [E]; simp [sides], ?_⟩
    rcases lt_or_ge (3 * a2) 0 with h | h
    · obtain ⟨j, hj⟩ := row a2 (by omega)
      have := a0 j hj
      dsimp only at this
      exact up _ _ j h (by omega) (by omega)
    · exact hi' _ h
  · have E : Win.stp (Win.org (a1, a2) 1 r) 1 = ((3 * a1, 3 * a2 + r), 1) := Prod.ext (Prod.ext (by simp [Win.stp, Win.org, Win.go, Win.U]) (by simp [Win.stp, Win.org, Win.go, Win.U])) (by simp [Win.stp])
    refine ⟨((3 * a1, 3 * a2 + r), true), by rw [E]; simp [sides], ?_⟩
    rcases lt_or_ge (3 * a2 + r) 0 with h | h
    · obtain ⟨j, hj⟩ := row a2 (by omega)
      have := a0 j hj
      dsimp only at this
      exact up _ _ j h (by omega) (by omega)
    · exact hi' _ h
  · have E : Win.stp (Win.org (a1, a2) 2 r) 2 = ((3 * a1 - r, 3 * a2 + r), 2) := Prod.ext (Prod.ext (by simp [Win.stp, Win.org, Win.go, Win.U] <;> omega) (by simp [Win.stp, Win.org, Win.go, Win.U])) (by simp [Win.stp])
    refine ⟨((3 * a1 - r, 3 * a2 + r), false), by rw [E]; simp [sides], ?_⟩
    rcases lt_or_ge (3 * a2 + r) 0 with h | h
    · obtain ⟨j, hj⟩ := row (a2 + 1) (by omega)
      have b := b0 j (by simp [Win.U]; omega)
      simp [Win.U] at b
      have := k.step j
      exact dn _ _ (j + 1) h (by push_cast; omega) (by omega)
    · exact hi' _ h
  · have E : Win.stp (Win.org (a1, a2) 3 r) 3 = ((3 * a1 - r - 1, 3 * a2), 0) := Prod.ext (Prod.ext (by simp [Win.stp, Win.org, Win.go, Win.U] <;> omega) (by simp [Win.stp, Win.org, Win.go, Win.U])) (by simp [Win.stp])
    refine ⟨((3 * a1 - r - 1, 3 * a2), true), by rw [E]; simp [sides], ?_⟩
    rcases lt_or_ge (3 * a2) 0 with h | h
    · obtain ⟨j, hj⟩ := row a2 (by omega)
      have b := b0 j (by simp [Win.U]; omega)
      simp [Win.U] at b
      exact up _ _ j h (by omega) (by omega)
    · exact hi' _ h
  · have E : Win.stp (Win.org (a1, a2) 4 r) 4 = ((3 * a1, 3 * a2 - r - 1), 1) := Prod.ext (Prod.ext (by simp [Win.stp, Win.org, Win.go, Win.U]) (by simp [Win.stp, Win.org, Win.go, Win.U] <;> omega)) (by simp [Win.stp])
    refine ⟨((3 * a1, 3 * a2 - r - 1), true), by rw [E]; simp [sides], ?_⟩
    rcases lt_or_ge (3 * a2 - r - 1) 0 with h | h
    · obtain ⟨j, hj⟩ := row (a2 - 1) (by omega)
      have b := b0 j (by simp [Win.U]; omega)
      simp [Win.U] at b
      exact up _ _ j h (by omega) (by omega)
    · exact hi' _ h
  · have E : Win.stp (Win.org (a1, a2) 5 r) 5 = ((3 * a1 + r + 1, 3 * a2 - r - 1), 2) := Prod.ext (Prod.ext (by simp [Win.stp, Win.org, Win.go, Win.U]) (by simp [Win.stp, Win.org, Win.go, Win.U] <;> omega)) (by simp [Win.stp])
    refine ⟨((3 * a1 + r + 1, 3 * a2 - r - 1), false), by rw [E]; simp [sides], ?_⟩
    rcases lt_or_ge (3 * a2 - r - 1) 0 with h | h
    · obtain ⟨j, hj⟩ := row (a2 - 1) (by omega)
      have b := b0 j (by simp [Win.U]; omega)
      simp [Win.U] at b
      exact dn _ _ j h (by omega) (by omega)
    · exact hi' _ h

/-- **the whole invariant at the raise to 4**, from `Raised3` -/
theorem inv_raise_three' {n : ℝ} {A A' : Past} {B t : Board} {L : Set (ℤ × ℤ)} {a' m : ℕ} (k : KLine x w) (n1 : 2097152 ≤ n) (inv : InvW x n 3 A B L) (R : Raised3 x n B t A' a' m) : InvW x n 4 A' t L := by
  have le := R.le
  have eN := R.e
  obtain ⟨ln1, ln2⟩ := R.len
  have rt : ∀ i, 1 ≤ i → i ≤ A'.e → NodeRight x (A'.p i) := fun i i1 hi => by rw [R.p i hi]; exact inv.right le_rfl _ (Or.inl ⟨B.a + i, by omega, by omega, rfl⟩)
  refine inv_raise_three k n1 inv R (memOut_right k (fun i hi j hj => ?_) rt)
  rcases Nat.eq_zero_or_pos i with rfl | i1
  · obtain ⟨jA, -, hA⟩ := R.foot
    rw [R.p 0 hi, Nat.add_zero, hA] at hj ⊢
    obtain rfl : jA = j := by have hj : -(jA : ℤ) = -(j : ℤ) := hj; omega
    exact le_rfl
  · exact (rt i i1 hi j hj).le

/-- **what is left at the raise to 4**: as `Raised3`, but the clause on the memory is replaced by the shape of the two plans (`Plan4`).  Not elementary: `grow`, `tip`, and in `plan` the field `free` (the new last ray misses the old path: `ray_chain`, `ray_base`) -/
structure Raised4 (x : ℕ → ℤ) (n : ℝ) (B t : Board) (A' : Past) (a' m c : ℕ) (ρ : ℤ) : Prop where
  g : B.g = 3
  fine : B.Fine
  d0 : 0 ≤ B.Γ.D 0 ∧ B.Γ.D 0 ≤ 4
  back : ∀ i, i < B.a → B.Γ.D i = 1 ∨ B.Γ.D i = 2
  foot : ∃ j : ℕ, 1 ≤ j ∧ B.Γ.p B.a = kn x j
  le : B.a ≤ a'
  col : (B.Γ.p a').1 = 0 ∧ 1 ≤ (B.Γ.p a').2
  west : ∀ i, a' < i → i ≤ B.n → (B.Γ.p i).1 ≤ -1
  wide : ∀ v : ℤ × ℤ, (∀ j, av j v ≤ n + 1) → (B.Γ.p B.n).1 < v.1
  gt : t.g = 4
  fineT : t.Fine
  base : ∀ i, i < t.a → t.Γ.D i = 4
  len : t.o = t.a + m ∧ a' + m ≤ B.o
  chain : ∀ i, i ≤ m → t.Γ.p (t.a + i) = B.Γ.p (a' + i)
  ends : ∀ k, t.a ≤ k → k < t.o → t.Γ.D (k + 1) ≠ t.Γ.D k → (∃ k', a' < k' ∧ k' ≤ B.o ∧ t.Γ.fin k = B.Γ.p k') ∨ ∃ k', a' ≤ k' ∧ k' < B.o ∧ B.Γ.D (k' + 1) ≠ B.Γ.D k' ∧ t.Γ.fin k = B.Γ.fin k'
  e : A'.e = a' - B.a
  p : ∀ i, i ≤ A'.e → A'.p i = B.Γ.p (B.a + i)
  tg : ∀ i, i ≤ A'.e → A'.t i ≤ 2
  sec : ∀ i, i ≤ A'.e → InSec (A'.t i) (A'.p i)
  grow : ∀ v, (∀ j, av j v ≤ n + 1) → v.1 ≤ -1 → B.Right v → t.Right v
  tip : ∀ k, t.a ≤ k → k < t.o → t.Γ.D (k + 1) ≠ t.Γ.D k → (t.Γ.fin k).1 = 0 → B.Right (t.Γ.fin k) → t.Right (t.Γ.fin k)
  plan : Plan4 n B t a' c ρ

theorem Raised4.raised {n : ℝ} {A' : Past} {B t : Board} {a' m c : ℕ} {ρ : ℤ} (R : Raised4 x n B t A' a' m c ρ) : Raised3 x n B t A' a' m :=
  { g := R.g, fine := R.fine, d0 := R.d0, back := R.back, foot := R.foot, le := R.le, col := R.col, west := R.west, wide := R.wide, gt := R.gt, fineT := R.fineT, base := R.base, len := R.len, chain := R.chain, ends := R.ends, e := R.e, p := R.p, tg := R.tg, sec := R.sec, grow := R.grow, tip := R.tip,
    mem := fun V y rV rt s nf y2 y1 => mem_of_plan R.g R.d0 R.back (by obtain ⟨j, j1, h⟩ := R.foot; rw [h]; change -(j : ℤ) ≤ -1; omega) R.le R.col.1 R.wide R.gt R.base R.e R.p R.plan rV rt s nf y2 y1 }

/-- **THE RAISE TO 4: the whole invariant goes over**, from `Raised4` -/
theorem inv_raise_plan {n : ℝ} {A A' : Past} {B t : Board} {L : Set (ℤ × ℤ)} {a' m c : ℕ} {ρ : ℤ} (k : KLine x w) (n1 : 2097152 ≤ n) (inv : InvW x n 3 A B L) (R : Raised4 x n B t A' a' m c ρ) : InvW x n 4 A' t L := inv_raise_three' k n1 inv R.raised

end KagomeFront

#print axioms KagomeFront.memOut_right
#print axioms KagomeFront.inv_raise_three'
#print axioms KagomeFront.inv_raise_plan
