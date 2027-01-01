/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.TouchDir
import KagomeFront.HangPot

/-! # Tools for the closing sum: `Hinge`, `sum_mid`, edges without crossing, the rest of the plan behind `K'`

`Hinge B y`: `y` is an inner point of an edge with an end on the right side of the board; then `val = 0` and `y` is not on the path (`Hinge.zero`).  `rest_path`: what follows after a node on `K'` stays on the right of `K'`.  Used in OverSix, OverSeven, CloseSum. -/

set_option maxHeartbeats 3200000

namespace KagomeFront

open Finset Win

variable {x : ℕ → ℤ} {w : ℤ} {B : Board} {y : ℤ × ℤ}

theorem Board.right_off {v : ℤ × ℤ} (h : B.Right v) : ∀ j, j ≤ B.n → B.Γ.p j ≠ v := by
  obtain ⟨z, -, -, m, W, F⟩ := h
  intro j hj
  have q := F.off m F.lt le_rfl j hj
  rwa [F.ends] at q

def Hinge (B : Board) (y : ℤ × ℤ) : Prop := ∃ (X : ℤ × ℤ) (e : ℤ), B.Right (X + u e) ∧ (B.Γ.p B.n).2 ≤ X.2 ∧ X.2 ≤ (B.Γ.p 0).2 ∧ (y = third X (X + u e) 1 ∨ y = third X (X + u e) 2)

theorem Hinge.zero (H : Hung B.Γ) (g5 : B.g = 5) (h : Hinge B y) : val B.Γ y = 0 ∧ OffP B.Γ y := by
  obtain ⟨X, e, ⟨y0, a1, o1, m, W, F⟩, r1, r2, h⟩ := h
  rw [g5] at F
  obtain ⟨k, rfl⟩ : ∃ k, y0 = k + 1 := ⟨y0 - 1, by have := B.a_pos; omega⟩
  have z := right_val H F (by have := B.o_lt; omega)
  have off : ∀ j, j ≤ B.n → B.Γ.p j ≠ X + u e := fun j hj => by
    have q := F.off m F.lt le_rfl j hj
    rwa [F.ends] at q
  have l := F.low m le_rfl
  have hh := F.high m le_rfl
  rw [adv_five, adv_five, F.ends] at l hh
  have q := edge_val H off ⟨r1, r2⟩ ⟨by omega, by omega⟩
  rcases h with rfl | rfl
  · exact ⟨by rw [third_one]; exact q.1.trans z, off_edge off le_rfl (by norm_num)⟩
  · exact ⟨by rw [third_two]; exact q.2.trans z, off_edge off (by norm_num) (by norm_num)⟩

theorem sum_mid {f : ℕ → ℤ} {a m n : ℕ} (am : a ≤ m) (mn : m ≤ n) (base : ∀ i, i < a → f i = 0) (rest : ∀ i, m ≤ i → i < n → f i = 0) (s : ∑ i ∈ range n, f i = 0) : ∑ i ∈ range (m - a), f (a + i) = 0 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le am
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le mn
  have h1 : ∑ i ∈ range a, f i = 0 := sum_eq_zero fun i hi => base i (mem_range.1 hi)
  have h2 : ∑ i ∈ range d, f (a + c + i) = 0 := sum_eq_zero fun i hi => rest _ (by omega) (by have := mem_range.1 hi; omega)
  rw [sum_range_add, sum_range_add, h1, h2] at s
  rw [Nat.add_sub_cancel_left]; linarith

theorem eg_ne {a b : ℤ × ℤ} (h : eg y a b ≠ 0) : ∃ r : ℤ, 0 ≤ r ∧ r ≤ 2 ∧ cl y (third a b r) (third a b (r + 1)) ≠ 0 := by
  by_contra c
  push_neg at c
  apply h
  have c0 := c 0 le_rfl (by norm_num)
  have c1 := c 1 (by norm_num) (by norm_num)
  have c2 := c 2 (by norm_num) le_rfl
  rw [show (0 : ℤ) + 1 = 1 by norm_num] at c0
  rw [show (1 : ℤ) + 1 = 2 by norm_num] at c1
  rw [show (2 : ℤ) + 1 = 3 by norm_num] at c2
  unfold eg; rw [c0, c1, c2]; rfl

theorem eg_low {a b : ℤ × ℤ} (ha : 3 * a.2 ≤ y.2) (hb : 3 * b.2 ≤ y.2) : eg y a b = 0 := by
  by_contra c
  obtain ⟨r, r0, r2, h⟩ := eg_ne c
  rcases cl_ne h with ⟨p, q, -⟩ | ⟨p, q, -⟩ <;> unfold third at p q <;> dsimp only at p q <;> interval_cases r <;> omega

theorem eg_high {a b : ℤ × ℤ} (ha : y.2 < 3 * a.2) (hb : y.2 < 3 * b.2) : eg y a b = 0 := by
  by_contra c
  obtain ⟨r, r0, r2, h⟩ := eg_ne c
  rcases cl_ne h with ⟨p, q, -⟩ | ⟨p, q, -⟩ <;> unfold third at p q <;> dsimp only at p q <;> interval_cases r <;> omega

theorem eg_flat {a b : ℤ × ℤ} (h' : a.2 = b.2) : eg y a b = 0 := by
  by_contra c
  obtain ⟨r, r0, r2, h⟩ := eg_ne c
  rcases cl_ne h with ⟨p, q, -⟩ | ⟨p, q, -⟩ <;> unfold third at p q <;> dsimp only at p q <;> interval_cases r <;> omega

theorem eg_pos {a b : ℤ × ℤ} (y1 : y.1 < 0) (ha : 0 ≤ a.1) (hb : 0 ≤ b.1) : eg y a b = 0 :=
  eg_zero fun r r0 r3 _ => by unfold third; dsimp only; interval_cases r <;> omega

theorem rest_rk (k : KLine x w) (hy : PtL x y) {v : ℤ × ℤ} (h : RK x v) {d : ℤ} (d5 : 5 ≤ d) (d7 : d ≤ 7) : RK x (v + u d) ∧ eg y v (v + u d) = 0 := by
  obtain ⟨h', z⟩ := rk_step k h d5 d7
  refine ⟨h', ?_⟩
  rcases hy with l | ⟨l1, l2⟩
  · exact z y l
  · have p : ∀ v, RK x v → 0 ≤ v.1 := fun v h => by
      by_cases c : 0 < v.2
      · exact h.2 c
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, v.2 = -(j : ℤ) := ⟨(-v.2).toNat, by omega⟩
        exact (k.pos j).trans (h.1 j hj)
    exact eg_pos (by omega) (p _ h) (p _ h')

/-- what follows after a node on or behind `K'` does not count -/
theorem rest_path (k : KLine x w) (g5 : B.g = 5) (hy : PtL x y) {j₀ : ℕ} (oj : B.o ≤ j₀) (h : RK x (B.Γ.p j₀)) (d7 : ∀ i, j₀ ≤ i → i < B.n → B.Γ.D i ≤ 7) : ∀ i, j₀ ≤ i → i < B.n → eg y (B.Γ.p i) (B.Γ.p (i + 1)) = 0 := by
  have d5 : ∀ i, j₀ ≤ i → i < B.n → 5 ≤ B.Γ.D i := fun i i1 i2 => plan_dir g5 (B.n - i - 1) i (by omega) (by omega)
  have R : ∀ t, j₀ + t ≤ B.n → RK x (B.Γ.p (j₀ + t)) := by
    intro t
    induction t with
    | zero => intro _; exact h
    | succ t ih =>
      intro ht
      have st := B.Γ.step (j₀ + t) (by omega)
      have q := (rest_rk k hy (ih (by omega)) (d5 (j₀ + t) (by omega) (by omega)) (d7 (j₀ + t) (by omega) (by omega))).1
      rw [← st] at q; exact q
  intro i i1 i2
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le i1
  rw [B.Γ.step _ i2]
  exact (rest_rk k hy (R t i2.le) (d5 _ i1 i2) (d7 _ i1 i2)).2

theorem kf_add71 (k : KLine x w) (m : ℕ) : ∀ s : ℕ, kf x (m + s) ≤ kf x m + s
  | 0 => by simp
  | s + 1 => by have a := kf_add71 k m s; have b := (kf_mono k (m + s)).2; rw [← Nat.add_assoc]; push_cast; omega

end KagomeFront

#print axioms KagomeFront.Hinge.zero
#print axioms KagomeFront.rest_path
