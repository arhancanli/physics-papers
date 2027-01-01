/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.ArmWind

/-! # The line `K'` below `e_0`, and the closed circuit

`KLine x w`: `K'` has one node `(x j, -j)` in every row below `e_0`; its steps, seen from below, have the directions `1` and `2`, and it stays within `w` of the vertical line (`w` = a constant times the length `l` of its pieces).
* `LeftK.step`: a step of the walk from the left of `K'` ends on the left of `K'` or ON it: `K'` cannot be jumped over.
* `KLine.ten`: if the end of the plan lies far enough to the right of `K'`, every node of the last ray on the left of `K'` is at least ten steps above the target line (step (f)); `KLine.meets`: where the last ray has passed `K'`.
* `close_loop`: an arm with its tags from a node `A` of `K'` to a node `B` of `K'`, whatever lies nearer to `e_0`, and the piece of `K'` between them: the closed path of step (d). -/

set_option maxHeartbeats 1600000

namespace KagomeFront

/-- the line `K'` below `e_0`: the node of the row `-j` is `(x j, -j)` -/
structure KLine (x : ℕ → ℤ) (w : ℤ) : Prop where
  zero : x 0 = 0
  step : ∀ j, x (j + 1) = x j ∨ x (j + 1) = x j + 1
  mid : ∀ j, 2 * x j ≤ j + w ∧ (j : ℤ) ≤ 2 * x j + w

/-- the node of `K'` in the row `-j` -/
def kn (x : ℕ → ℤ) (j : ℕ) : ℤ × ℤ := (x j, -(j : ℤ))

/-- `v` lies strictly on the left of `K'` (nothing is asked above `e_0`) -/
def LeftK (x : ℕ → ℤ) (v : ℤ × ℤ) : Prop := ∀ j : ℕ, v.2 = -(j : ℤ) → v.1 < x j

namespace KLine

variable {x : ℕ → ℤ} {w : ℤ} (k : KLine x w)

include k

theorem lip (j i : ℕ) : x j ≤ x (j + i) ∧ x (j + i) ≤ x j + i := by
  induction i with
  | zero => simp
  | succ i a =>
    have b := k.step (j + i)
    rw [← Nat.add_assoc]; push_cast
    rcases b with b | b <;> omega

theorem down (j : ℕ) : Nb (kn x j) (kn x (j + 1)) := by
  rcases k.step j with h | h
  · refine ⟨4, Prod.ext ?_ ?_⟩ <;> simp [kn, u, ux, uy, h]; ring
  · refine ⟨5, Prod.ext ?_ ?_⟩ <;> simp [kn, u, ux, uy, h]; ring

theorem up (j : ℕ) : Nb (kn x (j + 1)) (kn x j) := by
  rcases k.step j with h | h
  · refine ⟨1, Prod.ext ?_ ?_⟩ <;> simp [kn, u, ux, uy, h]
  · refine ⟨2, Prod.ext ?_ ?_⟩ <;> simp [kn, u, ux, uy, h]

/-- **`K'` cannot be jumped over.** -/
theorem left_step {v v' : ℤ × ℤ} (n : Nb v v') (h : LeftK x v) (v0 : v.2 ≤ 0) (v0' : v'.2 ≤ 0) : LeftK x v' ∨ ∃ j : ℕ, v' = kn x j := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, v.2 = -(j : ℤ) := ⟨(-v.2).toNat, by omega⟩
  obtain ⟨i, hi⟩ : ∃ i : ℕ, v'.2 = -(i : ℤ) := ⟨(-v'.2).toNat, by omega⟩
  have a := h j hj
  have le : v'.1 ≤ x i := by
    rcases nb_cases n with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain rfl : i = j := by omega
      omega
    · obtain rfl : j = i + 1 := by omega
      have := k.step i; omega
    · obtain rfl : j = i + 1 := by omega
      have := k.step i; omega
    · obtain rfl : i = j := by omega
      omega
    · obtain rfl : i = j + 1 := by omega
      have := k.step j; omega
    · obtain rfl : i = j + 1 := by omega
      have := k.step j; omega
  rcases le.lt_or_eq with c | c
  · refine Or.inl fun i' hi' => ?_
    obtain rfl : i' = i := by omega
    exact c
  · exact Or.inr ⟨i, Prod.ext c hi⟩

/-- a node far to the left of the vertical line is on the left of `K'` -/
theorem left_of {v : ℤ × ℤ} (h : w < -2 * v.1 - v.2) : LeftK x v := fun j hj => by
  have := (k.mid j).2; omega

/-- **Step (f)**: `(X, -T)` is the end of the plan on the target line.  If it lies nine steps farther to the right than the node of `K'` nine rows higher, a node of the last ray on the left of `K'` is at least ten steps above the target line. -/
theorem ten {T m : ℕ} (hT : 9 ≤ T) {X : ℤ} (h : x (T - 9) + 9 ≤ X) (l : LeftK x (X - m, -(T : ℤ) + m)) : 10 ≤ m := by
  by_contra c
  have a := l (T - m) (by change -(T : ℤ) + m = _; rw [Nat.cast_sub (by omega)]; ring)
  have b := (k.lip (T - 9) (9 - m)).2
  rw [show T - 9 + (9 - m) = T - m by omega, Nat.cast_sub (by omega)] at b
  change X - m < _ at a
  push_cast at b
  omega

/-- where the last ray, of direction `5` from `v` on, has reached or passed `K'` -/
theorem meets {v : ℤ × ℤ} {j m : ℕ} (hj : v.2 = -(j : ℤ)) (hm : -2 * v.1 - v.2 + w ≤ m) : x (j + m) ≤ v.1 + m := by
  have := (k.mid (j + m)).1
  push_cast at this
  omega

theorem small (j i : ℕ) (hi : i ≤ j) (d : ℤ) : advance d (kn x i) ≤ j := by
  have a := k.lip 0 i
  rw [k.zero, Nat.zero_add] at a
  have := nb_cases (⟨d, rfl⟩ : Nb (0, 0) ((0, 0) + u d))
  unfold advance adv kn
  split_ifs <;> simp only <;> omega

end KLine

/-- **Step (d): the closed path.**  `p 0, ..., p m` is the whole arm, from the node `A = kn x a` of `K'` to the node `B = kn x b`, both below `e_0`; every node lies in the sector of its tag.  With the piece of `K'` between `B` and `A` there is a closed lattice path `q`: its nodes are the
nodes of the arm and nodes of `K'` between `A` and `B`, its winding number round `e_0` is `1`, and every lattice path from `e_0` to a point farther away than `n` meets it. -/
theorem close_loop {x : ℕ → ℤ} {w : ℤ} (k : KLine x w) {n : ℝ} {p : ℕ → ℤ × ℤ} {τ : ℕ → ℕ} {m a b : ℕ} (st : ∀ i, i < m → Nb (p i) (p (i + 1))) (sz : ∀ i, i ≤ m → ∀ j, av j (p i) ≤ n)
    (sec : ∀ i, i ≤ m → InSec (τ i) (p i)) (mono : ∀ i, i < m → τ i ≤ τ (i + 1)) (jump : ∀ i, i < m → τ i ≤ 1 → τ (i + 1) ≤ 4) (t0 : τ 0 = 0) (tm : 2 ≤ τ m)
    (pa : p 0 = kn x a) (pb : p m = kn x b) (a1 : 1 ≤ a) (b1 : 1 ≤ b) :
    ∃ (M : ℕ) (q : ℕ → ℤ × ℤ), m ≤ M ∧ (∀ i, i ≤ m → q i = p i) ∧ (∀ i, m ≤ i → i ≤ M → ∃ j, min a b ≤ j ∧ j ≤ max a b ∧ q i = kn x j) ∧ (∀ i, i < M → Nb (q i) (q (i + 1))) ∧ q M = q 0 ∧ wind (0, 0) q M = 1 ∧ (∀ i, i ≤ M → q i ≠ (0, 0)) ∧ (∀ i, i ≤ M → ∀ j, av j (q i) ≤ n) ∧
      ∀ (l : ℕ) (r : ℕ → ℤ × ℤ), r 0 = (0, 0) → (∀ i, i < l → Nb (r i) (r (i + 1))) → (∃ j, n < av j (r l)) → ∃ i, i ≤ l ∧ ∃ i', i' ≤ M ∧ q i' = r i := by
  classical
  -- the rows of the piece of `K'`
  obtain ⟨m₂, R, R0, Rm, Rs, Rb⟩ : ∃ (m₂ : ℕ) (R : ℕ → ℕ), R 0 = b ∧ R m₂ = a ∧ (∀ i, i < m₂ → R (i + 1) = R i + 1 ∨ R i = R (i + 1) + 1) ∧ ∀ i, i ≤ m₂ → min a b ≤ R i ∧ R i ≤ max a b := by
    rcases Nat.le_total b a with c | c
    · exact ⟨a - b, fun i => b + i, rfl, by show b + (a - b) = a; omega, fun i _ => Or.inl rfl, fun i hi => by show min a b ≤ b + i ∧ b + i ≤ max a b; omega⟩
    · exact ⟨b - a, fun i => b - i, rfl, by show b - (b - a) = a; omega, fun i hi => Or.inr (by show b - i = b - (i + 1) + 1; omega), fun i hi => by show min a b ≤ b - i ∧ b - i ≤ max a b; omega⟩
  let q : ℕ → ℤ × ℤ := fun i => if i ≤ m then p i else kn x (R (i - m))
  have q1 : ∀ i, i ≤ m → q i = p i := fun i hi => if_pos hi
  have q2 : ∀ i, m ≤ i → q i = kn x (R (i - m)) := fun i hi => by
    rcases hi.lt_or_eq with c | rfl
    · exact if_neg (by omega)
    · rw [q1 _ le_rfl, Nat.sub_self, R0, pb]
  have qs : ∀ i, i < m + m₂ → Nb (q i) (q (i + 1)) := fun i hi => by
    rcases Nat.lt_or_ge i m with c | c
    · rw [q1 i (by omega), q1 (i + 1) (by omega)]; exact st i c
    · rw [q2 i c, q2 (i + 1) (by omega), show i + 1 - m = i - m + 1 by omega]
      rcases Rs (i - m) (by omega) with e | e
      · rw [e]; exact k.down _
      · rw [e]; exact k.up _
  have qc : q (m + m₂) = q 0 := by rw [q2 _ (by omega), q1 0 (Nat.zero_le _), Nat.add_sub_cancel_left, Rm, pa]
  have low : ∀ i, m ≤ i → i ≤ m + m₂ → (q i).2 ≤ -1 := fun i h1 h2 => by
    have := Rb (i - m) (by omega)
    rw [q2 i h1]; change -((R (i - m) : ℕ) : ℤ) ≤ -1; omega
  have szq : ∀ i, i ≤ m + m₂ → ∀ j, av j (q i) ≤ n := fun i hi j => by
    rcases Nat.le_total i m with c | c
    · rw [q1 i c]; exact sz i c j
    · have r := Rb (i - m) (by omega)
      have na : ((a : ℕ) : ℝ) ≤ n := by
        have := sz 0 (Nat.zero_le _) 5
        rw [pa] at this
        have e : advance 5 (kn x a) = a := by simp [advance, adv, kn]
        unfold av at this; rw [e] at this; exact_mod_cast this
      have nb : ((b : ℕ) : ℝ) ≤ n := by
        have := sz m le_rfl 5
        rw [pb] at this
        have e : advance 5 (kn x b) = b := by simp [advance, adv, kn]
        unfold av at this; rw [e] at this; exact_mod_cast this
      have s := k.small (max a b) (R (i - m)) r.2 j
      have s' : av j (q i) ≤ ((max a b : ℕ) : ℝ) := by rw [q2 i c]; unfold av; exact_mod_cast s
      refine s'.trans ?_
      rcases Nat.le_total a b with d | d
      · rw [max_eq_right d]; exact nb
      · rw [max_eq_left d]; exact na
  obtain ⟨w1, sep⟩ := round_separates (n := n) (p := q) (τ := τ) (m₁ := m) (m₂ := m₂) qs qc szq (fun i hi => by rw [q1 i hi]; exact sec i hi) mono jump t0 tm low
  refine ⟨m + m₂, q, by omega, q1, fun i h1 h2 => ⟨R (i - m), (Rb _ (by omega)).1, (Rb _ (by omega)).2, q2 i h1⟩, qs, qc, w1, fun i hi e => ?_, szq, sep⟩
  rcases Nat.le_total i m with c | c
  · have := insec_xy (sec i c)
    rw [← q1 i c, e] at this
    simp only at this
    omega
  · have := low i c hi
    rw [e] at this
    simp only at this
    omega

end KagomeFront
