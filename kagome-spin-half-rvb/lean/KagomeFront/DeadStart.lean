/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.BackFront
import KagomeFront.GeoTest

/-! # Emptiness test: a plan that starts at a DEAD node and satisfies `Bk.Full`

 chain `(-7,-3), …, (1,-3)`, left corner by 120 degrees, `(0,-2), (0,-1), (0,0)`; lost: the first step of the edge from `(0,0)` in the direction 0 (class `T = 1, N = 0`).  The new plan starts at the dead node
`(0,-1)` inside a ray of the chain, by 60 degrees.  **`exStart_full : Bk.Full …`** with the flag `back`, and `exStart_dead`. -/

namespace KagomeFront

def dsP (i : ℕ) : ℤ × ℤ := if i ≤ 8 then ((i : ℤ) - 7, -3) else if i ≤ 11 then (0, (i : ℤ) - 11) else ((i : ℤ) - 11, 0)
def dsD (i : ℕ) : ℤ := if i < 8 then 0 else if i = 8 then 2 else if i < 11 then 1 else 0
def dsQ (i : ℕ) : ℤ × ℤ := if i ≤ 10 then dsP i else if i ≤ 14 then (-1, (i : ℤ) - 11) else ((i : ℤ) - 15, 3)
def dsE (i : ℕ) : ℤ := if i < 10 then dsD i else if i = 10 then 2 else if i < 14 then 1 else 0

/-- the old path; front: node 11 -/
def dsOld : Walk 19 where
  p := dsP
  D := dsD
  step := by intro i hi; interval_cases i <;> decide
  simple := by
    intro i j h1 h2 e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    unfold dsP at e1 e2
    split_ifs at e1 e2 <;> (try dsimp only at e1 e2) <;> omega
  turn := by intro i hi; have : i < 18 := by omega
             interval_cases i <;> decide

/-- the new path; it leaves the old one at node 10 -/
def dsNew : Walk 23 where
  p := dsQ
  D := dsE
  step := by intro i hi; interval_cases i <;> decide
  simple := by
    intro i j h1 h2 e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    unfold dsQ dsP at e1 e2
    split_ifs at e1 e2 <;> (try dsimp only at e1 e2) <;> omega
  turn := by intro i hi; have : i < 22 := by omega
             interval_cases i <;> decide

def dsDead (q : ℤ × ℤ) : Prop := Pic.dead 0 0 q = true

/-- the right side of the old path -/
def DsR (q : ℤ × ℤ) : Prop := q.2 ≤ -4 ∨ (q.2 = -3 ∧ 2 ≤ q.1) ∨ ((q.2 = -2 ∨ q.2 = -1) ∧ 1 ≤ q.1)

instance : DecidablePred DsR := fun q => by unfold DsR; infer_instance

theorem ds_first : ∀ z : ℕ, z < 12 → 1 ≤ z → ∀ c : ℕ, c < 4 → dsD (z - 1) - 2 + (c : ℤ) < dsD z → DsR (dsP z + u (dsD (z - 1) - 2 + (c : ℤ))) := by decide

theorem ds_right {z : ℕ} (z1 : 1 ≤ z) (z2 : z ≤ 11) {q : ℤ × ℤ} (h : OnRight dsOld 0 z q) : DsR q := by
  obtain ⟨m, W, F⟩ := h
  have zm := F.lt
  have key : ∀ k, z + 1 + k ≤ m → DsR (W.p (z + 1 + k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have s := W.step z zm
      have r : W.D z < dsD z := F.right
      have t := W.turn (z - 1) (by omega)
      rw [show z - 1 + 1 = z by omega, F.same_D (z - 1) (by omega)] at t
      have t1 : -2 ≤ W.D z - dsD (z - 1) := t.1
      have b : dsD z ≤ dsD (z - 1) + 2 := by interval_cases z <;> decide
      have f := ds_first z (by omega) z1 (W.D z - dsD (z - 1) + 2).toNat (by omega) (by omega)
      rw [show dsD (z - 1) - 2 + (((W.D z - dsD (z - 1) + 2).toNat : ℕ) : ℤ) = W.D z by omega] at f
      rw [Nat.add_zero, s, F.same_p z le_rfl]
      exact f
    | succ k ih =>
      intro hk
      have i0 := ih (by omega)
      have s := W.step (z + 1 + k) (by omega)
      have s1 : (W.p (z + 1 + k + 1)).1 = (W.p (z + 1 + k)).1 + ux (W.D (z + 1 + k)) := congrArg Prod.fst s
      have s2 : (W.p (z + 1 + k + 1)).2 = (W.p (z + 1 + k)).2 + uy (W.D (z + 1 + k)) := congrArg Prod.snd s
      have lo := F.low (z + 1 + k + 1) (by omega)
      have hi := F.high (z + 1 + k + 1) (by omega)
      change advance 0 _ ≤ advance 0 _ at lo
      change advance 0 _ ≤ advance 0 _ at hi
      rw [(adv_xy _).1, (adv_xy _).1] at lo hi
      have lo : (-7 : ℤ) ≤ (W.p (z + 1 + k + 1)).1 := lo
      have hi : (W.p (z + 1 + k + 1)).1 ≤ (8 : ℤ) := hi
      have off : ∀ j, j ≤ 19 → dsP j ≠ W.p (z + 1 + k + 1) := F.off (z + 1 + k + 1) (by omega) (by omega)
      rw [show z + 1 + (k + 1) = z + 1 + k + 1 by omega]
      generalize W.p (z + 1 + k + 1) = v at *
      generalize W.p (z + 1 + k) = v' at *
      obtain ⟨x, y⟩ := v
      dsimp only at s1 s2 lo hi
      have f1 : ¬ (y = -3 ∧ x ≤ 1) := fun ⟨a, b⟩ => off (x + 7).toNat (by omega) (by unfold dsP; rw [if_pos (by omega)]; exact Prod.ext (by dsimp only; omega) a.symm)
      have f2 : ¬ (x = 0 ∧ y = -2) := fun ⟨a, b⟩ => off 9 (by omega) (by rw [a, b]; decide)
      have f3 : ¬ (x = 0 ∧ y = -1) := fun ⟨a, b⟩ => off 10 (by omega) (by rw [a, b]; decide)
      have f4 : ¬ (y = 0 ∧ 0 ≤ x) := fun ⟨a, b⟩ => by
        rcases b.lt_or_eq with b | b
        · exact off (x + 11).toNat (by omega) (by unfold dsP; rw [if_neg (by omega), if_neg (by omega)]; exact Prod.ext (by dsimp only; omega) a.symm)
        · exact off 11 (by omega) (by rw [← b, a]; decide)
      unfold DsR at i0 ⊢
      dsimp only
      rcases u_cases (W.D (z + 1 + k)) with c | c | c | c | c | c <;> omega
  have := key (m - z - 1) (by omega)
  rwa [show z + 1 + (m - z - 1) = m by omega, F.ends] at this

theorem ds_free : ∀ j < 24, 10 < j → Pic.dead 0 0 (dsQ j) = false ∧ 0 ≤ (dsQ j).2 := by decide

/-- **a dead start satisfies `Bk.Full`** -/
theorem exStart_full : Bk.Full dsOld 0 1 11 dsDead 0 dsNew 10 where
  a_lt := by norm_num
  y_le := by norm_num
  lt := by norm_num
  same_p := by intro i hi; interval_cases i <;> decide
  same_D := by intro i hi; interval_cases i <;> decide
  left := by decide
  off := by
    intro i j h1 h2 h3 e
    have e : dsP i = dsQ j := e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    unfold dsQ dsP at e1 e2
    split_ifs at e1 e2 <;> (try dsimp only at e1 e2) <;> omega
  right := by intro k h1 h2; have : k < 22 := by omega
              interval_cases k <;> decide
  last := by intro k h; obtain rfl : k = 22 := by omega
             decide
  high := by intro i hi; interval_cases i <;> decide
  goal := by decide
  short := by decide
  side := by decide
  alive := by
    intro j j1 j2 h
    obtain ⟨d, y0⟩ := ds_free j (by omega) j1
    rcases h.split with h | ⟨z, z1, z2, h⟩
    · have h : Pic.dead 0 0 (dsQ j) = true := h
      rw [d] at h
      exact absurd h (by decide)
    · have r : DsR (dsQ j) := ds_right z1 z2 h
      unfold DsR at r; omega
  rim := fun h => absurd h (by norm_num)
  stub := by intro k h1 h2 h3 j h4 h5; have : k < 11 := by omega
             interval_cases k <;> first | exact absurd h3 (by decide) | (interval_cases j <;> decide)
  own := fun _ h => absurd h (by decide)
  back := fun _ _ _ _ _ => by decide

/-- the start is a dead node inside a ray of the chain -/
theorem exStart_dead : dsDead (dsOld.p 10) ∧ dsOld.D 10 = dsOld.D (10 - 1) := by unfold dsDead; decide

end KagomeFront

#print axioms KagomeFront.exStart_full
#print axioms KagomeFront.exStart_dead
