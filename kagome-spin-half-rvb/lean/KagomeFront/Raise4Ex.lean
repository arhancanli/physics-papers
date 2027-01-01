/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Raise4Pair
import KagomeFront.RaiseDef

/-! # An example for the raise 3 to 4: two explicit boards

The old chain is an S-curve: it has THREE nodes on the column `x = 0`, `(0,8)`, `(0,5)`, `(0,2)`, and enters `x < 0` twice; the cut is at the last one.  `pair4_ex`: the whole list `Pair4` holds for the two boards (34 and 43 nodes), so the premises of `Col4`, `Pair4.geoQ` are not empty, and in the case that the old proof left out.
This is an example of BOARDS, not of a state of the law: there `n ≥ 2^25`, and such a state is not built here.  `decide +kernel`: evaluation in the kernel, no further axiom. -/

set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2000

namespace KagomeFront

open Win Pic Cost

/-- the old board: base path up to `(3,-1)`, chain up, left, down, back to the right, down, left -/
def exBP : List (ℤ × ℤ) := [(5, -3), (4, -2), (3, -1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (2, 8), (1, 8), (0, 8), (-1, 8), (-2, 8), (-2, 7), (-1, 6), (0, 5), (1, 4), (1, 3), (1, 2), (0, 2), (-1, 2), (-2, 2), (-3, 2), (-4, 2), (-5, 2), (-6, 2), (-7, 2), (-8, 2), (-9, 2), (-10, 2)]
def exBD : List ℤ := [2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 4, 5, 5, 5, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]

def exB : Board where
  g := 3
  n := 33
  a := 2
  o := 26
  Γ :=
    { p := fun i => exBP.getD i (0, 0)
      D := fun i => exBD.getD i 0
      step := by decide +kernel
      simple := fun i j h h' => (by decide +kernel : ∀ j, j < 34 → ∀ i, i < j → exBP.getD i (0, 0) ≠ exBP.getD j (0, 0)) j (by omega) i h
      turn := fun i h => (by decide +kernel : ∀ i, i < 32 → -2 ≤ exBD.getD (i + 1) 0 - exBD.getD i 0 ∧ exBD.getD (i + 1) 0 - exBD.getD i 0 ≤ 2) i (by omega) }
  a_pos := by norm_num
  a_le := by norm_num
  o_lt := by norm_num
  right := fun k h h' => (by decide +kernel : ∀ k, k < 32 → 26 ≤ k → exBD.getD (k + 1) 0 = exBD.getD k 0 ∨ exBD.getD (k + 1) 0 = exBD.getD k 0 - 1) k (by omega) h
  last := fun k h => by obtain rfl : k = 32 := by omega
                        decide
  target := by decide +kernel
  base := fun i h => (by decide +kernel : ∀ i, i < 34 → advance 3 (exBP.getD 0 (0, 0)) ≤ advance 3 (exBP.getD i (0, 0))) i (by omega)
  slit := fun i h => (by decide +kernel : ∀ i, i < 3 → advance 3 (exBP.getD i (0, 0)) ≤ advance 3 (exBP.getD 2 (0, 0))) i (by omega)

theorem exB_fine : exB.Fine where
  a_lt := by decide
  deep := fun i h h' => (by decide +kernel : ∀ i, i < 34 → 2 ≤ i → advance 3 (exB.Γ.p 0) + 1 ≤ advance 3 (exB.Γ.p i)) i (Nat.lt_succ_of_le h') h
  far := (by decide +kernel : ∀ i, i < 26 → advance 3 (exB.Γ.p i) + 8 ≤ advance 3 (exB.Γ.p 33))
  turns := fun k h h' => (by decide +kernel : ∀ k, k < 26 → 2 ≤ k → exB.Γ.D (k + 1) = exB.Γ.D k ∨ exB.Γ.D (k + 1) = exB.Γ.D k - 1 ∨ exB.Γ.D (k + 1) = exB.Γ.D k + 1 ∨ exB.Γ.D (k + 1) = exB.Γ.D k + 2) k h' h
  two := fun k h h' => (by decide +kernel : ∀ k, k < 31 → 2 ≤ k → exB.Γ.D (k + 1) = exB.Γ.D k - 1 → exB.Γ.D (k + 2) ≠ exB.Γ.D (k + 1) - 1) k (by have h' : k + 2 < 33 := h'; omega) h
  ends_ := fun k h h' ne i hi => (by decide +kernel : ∀ k, k < 32 → 2 ≤ k → exB.Γ.D (k + 1) ≠ exB.Γ.D k → ∀ i, i < 34 → exB.Γ.p i ≠ exB.Γ.p (k + 1) + u (exB.Γ.D k)) k (by have h' : k + 1 < 33 := h'; omega) h ne i (Nat.lt_succ_of_le hi)
  ends_ne := fun k k' h h' h'' ne ne' => (by decide +kernel : ∀ k', k' < 32 → ∀ k, k < k' → (2 ≤ k ∧ exB.Γ.D (k + 1) ≠ exB.Γ.D k ∧ exB.Γ.D (k' + 1) ≠ exB.Γ.D k') → exB.Γ.p (k + 1) + u (exB.Γ.D k) ≠ exB.Γ.p (k' + 1) + u (exB.Γ.D k')) k' (by have h'' : k' + 1 < 33 := h''; omega) k h' ⟨h, ne, ne'⟩

/-- the new board: the column from `(0,16)` down to `(0,2)`, two edges of the chain, the new plan down -/
def exTP : List (ℤ × ℤ) := [(0, 16), (0, 15), (0, 14), (0, 13), (0, 12), (0, 11), (0, 10), (0, 9), (0, 8), (0, 7), (0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (-1, 2), (-2, 2), (-2, 1), (-2, 0), (-2, -1), (-2, -2), (-2, -3), (-2, -4), (-2, -5), (-2, -6), (-2, -7), (-2, -8), (-2, -9), (-2, -10), (-2, -11), (-2, -12), (-2, -13), (-2, -14), (-2, -15), (-2, -16), (-2, -17), (-2, -18), (-2, -19), (-2, -20), (-2, -21), (-2, -22), (-2, -23), (-2, -24)]
def exTD : List ℤ := [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]

def exT : Board where
  g := 4
  n := 42
  a := 14
  o := 16
  Γ :=
    { p := fun i => exTP.getD i (0, 0)
      D := fun i => exTD.getD i 0
      step := by decide +kernel
      simple := fun i j h h' => (by decide +kernel : ∀ j, j < 43 → ∀ i, i < j → exTP.getD i (0, 0) ≠ exTP.getD j (0, 0)) j (by omega) i h
      turn := fun i h => (by decide +kernel : ∀ i, i < 41 → -2 ≤ exTD.getD (i + 1) 0 - exTD.getD i 0 ∧ exTD.getD (i + 1) 0 - exTD.getD i 0 ≤ 2) i (by omega) }
  a_pos := by norm_num
  a_le := by norm_num
  o_lt := by norm_num
  right := fun k h h' => (by decide +kernel : ∀ k, k < 41 → 16 ≤ k → exTD.getD (k + 1) 0 = exTD.getD k 0 ∨ exTD.getD (k + 1) 0 = exTD.getD k 0 - 1) k (by omega) h
  last := fun k h => by obtain rfl : k = 41 := by omega
                        decide
  target := by decide +kernel
  base := fun i h => (by decide +kernel : ∀ i, i < 43 → advance 4 (exTP.getD 0 (0, 0)) ≤ advance 4 (exTP.getD i (0, 0))) i (by omega)
  slit := fun i h => (by decide +kernel : ∀ i, i < 15 → advance 4 (exTP.getD i (0, 0)) ≤ advance 4 (exTP.getD 14 (0, 0))) i (by omega)

theorem exT_fine : exT.Fine where
  a_lt := by decide
  deep := fun i h h' => (by decide +kernel : ∀ i, i < 43 → 14 ≤ i → advance 4 (exT.Γ.p 0) + 1 ≤ advance 4 (exT.Γ.p i)) i (Nat.lt_succ_of_le h') h
  far := (by decide +kernel : ∀ i, i < 16 → advance 4 (exT.Γ.p i) + 8 ≤ advance 4 (exT.Γ.p 42))
  turns := fun k h h' => (by decide +kernel : ∀ k, k < 16 → 14 ≤ k → exT.Γ.D (k + 1) = exT.Γ.D k ∨ exT.Γ.D (k + 1) = exT.Γ.D k - 1 ∨ exT.Γ.D (k + 1) = exT.Γ.D k + 1 ∨ exT.Γ.D (k + 1) = exT.Γ.D k + 2) k h' h
  two := fun k h h' => (by decide +kernel : ∀ k, k < 40 → 14 ≤ k → exT.Γ.D (k + 1) = exT.Γ.D k - 1 → exT.Γ.D (k + 2) ≠ exT.Γ.D (k + 1) - 1) k (by have h' : k + 2 < 42 := h'; omega) h
  ends_ := fun k h h' ne i hi => (by decide +kernel : ∀ k, k < 41 → 14 ≤ k → exT.Γ.D (k + 1) ≠ exT.Γ.D k → ∀ i, i < 43 → exT.Γ.p i ≠ exT.Γ.p (k + 1) + u (exT.Γ.D k)) k (by have h' : k + 1 < 42 := h'; omega) h ne i (Nat.lt_succ_of_le hi)
  ends_ne := fun k k' h h' h'' ne ne' => (by decide +kernel : ∀ k', k' < 41 → ∀ k, k < k' → (14 ≤ k ∧ exT.Γ.D (k + 1) ≠ exT.Γ.D k ∧ exT.Γ.D (k' + 1) ≠ exT.Γ.D k') → exT.Γ.p (k + 1) + u (exT.Γ.D k) ≠ exT.Γ.p (k' + 1) + u (exT.Γ.D k')) k' (by have h'' : k' + 1 < 42 := h''; omega) k h' ⟨h, ne, ne'⟩

theorem ex_half : Half4 12 exB exT 23 25 25 where
  g3 := rfl
  F := exB_fine
  Ft := exT_fine
  ab := by decide
  af := by decide
  fo := by decide
  oo := by decide
  fz := le_rfl
  zn := by decide
  fzo := fun h => absurd h (lt_irrefl _)
  zg := fun k h h' => (by decide +kernel : ∀ k, k < 33 → 25 ≤ k → exB.Γ.D k = 3) k h' h
  lo := by decide +kernel
  hi := by decide +kernel
  corner := fun h => absurd h (lt_irrefl _)
  atF := fun h => absurd h (by decide)
  x0 := by decide +kernel
  y1 := by decide +kernel
  west := fun i h h' => (by decide +kernel : ∀ i, i < 34 → 23 < i → (exB.Γ.p i).1 ≤ -1) i (Nat.lt_succ_of_le h') h
  foot := fun i h => (by decide +kernel : ∀ i, i < 3 → 2 ≤ (exB.Γ.p i).1) i (Nat.lt_succ_of_le h)
  up := fun i h h' => (by decide +kernel : ∀ i, i < 26 → 2 ≤ i → (exB.Γ.p i).1 ≤ 0 ∨ (exB.Γ.p (i + 1)).1 ≤ 0 → 2 ≤ exB.Γ.D i) i h' h
  dir := by decide +kernel
  side := fun s h j h' => (by decide +kernel : ∀ s, s < 3 → ∀ j, j < 25 → exB.Γ.p j ≠ exB.Γ.p (25 + s) + u (3 + 1)) s (Nat.lt_succ_of_le h) j h'
  gt := rfl
  o := rfl
  Zn := by decide
  long := by decide
  p := fun j h => (by decide +kernel : ∀ j, j < 3 → exT.Γ.p (14 + j) = exB.Γ.p (23 + j)) j (Nat.lt_succ_of_le h)
  D := fun j h => (by decide +kernel : ∀ j, j < 2 → exT.Γ.D (14 + j) = exB.Γ.D (23 + j)) j h
  q := fun i h => (by decide +kernel : ∀ i, i < 15 → exT.Γ.p i = ((0 : ℤ), (exB.Γ.p 23).2 + (((14 : ℕ) : ℤ) - (i : ℤ)))) i (Nat.lt_succ_of_le h)
  Dt := fun i h => (by decide +kernel : ∀ i, i < 14 → exT.Γ.D i = 4) i h
  strip := fun v b => by
    have h1 := b.ge 4; have h2 := b 4
    have a0 : advance 4 (exT.Γ.p 0) = -16 := by decide +kernel
    have a1 : advance 4 (exT.Γ.p 42) = 26 := by decide +kernel
    change advance 4 (exT.Γ.p 0) ≤ advance 4 v ∧ advance 4 v ≤ advance 4 (exT.Γ.p 42)
    omega
  tall := by decide
  size := fun i h h' j => by
    have a := (by decide +kernel : ∀ i, i < 27 → 2 ≤ i → |(exB.Γ.p i).1| + |(exB.Γ.p i).2| ≤ 11) i (Nat.lt_succ_of_le h') h
    have b := advance_abs j (exB.Γ.p i); omega

/-- **the list holds for an S-curve with three nodes on the column** -/
theorem pair4_ex : Pair4 12 exB exT 23 25 25 0 where
  m := ⟨ex_half, Or.inr ⟨rfl, fun _ => by decide +kernel⟩, by decide +kernel, fun i h h' => (by decide +kernel : ∀ i, i < 26 → 1 ≤ i → exT.Γ.D (16 + i) = 3 + 1) i (by have h' : 14 + (25 - 23) + i < 42 := h'; omega) h⟩
  newo := fun i h h' j hj => (by decide +kernel : ∀ i, i < 27 → 1 ≤ i → ∀ j, j < 23 → exB.Γ.p j ≠ exT.Γ.p (16 + i)) i (by have h' : 14 + (25 - 23) + i ≤ 42 := h'; omega) h j hj
  tips := fun k h h' ne i i1 i2 => (by decide +kernel : ∀ k, k < 22 → (2 ≤ k ∧ exB.Γ.D (k + 1) ≠ exB.Γ.D k) → ∀ i, i < 27 → 1 ≤ i → exT.Γ.p (16 + i) ≠ exB.Γ.p (k + 1) + u (exB.Γ.D k)) k (by omega) ⟨h, ne⟩ i (by have i2 : 14 + (25 - 23) + i ≤ 42 := i2; omega) i1

/-- three nodes on the column; the corner `(-2,8)` of the first, erased arc is right of the new board; the node `(0,1)` below the cut is not right of the old one -/
theorem ex_arcs : (exB.Γ.p 14).1 = 0 ∧ (exB.Γ.p 19).1 = 0 ∧ (exB.Γ.p 23).1 = 0 ∧ exT.Right (exB.Γ.p 16) ∧ ¬ exB.Right ((0 : ℤ), (exB.Γ.p 23).2 - 1 - ((0 : ℕ) : ℤ)) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, pair4_ex.col4.erased 16 (by decide) (by decide) (by decide +kernel), pair4_ex.col4.not_below 0⟩

end KagomeFront

#print axioms KagomeFront.pair4_ex
#print axioms KagomeFront.ex_arcs
