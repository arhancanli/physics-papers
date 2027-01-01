/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.SideInv
import KagomeFront.SidePot

/-! # The points on the left, with the memory counted

`PtLeft` was too narrow for the raise to 4: a point that hangs on the right side in a row above 0 with `x ≤ -1` and `x + y ≥ -2` is neither `PtLeft` nor `NoCurve` when the chain runs back in an S-curve.
`PtLeftM` adds these points.  The half-row on their left misses `K'` (row above 0), and it crosses the memory `0` times in all.  The memory does not change in the phases 4 to 6, so neither does this case. -/

namespace KagomeFront

open Finset

/-- a fine point on the left: left of `K'` below row 0, and left of the line `x + y = -1` from there on upwards; the half-row on its left meets neither `K'` nor the memory -/
def PtLeft (x : ℕ → ℤ) (y : ℤ × ℤ) : Prop := LeftY x y ∨ -3 < y.2 ∧ y.1 + y.2 ≤ -3

/-- `y` is on no edge of the memory, and the half-row on its left crosses the memory `0` times in all -/
def MemFree (A : Past) (y : ℤ × ℤ) : Prop := (∀ i, i < A.e → ∀ r : ℤ, 0 ≤ r → r ≤ 3 → third (A.p i) (A.p (i + 1)) r ≠ y) ∧ ∑ i ∈ range A.e, eg y (A.p i) (A.p (i + 1)) = 0

/-- on the left, or above row 0 with `x ≤ -1` and free of the memory -/
def PtLeftM (A : Past) (x : ℕ → ℤ) (y : ℤ × ℤ) : Prop := PtLeft x y ∨ 0 < y.2 ∧ y.1 ≤ -1 ∧ MemFree A y

theorem PtLeft.memo {x : ℕ → ℤ} {y : ℤ × ℤ} (h : PtLeft x y) (A : Past) : PtLeftM A x y := Or.inl h

/-- only the nodes of the memory count -/
theorem PtLeftM.congr {A A' : Past} {x : ℕ → ℤ} {y : ℤ × ℤ} (h : PtLeftM A x y) (e : A'.e = A.e) (p : ∀ i, i ≤ A.e → A'.p i = A.p i) : PtLeftM A' x y := by
  rcases h with h | ⟨h1, h2, h3, h4⟩
  · exact Or.inl h
  · refine Or.inr ⟨h1, h2, fun i hi r r0 r3 => ?_, ?_⟩
    · rw [e] at hi; rw [p i hi.le, p (i + 1) hi]; exact h3 i hi r r0 r3
    · rw [e, ← h4]
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.1 hi
      rw [p i hi.le, p (i + 1) hi]

end KagomeFront

#print axioms KagomeFront.PtLeftM.congr
