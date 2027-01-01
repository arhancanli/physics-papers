/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.SpinHyp

/-! # When does a state look like a given window?  The condition of `Looks` was too strong

`Looks`, `LooksWide` (Certificate, Ears) ask that NO other cut step lies between two triangles of the PATCH.  At a left corner the older line goes on and older rays leave the same node: these steps are cut, lie in the patch, and no window sees them.
**`not_looks`**: with cut steps at 240 and 300 degrees at the node no number `k` fits, for the first step of every ray after a left corner of 120 degrees with the edge at 60 degrees cut (`W_0` of the text), and after one of 60 degrees at which an older ray left.
**`SameWin`**: the right condition: no other cut step at a triangle of the WINDOW.  `SameWin.win`: then the window is the same.  `model_three`: Lemma 5.1 with this condition. -/

namespace KagomeFront

open Win

theorem not_looks {z : Cell} (h4 : ((0, -1), 1) ∈ z.M) (h5 : ((1, -1), 2) ∈ z.M) (k : ℕ) : ¬ Looks k z ((0, 0), 0) := by
  rintro ⟨k7, mir, -, h⟩
  have a : (((0, -1), 1) : Win.Step) ∈ std k mir (0, 0) 0 := h _ h4 ⟨((0, -1), true), ((0, -1), false), by decide, by unfold Near; decide, by unfold Near; decide, by decide, by decide⟩
  have b : (((1, -1), 2) : Win.Step) ∈ std k mir (0, 0) 0 := h _ h5 ⟨((0, -1), true), ((1, -1), false), by decide, by unfold Near; decide, by unfold Near; decide, by decide, by decide⟩
  have key : ∀ k, k < 7 → ∀ mir, ¬ ((((0, -1), 1) : Win.Step) ∈ std k mir (0, 0) 0 ∧ (((1, -1), 2) : Win.Step) ∈ std k mir (0, 0) 0) := by decide
  exact key k k7 mir ⟨a, b⟩

/-- the cut steps of `z` at the triangles of the window of `w` are those of the list `C` -/
def SameWin (C : List Win.Step) (z : Cell) (w : Try) : Prop := (∀ s ∈ C, s ∈ z.M) ∧
  ∀ T T' s, InWin {s | s ∈ C} w.1 w.2 T → s ∈ sides T → T' ≠ T → s ∈ sides T' → Near w.1 w.2 T' → s ∈ z.M → s ∈ C

variable {C : List Win.Step} {z : Cell} {w : Try}

/-- **the window is that of the list** -/
theorem SameWin.win (h : SameWin C z w) : z.win w = {T | InWin {s | s ∈ C} w.1 w.2 T} := by
  ext T
  constructor
  · intro k
    exact InWin.mono (M := {s | s ∈ C}) (M' := z.M) h.1 k
  · intro k
    change InWin {s | s ∈ C} w.1 w.2 T at k
    change InWin z.M w.1 w.2 T
    induction k with
    | seed T a b => exact .seed T a b
    | pass T T' s k a b c e ih =>
      by_cases t : T' = T
      · rw [t]; exact ih
      · exact .pass T T' s ih a (fun m => b (h.2 T T' s k a t c e m)) c e

theorem SameWin.of_patch (a : ∀ s ∈ C, s ∈ z.M) (b : ∀ s ∈ z.M, (∃ T T', T ≠ T' ∧ Near w.1 w.2 T ∧ Near w.1 w.2 T' ∧ s ∈ sides T ∧ s ∈ sides T') → s ∈ C) : SameWin C z w :=
  ⟨a, fun T T' s k s1 ne s2 n m => b s m ⟨T, T', ne.symm, k.near, n, s1, s2⟩⟩

/-- `Looks` with the right condition -/
def LooksW (k : ℕ) (z : Cell) (w : Try) : Prop := k < 7 ∧ ∃ mir, SameWin (std k mir w.1 w.2) z w
/-- `LooksWide` with the right condition -/
def LooksWideW (A B : List ℕ) (j : ℕ) (z : Cell) (w : Try) : Prop := WideOK A B j ∧ SameWin (wide A B j w.1 w.2) z w

theorem Looks.toW {k : ℕ} (h : Looks k z w) : LooksW k z w := ⟨h.1, h.2.imp fun _ q => SameWin.of_patch q.1 q.2⟩
theorem LooksWide.toW {A B : List ℕ} {j : ℕ} (h : LooksWide A B j z w) : LooksWideW A B j z w := ⟨h.1, SameWin.of_patch h.2.1 h.2.2⟩

end KagomeFront

#print axioms KagomeFront.not_looks
#print axioms KagomeFront.SameWin.win
