/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Walker
import KagomeFront.PictureCover

/-! # What is left of Sections 7 and 8, as statements

Nothing here is assumed anywhere; these are the exact forms in which the open steps are needed for the field `unit` of `At`.  `Whole`: (8.1) for whole plans, that is the costs in Lemmas 8.2 to 8.4 (line A).
`Legalise` (Lemmas 7.3 and 7.4): LegalBoard.lean. -/

namespace KagomeFront

open Pic

/-- the plan of a board has rays of the lengths `l` -/
def Board.Rays (B : Board) (l : List ℕ) : Prop := (dirs 0 l).length = B.n - B.o ∧ ∀ t, t < B.n - B.o → B.Γ.D (B.o + t) = B.Γ.D B.o + (dirs 0 l).getD t 0

/-- the chain of a board, read backwards from the front, relative to the first edge of the plan -/
def Board.back (B : Board) (j : ℕ) : ℤ := B.Γ.D (B.o - 1 - j) - B.Γ.D B.o

/-- the node of a board that belongs to the node `q` of a picture: `q` turned by `D o` and moved to the front -/
def Board.place (B : Board) (q : ℤ × ℤ) : ℤ × ℤ := B.Γ.p B.o + (q.1 * ux (B.Γ.D B.o) + q.2 * ux (B.Γ.D B.o + 1), q.1 * uy (B.Γ.D B.o) + q.2 * uy (B.Γ.D B.o + 1))

/-- everything in `Legal` but the directions of old rays, which are known only near the front -/
structure Far (b : Beg) (A : ℕ → ℤ) (m : ℕ) : Prop where
  turn : A m = out A m ∨ A m = out A m + 1 ∨ A m = out A m - 1 ∨ A m = out A m - 2
  free : ¬ Known b A m (nd A (m + 1))
  line : A m ≠ out A m → ¬ Known b A m (nd A m + u (A m))
  two : A m = out A m + 1 → (m = 0 → b.l.headD 0 ≠ 1 ∨ b.lone = true) ∧ ∀ j, m = j + 1 → A j ≠ out A j + 1
  open_ : ¬ b.shut (nd A (m + 1))

/-- **(8.1) for whole plans** (`lg = 0`, `last = true`: the true lengths of all rays; so `Solved` speaks about plans that end on the target line).  Proved so far: the same for the beginnings in the list
(`all_plans`), for any chain, without a base path.  Open: Lemma 8.2 (the rest of the plan is added on both sides), Lemma 8.4 (longer rays, by the period of the costs), Lemma 8.3 (a chain in the strip).
The base path is needed: for a chain that ends somewhere in the plane the rest of `F` could run round its end and meet the new plan.  So the statement is one about boards, whose path begins behind everything,
and the plan must be so cheap that no plan of this cost meets the base path (`edges_needed`; `616177` is `1000 η`); `J₀` bounds the rise of the cost. -/
def Whole : Prop := ∃ J₀ : ℕ, ∀ (B : Board) (l : List ℕ), B.Rays l → Lengths l → B.a + 34 ≤ B.o → (∀ j, j < 34 → Legal ⟨true, l, 0⟩ B.back j) →
  (∀ j, j < B.o - B.a → Far ⟨true, l, 0⟩ B.back j) → ∀ r T N, r < B.o - B.a → Class B.back r T N →
    ((oldCost ⟨true, l, 0⟩ T N + J₀ : ℕ) : ℤ) ≤ 616177 * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) →
    ∃ m, m ≤ B.o - B.a ∧ Solved ⟨true, l, 0⟩ B.back m T N

/-- **What Lemmas 8.3 and 8.4 have to give** (from `all_plans`): (8.1) for a true beginning of the plan, its first `k` rays with their true lengths.  Hypotheses as in `Whole`.  If the beginning in the list has
`lg = 0`, `all_plans` is enough; if a ray is long, a chain without a node in the strip is decided as in the test (8.4), any other chain by the channel (8.3).
Lemma 8.2 then gives `Whole`: the rest of the plan is added on both sides. -/
def Beginnings : Prop := ∃ J₀ : ℕ, ∀ (B : Board) (l : List ℕ), B.Rays l → Lengths l → B.a + 34 ≤ B.o → (∀ j, j < 34 → Legal ⟨true, l, 0⟩ B.back j) →
  (∀ j, j < B.o - B.a → Far ⟨true, l, 0⟩ B.back j) → ∀ r T N, r < B.o - B.a → Class B.back r T N →
    ((oldCost ⟨true, l, 0⟩ T N + J₀ : ℕ) : ℤ) ≤ 616177 * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) →
    ∃ k, 1 ≤ k ∧ k ≤ l.length ∧ ∃ m, m ≤ B.o - B.a ∧ Solved ⟨decide (k = l.length), l.take k, 0⟩ B.back m T N

/-! Lemmas 7.3 and 7.4 between boards: `Legalise` in LegalBoard.lean (the version that stood here until 31 Dec had no bound on the cost, and `Renew` asked for a `VirtualPlan`). -/

end KagomeFront
