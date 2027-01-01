/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Cells
import KagomeFront.LineB.Coins

/-! # What is left of `Legalises (QFit K₀)`: statements about ONE loss, without the history

`Keeps`: the geometry of one loss (old board `B`, new board `t`, state `z₀` before the unit, state `z` in which the step `w` is lost).  `FitsB.lose`: with it a fitting state fits again.  `legalises_fit`, `legalisesG_fit`: so `Legalises (QFit K₀)` follows from `Legalises` with `Keeps`.
Where each field comes from is written at the field; tested on boards as a whole. -/

namespace KagomeFront

open Win

/-- one of the two triangles of `s` is not lost -/
def Cell.Kept (z : Cell) (w : Try) (s : Win.Step) : Prop := ∃ T, s ∈ sides T ∧ T ∉ z.win w

/-- a cut step that was given up: on a coarse edge from the chain or the right to the right -/
def Board.Given (t : Board) (s : Win.Step) : Prop := ∃ X d, d < 6 ∧ s ∈ fine X d ∧ t.OnSide X ∧ t.Right (X + U d)

/-- **the geometry of one loss** -/
structure Keeps (K₀ : Set Win.Step) (B t : Board) (z₀ z : Cell) (w : Try) (E : Set Win.Step) : Prop where
  /-- the chain of the new board is a piece of the old one with its corners (`RenewAt`), and keeps its steps (Lemma 6.1 (iii), (iv)) -/
  chain : ∀ s ∈ t.chainCut, s ∈ B.chainCut ∧ z.Kept w s
  /-- new plans lie on the left of the old path (Section 7) -/
  grow : ∀ v, B.Right v → t.Right v
  /-- the nodes of the old chain are nodes of the new one or lie on its right -/
  side : ∀ X, B.OnSide X → t.OnSide X
  /-- the old chain behind the start of the new plan -/
  given : ∀ s ∈ B.chainCut, s ∉ t.chainCut → z.Kept w s → t.Given s
  /-- the steps of the unit that were cut before the loss -/
  tried : ∀ s ∈ E, z.Kept w s → t.Given s
  /-- a new window `W` has its edge on the right from end to end -/
  whole : t.Γ.D t.o = t.Γ.D (t.o - 1) + 2 → (∀ s ∈ fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∈ z.M ∧ z.Kept w s) ∨ ∀ s ∈ fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∈ z.M → ¬ z.Kept w s
  /-- the plan of the new board does not touch the old right side; its windows do not touch the new lost cell (`Allowed`, `apart_of_allowed`) -/
  new : ∀ X d, t.Plans X d → d < 6 ∧ ¬ B.Right X ∧ ¬ B.Right (X + U d) ∧ ¬ B.ChainEdge X d ∧ ((∀ s ∈ fine X d, s ∈ K₀) → z₀.Open X d) ∧ ∀ i, i < 3 → z.Apart w (own X d i) (org X d i, d)
  /-- a coarse edge without an end on the new right side is not touched by the new lost cell (Lemma 6.1 (iii): all dead nodes that are not shielded lie on the right) -/
  other : ∀ X d, d < 6 → ¬ t.Right X → ¬ t.Right (X + U d) → ¬ t.ChainEdge X d → (¬ ∀ s ∈ fine X d, s ∈ K₀) → ¬ B.ChainEdge X d ∧ ∀ i, i < 3 → z.Apart w (own X d i) (org X d i, d)

/-- an open edge stays open if the new lost cell does not touch it -/
theorem Cell.Open.lose {z z' : Cell} {w : Try} {X : ℤ × ℤ} {d : ℕ} (h : z.Open X d) (hU : z'.U = z.U) (hM : ∀ s ∈ z.M, s ∈ z'.M) (a : ∀ i, i < 3 → z'.Apart w (own X d i) (org X d i, d)) : (z'.lose w).Open X d := fun i hi =>
  Cell.Clear.lose ((h i hi).mono (z' := z'.add (own X d i)) hU fun s hs => hs.elim (fun k => Or.inl (hM s k)) Or.inr) (a i hi)

/-- **After a loss a fitting state fits the new board**: Section 7, the invariant, as one step -/
theorem FitsB.lose {K₀ : Set Win.Step} {B t : Board} {z : Cell} (F : FitsB K₀ B z) {ws : List Try} {w : Try} (G : Keeps K₀ B t z (z.cuts ws) w {s | ∃ v ∈ ws, s = Win.stp v.1 v.2}) : FitsB K₀ t ((z.cuts ws).lose w) where
  chain s hs := ⟨(Cell.mem_cuts _ _).2 (Or.inl (F.chain s (G.chain s hs).1)), (G.chain s hs).2⟩
  only s hs := by
    obtain ⟨h, k⟩ := hs
    by_cases c : s ∈ t.chainCut
    · exact Or.inl c
    rcases (Cell.mem_cuts _ _).1 h with h | h
    · rcases F.only s h with h | h | ⟨X, d, d6, h, r1, r2⟩
      · exact Or.inr (Or.inr (G.given s h c k))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨X, d, d6, h, G.side X r1, G.grow _ r2⟩)
    · exact Or.inr (Or.inr (G.tried s h k))
  whole e := (G.whole e).imp (fun h s hs => h s hs) fun h s hs k => h s hs k.1 k.2
  clear X d p := by
    obtain ⟨d6, r1, r2, r3, r4, a⟩ := G.new X d p
    refine Cell.Open.lose ?_ (Cell.cuts_U _ _) (fun s hs => (Cell.mem_cuts _ _).2 (Or.inl hs)) a
    by_contra o
    rcases F.right X d d6 o with h | h | h | h
    exacts [r1 h, r2 h, r3 h, o (r4 h)]
  right X d d6 o := by
    by_contra c
    push_neg at c
    obtain ⟨c1, c2, c3, c4⟩ := c
    obtain ⟨b, a⟩ := G.other X d d6 c1 c2 c3 fun h => by obtain ⟨s, s1, s2⟩ := c4; exact s2 (h s s1)
    refine o (Cell.Open.lose ?_ (Cell.cuts_U _ _) (fun s hs => (Cell.mem_cuts _ _).2 (Or.inl hs)) a)
    by_contra o'
    rcases F.right X d d6 o' with h | h | h | h
    · exact c1 (G.grow _ h)
    · exact c2 (G.grow _ h)
    · exact b h
    · obtain ⟨s, s1, s2⟩ := c4; exact s2 (h s s1)

/-- the geometry `Keeps` for all fitting states, as an addition `Q` to a loss -/
def QKeeps (K₀ : Set Win.Step) (B : Board) (_ : List ℕ) (_ i : ℕ) (t : Board) (_ : List ℕ) : Prop := ∀ z, FitsB K₀ B z → Keeps K₀ B t z (z.cuts (B.steps i)) (B.stepAt i) {s | ∃ v ∈ B.steps i, s = Win.stp v.1 v.2}

/-- one `Q` for all places `e_0`: `𝒦` is the set of the lines `K'` (in `Fills` the set `Q` is chosen before the place) -/
def QFitAll (𝒦 : Set (Set Win.Step)) (B : Board) (l : List ℕ) (N i : ℕ) (t : Board) (l' : List ℕ) : Prop := ∀ K₀ ∈ 𝒦, QFit K₀ B l N i t l'
def QKeepsAll (𝒦 : Set (Set Win.Step)) (B : Board) (l : List ℕ) (N i : ℕ) (t : Board) (l' : List ℕ) : Prop := ∀ K₀ ∈ 𝒦, QKeeps K₀ B l N i t l'

theorem QKeeps.fit {K₀ : Set Win.Step} {B t : Board} {l l' : List ℕ} {N i : ℕ} (q : QKeeps K₀ B l N i t l') : QFit K₀ B l N i t l' := fun z hz => hz.lose (q z hz)

/-- **The right form of the first open statement:** `Legalises (QKeeps K₀)`, the new plan of Lemma 7.4 with the geometry of this one loss -/
theorem legalises_fit {K₀ : Set Win.Step} (h : Legalises (QKeeps K₀)) : Legalises (QFit K₀) := by
  obtain ⟨J, L⟩ := h
  refine ⟨J, fun B l r T N i x a b c d e f => ?_⟩
  obtain ⟨t, r1, r2, r3, l', T', N', s1, s2, s3, s4, s5, s6, q⟩ := L B l r T N i x a b c d e f
  exact ⟨t, r1, r2, r3, l', T', N', s1, s2, s3, s4, s5, s6, q.fit⟩

/-- the same for every line, in the form of the field of `Holes` -/
theorem legalisesG_fit {ℓ : Pic.Gen.Line} {𝒦 : Set (Set Win.Step)} (h : LegalisesG ℓ (QKeepsAll 𝒦)) : LegalisesG ℓ (QFitAll 𝒦) := by
  obtain ⟨J, L⟩ := h
  refine ⟨J, fun B l r T N i x a b c d e f => ?_⟩
  obtain ⟨t, r1, r2, r3, l', T', N', s1, s2, s3, s4, s5, s6, q⟩ := L B l r T N i x a b c d e f
  exact ⟨t, r1, r2, r3, l', T', N', s1, s2, s3, s4, s5, s6, fun K₀ hK => (q K₀ hK).fit⟩

end KagomeFront

#print axioms KagomeFront.legalises_fit
#print axioms KagomeFront.legalisesG_fit
