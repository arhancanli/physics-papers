/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.FitsLose
import KagomeFront.OscState

/-! # Fitting states inside a region

In Section 5.1 of the text a state lives in a FINITE region: all triangles outside are lost from the beginning, the target line is far outside, and the plan behind the rim is only a number.  `FitsB` (Cells.lean) speaks about
all edges of the plane: `not_fitsB`: **no state in a finite region fits any board**, not even the start; and `start_trivial`: without lost triangles all ratios are equal.  So the start hypothesis of `Fills` cannot be met with `FitsB`.
`FitsIn Ω`: the same for the coarse edges between nodes of `Ω`.  `Geo B t i`: **what the loss of the step `i` asks of the old and the new board; no state of the model, no `K'`, no `e_0` in it**.  `FitsIn.lose`: with it a fitting
state fits again.  Tested on boards: `fitsIn_start`: the start states fit. -/

namespace KagomeFront

open Win

/-! ## `FitsB` fits no state in a finite region -/

/-- a unit vector along which `advance g` grows by one -/
def upV (g : ℤ) : ℤ × ℤ := if g % 6 = 0 then (1, 0) else if g % 6 = 1 then (0, 1) else if g % 6 = 2 then (0, 1) else if g % 6 = 3 then (-1, 0) else if g % 6 = 4 then (0, -1) else (0, -1)

theorem advance_up (g : ℤ) (v : ℤ × ℤ) (k : ℤ) : advance g (v.1 + k * (upV g).1, v.2 + k * (upV g).2) = advance g v + k := by
  unfold advance adv upV; split_ifs <;> (try dsimp only) <;> ring

theorem advance_east (g : ℤ) (v : ℤ × ℤ) : advance g v - 1 ≤ advance g (v + U 0) := by
  have h : U 0 = ((1 : ℤ), (0 : ℤ)) := rfl
  rw [h]; unfold advance adv; simp only [Prod.fst_add, Prod.snd_add]; split_ifs <;> omega

theorem Board.Right.adv {B : Board} {v : ℤ × ℤ} (h : B.Right v) : advance B.g v ≤ advance B.g (B.Γ.p B.n) := by
  obtain ⟨y, -, -, m, W, F⟩ := h
  have := F.high m le_rfl; rwa [F.ends] at this

theorem seed0 (p : ℤ × ℤ) : Near p 0 (p, true) ∧ Win.stp p 0 ∈ sides (p, true) := by
  constructor
  · unfold Near; simp only [sub_self]; decide +kernel
  · simp [Win.stp, sides]

/-- **No state in a finite region fits a board in the sense of `FitsB`**: the edges beyond the target line lie on no right side, but their triangles are lost -/
theorem not_fitsB {K₀ : Set Win.Step} {B : Board} {z : Cell} (hK : K₀.Finite) (hU : {T | T ∉ z.U}.Finite) : ¬ FitsB K₀ B z := fun F => by
  have fs : ({s | s ∈ K₀ ∨ ∃ T, T ∉ z.U ∧ s ∈ sides T} : Set Win.Step).Finite := by
    refine (hK.union (hU.biUnion fun T _ => List.finite_toSet (sides T))).subset ?_
    rintro s (h | ⟨T, a, b⟩)
    · exact Or.inl h
    · exact Or.inr (Set.mem_biUnion (s := {T | T ∉ z.U}) (t := fun T => {x | x ∈ sides T}) a b)
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℤ × ℤ, ∀ k, advance B.g (X k) = advance B.g (B.Γ.p B.n) + ((k : ℤ) + 2) := ⟨fun k => ((B.Γ.p B.n).1 + ((k : ℤ) + 2) * (upV B.g).1, (B.Γ.p B.n).2 + ((k : ℤ) + 2) * (upV B.g).2), fun k => advance_up _ _ _⟩
  have on := B.o_lt
  have mem : ∀ k, Win.stp (org (X k) 0 0) 0 ∈ {s | s ∈ K₀ ∨ ∃ T, T ∉ z.U ∧ s ∈ sides T} := fun k => by
    by_contra c
    have c1 : Win.stp (org (X k) 0 0) 0 ∉ K₀ := fun h => c (Or.inl h)
    have no : ¬ z.Open (X k) 0 := fun o => c (Or.inr ⟨_, (o 0 (by decide)).tri _ (InWin.seed _ (seed0 _).1 (seed0 _).2), (seed0 _).2⟩)
    have a := hX k
    rcases F.right (X k) 0 (by decide) no with h | h | h | h
    · have := h.adv; omega
    · have := h.adv; have := advance_east B.g (X k); omega
    · obtain ⟨j, j1, j2, ⟨e, -⟩ | ⟨e, -⟩⟩ := h
      · have := B.target j (by omega); rw [e] at a; omega
      · have := B.target (j + 1) (by omega); rw [e] at a; omega
    · exact c1 (h _ (by simp [Win.fine]))
  have inj : Function.Injective fun k => Win.stp (org (X k) 0 0) 0 := fun k k' h => by
    have h' : org (X k) 0 0 = org (X k') 0 0 := congrArg Prod.fst h
    simp only [org, go, Nat.cast_zero, zero_mul, add_zero, Prod.mk.injEq] at h'
    have e : X k = X k' := Prod.ext (by omega) (by omega)
    have a := hX k; have b := hX k'; rw [e] at a; omega
  exact Set.infinite_range_of_injective inj (fs.subset (by rintro _ ⟨k, rfl⟩; exact mem k))

/-- the other horn: if nothing is lost, the state is closed, and all ratios are equal -/
theorem start_trivial {m : Model} (l : m.Local) {z : Cell} (h : z.U = ∅) : ∀ x ∈ m.R z, ∀ y ∈ m.R z, x = y := l z fun T _ hT => by rw [h] at hT; exact hT

/-! ## The repaired definition -/

/-- **The states of the model that fit a board**, `Ω`: the coarse nodes that count: well inside the region (the windows of the edges between them lie in it), and from `g = 4` on only the side of `K'` and of the half-line above `e_0` on which the front is (Section 9 (c):
behind `K'` the plan is only a number, and the first ray with its lost cells lies there) -/
structure FitsIn (Ω : Set (ℤ × ℤ)) (K₀ : Set Win.Step) (B : Board) (z : Cell) : Prop where
  chain : ∀ s ∈ B.chainCut, s ∈ z.M
  only : ∀ X d, d < 6 → X ∈ Ω → X + U d ∈ Ω → ∀ s ∈ fine X d, s ∈ z.M → s ∈ B.chainCut ∨ s ∈ K₀ ∨ B.Given s
  whole : B.Γ.p B.o ∈ Ω → B.Γ.p B.o + U (dir6 (B.Γ.D B.o - 1)) ∈ Ω → B.Γ.D B.o = B.Γ.D (B.o - 1) + 2 → (∀ s ∈ fine (B.Γ.p B.o) (dir6 (B.Γ.D B.o - 1)), s ∈ z.M) ∨ ∀ s ∈ fine (B.Γ.p B.o) (dir6 (B.Γ.D B.o - 1)), s ∉ z.M
  clear : ∀ X d, B.Plans X d → X ∈ Ω → X + U d ∈ Ω → z.Open X d
  /-- no exception for `K'` (it was needed only because the outside was looked at) -/
  right : ∀ X d, d < 6 → X ∈ Ω → X + U d ∈ Ω → ¬ z.Open X d → B.Right X ∨ B.Right (X + U d) ∨ B.ChainEdge X d

/-- **A start state fits**: no chain yet, only `K'` is cut, and what is lost (the outside) does not touch the windows inside `Ω` -/
theorem fitsIn_start {Ω : Set (ℤ × ℤ)} {K₀ : Set Win.Step} {B : Board} {z : Cell} (ao : B.a = B.o) (hw : B.Γ.D B.o ≠ B.Γ.D (B.o - 1) + 2) (hM : z.M = K₀) (op : ∀ X d, d < 6 → X ∈ Ω → X + U d ∈ Ω → z.Open X d) : FitsIn Ω K₀ B z where
  chain s h := by obtain ⟨k, k1, k2, -⟩ := h; omega
  only _ _ _ _ _ s _ h := Or.inr (Or.inl (hM ▸ h))
  whole _ _ h := absurd h hw
  clear X d p o1 o2 := op X d (by obtain ⟨k, -, -, e, -⟩ := p; rw [e]; exact dir6_lt _) o1 o2
  right X d d6 o1 o2 h := absurd (op X d d6 o1 o2) h

/-- fewer nodes count: `Ω` may shrink along the walk -/
theorem FitsIn.mono {Ω Ω' : Set (ℤ × ℤ)} {K₀ : Set Win.Step} {B : Board} {z : Cell} (F : FitsIn Ω K₀ B z) (h : Ω' ⊆ Ω) : FitsIn Ω' K₀ B z :=
  ⟨F.chain, fun X d d6 a b => F.only X d d6 (h a) (h b), fun a b => F.whole (h a) (h b), fun X d p a b => F.clear X d p (h a) (h b), fun X d d6 a b => F.right X d d6 (h a) (h b)⟩

/-- the state in which exactly the chain and the tried steps are cut: its windows contain those of every fitting state -/
def Board.bare (B : Board) (i : ℕ) : Cell := ⟨∅, B.chainCut ∪ {s | ∃ v ∈ B.steps i, s = Win.stp v.1 v.2}⟩

/-- **The geometry of one loss, for boards only.**  Tested field by field:  -/
structure Geo (B t : Board) (i : ℕ) : Prop where
  chain : ∀ s ∈ t.chainCut, s ∈ B.chainCut
  kept : ∀ s ∈ t.chainCut, (B.bare i).Kept (B.stepAt i) s
  grow : ∀ v, B.Right v → t.Right v
  side : ∀ X, B.OnSide X → t.OnSide X
  given : ∀ s ∈ B.chainCut, s ∉ t.chainCut → t.Given s
  tried : ∀ v ∈ B.steps i, t.Given (Win.stp v.1 v.2)
  whole : t.Γ.D t.o = t.Γ.D (t.o - 1) + 2 → (∀ s ∈ fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∈ B.chainCut ∧ (B.bare i).Kept (B.stepAt i) s) ∨
    ∀ s ∈ fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∉ B.chainCut ∧ ¬ B.Given s ∧ ∀ v ∈ B.steps i, s ≠ Win.stp v.1 v.2
  new : ∀ X d, t.Plans X d → ¬ B.Right X ∧ ¬ B.Right (X + U d) ∧ ¬ B.ChainEdge X d ∧ ∀ j, j < 3 → (B.bare i).Apart (B.stepAt i) (own X d j) (org X d j, d)
  other : ∀ X d, d < 6 → ¬ t.Right X → ¬ t.Right (X + U d) → ¬ t.ChainEdge X d → ¬ B.ChainEdge X d ∧ ∀ j, j < 3 → (B.bare i).Apart (B.stepAt i) (own X d j) (org X d j, d)

theorem Cell.Kept.mono {C z : Cell} (h : ∀ s ∈ C.M, s ∈ z.M) {w : Try} {s : Win.Step} (k : C.Kept w s) : z.Kept w s := by
  obtain ⟨T, a, b⟩ := k
  exact ⟨T, a, fun c => b (InWin.mono h c)⟩

theorem Cell.Apart.mono {C z : Cell} (h : ∀ s ∈ C.M, s ∈ z.M) {w w' : Try} {E : Set Win.Step} (a : C.Apart w E w') : z.Apart w E w' := by
  have h' : ∀ s ∈ (C.add E).M, s ∈ (z.add E).M := fun s hs => hs.elim (fun k => Or.inl (h s k)) Or.inr
  exact ⟨fun T h1 h2 => a.1 T (InWin.mono h' h1) (InWin.mono h h2), fun T h1 T' h2 s s1 s2 => (a.2 T (InWin.mono h' h1) T' (InWin.mono h h2) s s1 s2).elim (fun k => Or.inl (h s k)) Or.inr⟩

/-- the edge at 60 degrees on the right of a start by 120 degrees does not belong to `K'` (true until the circuit closes: the nodes of the chain are not on `K'`) -/
def Board.Off (t : Board) (K₀ : Set Win.Step) : Prop := t.Γ.D t.o = t.Γ.D (t.o - 1) + 2 → ∀ s ∈ fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∉ K₀

/-- **After a loss a fitting state fits the new board.** -/
theorem FitsIn.lose {Ω : Set (ℤ × ℤ)} {K₀ : Set Win.Step} {B t : Board} {z : Cell} {i : ℕ} (F : FitsIn Ω K₀ B z) (G : Geo B t i) (off : t.Off K₀) : FitsIn Ω K₀ t ((z.cuts (B.steps i)).lose (B.stepAt i)) := by
  have M : ∀ s ∈ (B.bare i).M, s ∈ (z.cuts (B.steps i)).M := fun s hs => (Cell.mem_cuts _ _).2 (hs.imp (F.chain s) id)
  have old : ∀ s ∈ z.M, s ∈ (z.cuts (B.steps i)).M := fun s hs => (Cell.mem_cuts _ _).2 (Or.inl hs)
  refine ⟨fun s hs => ⟨old s (F.chain s (G.chain s hs)), (G.kept s hs).mono M⟩, fun X₁ d₁ e6 o1 o2 s hf hs => ?_, fun o1 o2 e => ?_, fun X d p o1 o2 => ?_, fun X d d6 o1 o2 o => ?_⟩
  · obtain ⟨h, -⟩ := hs
    by_cases c : s ∈ t.chainCut
    · exact Or.inl c
    rcases (Cell.mem_cuts _ _).1 h with h | ⟨v, v1, rfl⟩
    · rcases F.only X₁ d₁ e6 o1 o2 s hf h with h | h | ⟨X, d, d6, h, r1, r2⟩
      · exact Or.inr (Or.inr (G.given s h c))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨X, d, d6, h, G.side X r1, G.grow _ r2⟩)
    · exact Or.inr (Or.inr (G.tried v v1))
  · refine (G.whole e).imp (fun h s hs => ⟨old s (F.chain s (h s hs).1), (h s hs).2.mono M⟩) fun h s hs q => ?_
    obtain ⟨h1, h2, h3⟩ := h s hs
    rcases (Cell.mem_cuts _ _).1 q.1 with a | ⟨v, v1, v2⟩
    · rcases F.only _ _ (dir6_lt _) o1 o2 s hs a with a | a | a
      exacts [h1 a, off e s hs a, h2 a]
    · exact h3 v v1 v2
  · obtain ⟨r1, r2, r3, a⟩ := G.new X d p
    have d6 : d < 6 := by obtain ⟨k, -, -, e, -⟩ := p; rw [e]; exact dir6_lt _
    refine Cell.Open.lose ?_ (Cell.cuts_U _ _) old fun j hj => (a j hj).mono M
    by_contra q
    rcases F.right X d d6 o1 o2 q with h | h | h
    exacts [r1 h, r2 h, r3 h]
  · by_contra c
    push_neg at c
    obtain ⟨c1, c2, c3⟩ := c
    obtain ⟨b, a⟩ := G.other X d d6 c1 c2 c3
    refine o (Cell.Open.lose ?_ (Cell.cuts_U _ _) old fun j hj => (a j hj).mono M)
    by_contra q
    rcases F.right X d d6 o1 o2 q with h | h | h
    exacts [c1 (G.grow _ h), c2 (G.grow _ h), b h]

/-- **the addition `Q` of `LegalisesG`**: a statement about boards.  Next exact statement: `LegalisesG ℓ QGeo`. -/
def QGeo (B : Board) (_ : List ℕ) (_ i : ℕ) (t : Board) (_ : List ℕ) : Prop := Geo B t i

/-- the windows of the unit are clear if its edges lie in `Ω` -/
theorem FitsIn.clear_unit {Ω : Set (ℤ × ℤ)} {K₀ : Set Win.Step} {B : Board} {z : Cell} (F : FitsIn Ω K₀ B z) {i : ℕ} (h6 : i < 6) (h : 3 ≤ i → B.o + 1 < B.n)
    (o1 : (B.Γ.p B.o + if i / 3 = 0 then 0 else u (B.Γ.D B.o)) ∈ Ω) (o2 : (B.Γ.p B.o + if i / 3 = 0 then 0 else u (B.Γ.D B.o)) + U (dir6 (B.Γ.D B.o)) ∈ Ω) : (z.cuts (B.steps i)).Clear (B.stepAt i) := by
  have t3 : i % 3 < 3 := Nat.mod_lt _ (by decide)
  have on := B.o_lt
  have P : B.Plans (B.Γ.p B.o + if i / 3 = 0 then 0 else u (B.Γ.D B.o)) (dir6 (B.Γ.D B.o)) := by
    split_ifs with c
    · exact ⟨B.o, le_rfl, on, rfl, Or.inl (add_zero _)⟩
    · have o1 := h (by omega)
      by_cases e : B.Γ.D (B.o + 1) = B.Γ.D B.o
      · exact ⟨B.o + 1, by omega, o1, by rw [e], Or.inl (B.Γ.step _ on).symm⟩
      · exact ⟨B.o, le_rfl, on, rfl, Or.inr ⟨o1, e, (B.Γ.step _ on).symm⟩⟩
  refine (F.clear _ _ P o1 o2 (i % 3) t3).mono (Cell.cuts_U _ _) fun s hs => (Cell.mem_cuts _ _).2 ?_
  rcases hs with hs | hs
  · exact Or.inl hs
  · obtain ⟨r, r1, r2⟩ := fine_take t3 hs
    refine Or.inr ⟨B.stepAt (3 * (i / 3) + r), List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩, ?_⟩
    rw [r2]
    unfold Board.stepAt
    rw [show (3 * (i / 3) + r) / 3 = i / 3 by omega, show (3 * (i / 3) + r) % 3 = r by omega]

end KagomeFront

#print axioms KagomeFront.not_fitsB
#print axioms KagomeFront.fitsIn_start
#print axioms KagomeFront.FitsIn.lose
#print axioms KagomeFront.FitsIn.mono
#print axioms KagomeFront.FitsIn.clear_unit
