/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LostRuns
import KagomeFront.BeginRow
import KagomeFront.AssembledE

/-! # THE fitting states: `fitEnd` (the name `fitZ` is taken by HolesFit.lean)

`fitEnd` = `fitK` and in phase 0 the height (`High`): chain, cut steps and edges whose window touches a lost cell lie below the row `row(base) + 3 clock + 6`; or the try began too near to `e_0` (`State.Low`) and only `K'` is cut and `e_0` held.
`fitK` = `fitLost` with `FitsInZ` in place of `FitsIn`: an edge ON `K'` need not be open.  `FitsInZ.strip`: the same cell without lost triangles satisfies the old `FitsIn`, and windows depend on the cut steps only, so the
old lemmas about windows carry over.  `core_run`: replaces `six_run`; the strong form at `K'` is needed nowhere.
**`failR_false`**: without the height `FailR` is false.  `end_K`, `end_high`: the two projections; **`end_eq`**: from phase 1 on `fitEnd = fitK`.  `turn_end`, `last_end`, `close_end`, `runs_end`: the fields for `fitK` (units: from `UnitSix`) give those for `fitEnd`. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

/-! ## 0. Fitting, but for the edges of `K'` -/

/-- the edge lies on `K'` -/
def OnK (K₀ : Set Win.Step) (X : ℤ × ℤ) (d : ℕ) : Prop := ∀ s ∈ fine X d, s ∈ K₀

/-- `FitsIn`, where an edge on `K'` need not be open -/
structure FitsInZ (Ω₀ : Set (ℤ × ℤ)) (K₀ : Set Win.Step) (B : Board) (z : Cell) : Prop where
  chain : ∀ s ∈ B.chainCut, s ∈ z.M
  only : ∀ X d, d < 6 → X ∈ Ω₀ → X + U d ∈ Ω₀ → ∀ s ∈ fine X d, s ∈ z.M → s ∈ B.chainCut ∨ s ∈ K₀ ∨ B.Given s
  whole : B.Γ.p B.o ∈ Ω₀ → B.Γ.p B.o + U (dir6 (B.Γ.D B.o - 1)) ∈ Ω₀ → B.Γ.D B.o = B.Γ.D (B.o - 1) + 2 → (∀ s ∈ fine (B.Γ.p B.o) (dir6 (B.Γ.D B.o - 1)), s ∈ z.M) ∨ ∀ s ∈ fine (B.Γ.p B.o) (dir6 (B.Γ.D B.o - 1)), s ∉ z.M
  clear : ∀ X d, B.Plans X d → X ∈ Ω₀ → X + U d ∈ Ω₀ → ¬ OnK K₀ X d → z.Open X d
  right : ∀ X d, d < 6 → X ∈ Ω₀ → X + U d ∈ Ω₀ → ¬ OnK K₀ X d → ¬ z.Open X d → B.Right X ∨ B.Right (X + U d) ∨ B.ChainEdge X d

/-- the same cut steps, nothing lost -/
def Cell.strip (z : Cell) : Cell := ⟨∅, z.M⟩

theorem cuts_strip : ∀ (ws : List Try) (z : Cell), z.strip.cuts ws = (z.cuts ws).strip
  | [], _ => rfl
  | w :: ws, z => cuts_strip ws (z.cut w)

section fitsZ
variable {Ω₀ Ω₁ : Set (ℤ × ℤ)} {K₀ : Set Win.Step} {B t : Board} {u : Cell}

theorem FitsIn.toZ (F : FitsIn Ω₀ K₀ B u) : FitsInZ Ω₀ K₀ B u := ⟨F.chain, F.only, F.whole, fun X d p a b _ => F.clear X d p a b, fun X d d6 a b _ => F.right X d d6 a b⟩
theorem FitsInZ.strip (F : FitsInZ Ω₀ K₀ B u) : FitsIn Ω₀ K₀ B u.strip := ⟨F.chain, F.only, F.whole, fun X d _ _ _ => open_empty X d, fun X d _ _ _ h => absurd (open_empty X d) h⟩
theorem FitsInZ.mono (F : FitsInZ Ω₀ K₀ B u) (h : Ω₁ ⊆ Ω₀) : FitsInZ Ω₁ K₀ B u :=
  ⟨F.chain, fun X d d6 a b => F.only X d d6 (h a) (h b), fun a b => F.whole (h a) (h b), fun X d p a b => F.clear X d p (h a) (h b), fun X d d6 a b => F.right X d d6 (h a) (h b)⟩
/-- on nodes between which no edge of `K'` runs nothing has changed -/
theorem FitsInZ.strong (F : FitsInZ Ω₀ K₀ B u) (h : Ω₁ ⊆ Ω₀) (n : ∀ X d, d < 6 → X ∈ Ω₁ → X + U d ∈ Ω₁ → ¬ OnK K₀ X d) : FitsIn Ω₁ K₀ B u :=
  ⟨F.chain, fun X d d6 a b => F.only X d d6 (h a) (h b), fun a b => F.whole (h a) (h b), fun X d p a b => F.clear X d p (h a) (h b) (n X d (by obtain ⟨k, -, -, e, -⟩ := p; rw [e]; exact dir6_lt _) a b), fun X d d6 a b => F.right X d d6 (h a) (h b) (n X d d6 a b)⟩

theorem FitsInZ.go (F : FitsInZ Ω₀ K₀ B u) {k : ℕ} {h : B.o + k < B.n} {ws : List Try} (G : FitsIn Ω₀ K₀ (B.go k h) (u.strip.cuts ws)) : FitsInZ Ω₀ K₀ (B.go k h) (u.cuts ws) := by
  rw [cuts_strip] at G
  refine ⟨G.chain, G.only, G.whole, fun X d p a b n => (F.clear X d (plans_go p) a b n).cuts _, fun X d d6 a b n q => ?_⟩
  have q' : ¬ u.Open X d := fun k => q (k.cuts _)
  rcases F.right X d d6 a b n q' with k | k | k
  exacts [Or.inl (right_go k), Or.inr (Or.inl (right_go k)), Or.inr (Or.inr (edge_go k))]

/-- a completed unit -/
theorem FitsInZ.done (F : FitsInZ Ω₀ K₀ B u) {len k : ℕ} {h : B.o + k < B.n} (D : B.Done len k) : FitsInZ Ω₀ K₀ (B.go k h) (u.cuts (B.steps len)) := F.go (F.strip.done D)

/-- a loss (the proof of `FitsIn.lose`) -/
theorem FitsInZ.lose {i : ℕ} (F : FitsInZ Ω₀ K₀ B u) (G : Geo B t i) (off : t.Off K₀) : FitsInZ Ω₀ K₀ t ((u.cuts (B.steps i)).lose (B.stepAt i)) := by
  have M : ∀ s ∈ (B.bare i).M, s ∈ (u.cuts (B.steps i)).M := fun s hs => (Cell.mem_cuts _ _).2 (hs.imp (F.chain s) id)
  have old : ∀ s ∈ u.M, s ∈ (u.cuts (B.steps i)).M := fun s hs => (Cell.mem_cuts _ _).2 (Or.inl hs)
  have S : FitsIn Ω₀ K₀ t ((u.strip.cuts (B.steps i)).lose (B.stepAt i)) := F.strip.lose G off
  rw [cuts_strip] at S
  refine ⟨S.chain, S.only, S.whole, fun X d p o1 o2 n => ?_, fun X d d6 o1 o2 n o => ?_⟩
  · obtain ⟨r1, r2, r3, a⟩ := G.new X d p
    have d6 : d < 6 := by obtain ⟨k, -, -, e, -⟩ := p; rw [e]; exact dir6_lt _
    refine Cell.Open.lose ?_ (Cell.cuts_U _ _) old fun j hj => (a j hj).mono M
    by_contra q
    rcases F.right X d d6 o1 o2 n q with h | h | h
    exacts [r1 h, r2 h, r3 h]
  · by_contra c
    push_neg at c
    obtain ⟨c1, c2, c3⟩ := c
    obtain ⟨b, a⟩ := G.other X d d6 c1 c2 c3
    refine o (Cell.Open.lose ?_ (Cell.cuts_U _ _) old fun j hj => (a j hj).mono M)
    by_contra q
    rcases F.right X d d6 o1 o2 n q with h | h | h
    exacts [c1 (G.grow _ h), c2 (G.grow _ h), b h]

/-- a move without coins (the proof of `FitsIn.over`) -/
theorem FitsInZ.over (F : FitsInZ Ω₀ K₀ B u) (hΩ : Ω₁ ⊆ Ω₀) (G : GeoOver Ω₁ B t) (off : t.Off K₀) : FitsInZ Ω₁ K₀ t u := by
  have S := F.strip.over hΩ G off
  refine ⟨S.chain, S.only, S.whole, fun X d p o1 o2 n => ?_, fun X d d6 o1 o2 n q => G.other X d d6 o1 o2 (F.right X d d6 (hΩ o1) (hΩ o2) n q)⟩
  have d6 : d < 6 := by obtain ⟨k, -, -, e, -⟩ := p; rw [e]; exact dir6_lt _
  obtain ⟨a, b, e⟩ := G.new X d p o1 o2
  by_contra q
  rcases F.right X d d6 (hΩ o1) (hΩ o2) n q with k | k | k
  exacts [a k, b k, e k]

/-- **the windows of a unit are clear**: a step that is tried is not cut, so its edge does not lie on `K'` -/
theorem FitsInZ.clear_unit (F : FitsInZ Ω₀ K₀ B u) (hK : WholeK K₀) (inK : ∀ q ∈ K₀, q ∈ u.M) {i : ℕ} (h6 : i < 6) (h : 3 ≤ i → B.o + 1 < B.n) (o1 : B.beg i ∈ Ω₀) (o2 : B.beg i + U (dir6 (B.Γ.D B.o)) ∈ Ω₀)
    (opn : Win.stp (B.stepAt i).1 (B.stepAt i).2 ∉ (u.cuts (B.steps i)).M) : (u.cuts (B.steps i)).Clear (B.stepAt i) := by
  have d6 := dir6_lt (B.Γ.D B.o)
  have s0 : Win.stp (B.stepAt i).1 (B.stepAt i).2 ∈ fine (B.beg i) (dir6 (B.Γ.D B.o)) := fine_iff.2 ⟨i % 3, Nat.mod_lt _ (by norm_num), rfl⟩
  have no : Win.stp (B.stepAt i).1 (B.stepAt i).2 ∉ K₀ := fun q => opn ((Cell.mem_cuts _ _).2 (Or.inl (inK _ q)))
  obtain ⟨d, hd⟩ : ∃ d, d = dir6 (B.Γ.D B.o) := ⟨_, rfl⟩
  rw [← hd] at d6 s0 o2
  have key : ∀ e, e < 6 → ∀ d, d < 6 → U d + U e = 0 → e = (d + 3) % 6 := by decide
  have S : FitsIn {v | v = B.beg i ∨ v = B.beg i + U d} K₀ B u := F.strong (by rintro v (rfl | rfl); exacts [o1, o2]) fun X e e6 a b k => by
    rcases a with rfl | rfl
    · rcases b with b | b
      · exact U_ne _ e6 (by simpa using b)
      · obtain rfl := U_inj _ e6 _ d6 (add_left_cancel b); exact no (k _ s0)
    · rcases b with b | b
      · have e' : e = (d + 3) % 6 := key e e6 d d6 (by rw [add_assoc] at b; simpa using b)
        have m : Win.stp (org (B.beg i + U d) e 0) e ∈ fine (B.beg i + U d) e := fine_iff.2 ⟨0, by norm_num, rfl⟩
        have m' := k _ m
        rw [e'] at m m'
        exact no (hK.2 _ d d6 _ (fine_back d6 _ m) m' _ s0)
      · exact U_ne _ e6 (by simpa using b)
  exact S.clear_unit h6 h (Or.inl rfl) (by rw [← hd]; exact Or.inr rfl)
end fitsZ

/-! ## 1. Below a row -/

/-- what is cut (but for `K'`) and what is not open any more lies below the row `r` -/
structure Beneath (Ω₀ : Set (ℤ × ℤ)) (K₀ : Set Win.Step) (r : ℤ) (u : Cell) : Prop where
  cut : ∀ X d, d < 6 → X ∈ Ω₀ → X + U d ∈ Ω₀ → ∀ s ∈ fine X d, s ∈ u.M → s ∈ K₀ ∨ (X.2 < r ∧ (X + U d).2 < r)
  opn : ∀ X d, d < 6 → X ∈ Ω₀ → X + U d ∈ Ω₀ → ¬ OnK K₀ X d → ¬ u.Open X d → X.2 < r ∨ (X + U d).2 < r

section beneath
variable {Ω₀ : Set (ℤ × ℤ)} {K₀ : Set Win.Step} {r r' : ℤ} {u : Cell}

theorem Beneath.mono (h : Beneath Ω₀ K₀ r u) (l : r ≤ r') : Beneath Ω₀ K₀ r' u :=
  ⟨fun X d d6 a b s hf hs => (h.cut X d d6 a b s hf hs).imp id fun q => ⟨q.1.trans_le l, q.2.trans_le l⟩, fun X d d6 a b n q => (h.opn X d d6 a b n q).imp (fun q => q.trans_le l) fun q => q.trans_le l⟩

theorem Beneath.cuts (h : Beneath Ω₀ K₀ r u) {ws : List Try} (hw : ∀ v ∈ ws, ∃ Y e, e < 6 ∧ Win.stp v.1 v.2 ∈ fine Y e ∧ Y.2 < r ∧ (Y + U e).2 < r) : Beneath Ω₀ K₀ r (u.cuts ws) :=
  ⟨fun X d d6 a b s hf hs => by
    rcases (Cell.mem_cuts _ _).1 hs with q | ⟨v, v1, rfl⟩
    · exact h.cut X d d6 a b s hf q
    · obtain ⟨Y, e, e6, q, y1, y2⟩ := hw v v1
      rcases fine_ends d6 e6 hf q with ⟨q1, q2⟩ | ⟨q1, q2⟩
      · exact Or.inr ⟨by rw [q1]; exact y1, by rw [q2]; exact y2⟩
      · exact Or.inr ⟨by rw [q1]; exact y2, by rw [q2]; exact y1⟩,
   fun X d d6 a b n q => h.opn X d d6 a b n fun k => q (k.cuts _)⟩

/-- the window of an edge with both ends in the row `r` or higher does not touch a cell that ends eight fine rows below `3 r` -/
theorem apart_up {y : Cell} {w : Try} (far : ∀ T ∈ y.win w, T.1.2 ≤ 3 * r - 8) {X : ℤ × ℤ} {d : ℕ} (hd : d < 6) (h1 : r ≤ X.2) (h2 : r ≤ (X + U d).2) {j : ℕ} (hj : j < 3) : y.Apart w (own X d j) (org X d j, d) := by
  have a : ∀ T ∈ (y.add (own X d j)).win (org X d j, d), 3 * r - 6 ≤ T.1.2 := fun T hT => by
    have h := (win_rows hd hT).1
    have o2 : (org X d j).2 = 3 * X.2 + (j : ℤ) * (U d).2 := rfl
    have h2 : r ≤ X.2 + (U d).2 := h2
    rw [o2] at h
    interval_cases j <;> push_cast at h <;> omega
  refine ⟨fun T h1 h2 => ?_, fun T h1 T' h2 s s1 s2 => ?_⟩
  · have := a T h1; have := far T h2; omega
  · have := a T h1; have := far T' h2
    have e : T.1.2 ≤ T'.1.2 + 1 := by
      rcases sides_at s1 with b1 | b1 | b1 <;> rcases sides_at s2 with b2 | b2 | b2 <;> rw [b1] at b2 <;> have e2 := congrArg Prod.snd b2 <;> (try simp only at e2) <;> omega
    omega

theorem Beneath.lose (h : Beneath Ω₀ K₀ r u) {w : Try} (far : ∀ T ∈ u.win w, T.1.2 ≤ 3 * r - 8) : Beneath Ω₀ K₀ r (u.lose w) := by
  refine ⟨fun X d d6 a b s hf hs => h.cut X d d6 a b s hf hs.1, fun X d d6 a b n q => ?_⟩
  by_contra c
  push_neg at c
  have op : u.Open X d := by
    by_contra o
    rcases h.opn X d d6 a b n o with k | k
    · exact absurd k (not_lt.2 c.1)
    · exact absurd k (not_lt.2 c.2)
  exact q (op.lose rfl (fun _ h => h) fun j hj => apart_up far d6 c.1 c.2 hj)

theorem bare_row {B : Board} (D0 : ∀ k, B.Γ.D k = 0) (i : ℕ) (h : i ≤ B.n) : (B.Γ.p i).2 = (B.Γ.p 0).2 := by
  have q := bare_node D0 i h
  have e : ∀ {v : ℤ × ℤ} {a b : ℤ}, v = (a, b) → v.2 = b := fun h => by subst h; rfl
  exact e q
theorem bare_col {B : Board} (D0 : ∀ k, B.Γ.D k = 0) (i : ℕ) (h : i ≤ B.n) : (B.Γ.p i).1 = (B.Γ.p 0).1 + i := by
  have q := bare_node D0 i h
  have e : ∀ {v : ℤ × ℤ} {a b : ℤ}, v = (a, b) → v.1 = a := fun h => by subst h; rfl
  exact e q

/-- the right side of a start lies strictly below its row -/
theorem bare_below {B : Board} (D0 : ∀ k, B.Γ.D k = 0) {v : ℤ × ℤ} (h : B.Right v) : v.2 < (B.Γ.p 0).2 := by
  obtain ⟨y, ya, yo, m, W, F⟩ := h
  have on := B.o_lt
  have ap := B.a_pos
  have ylt := F.lt
  have g0 : B.g = 0 := by rw [← B.last (B.n - 1) (by omega)]; exact D0 _
  have adv0 : ∀ w : ℤ × ℤ, advance 0 w = w.1 := fun w => (adv_xy w).1
  have key : ∀ i, y < i → i ≤ m → (W.p i).2 < (B.Γ.p 0).2 := by
    intro i
    induction i with
    | zero => intro h; omega
    | succ i ih =>
      intro h1 h2
      have on2 : (W.p (i + 1)).2 ≤ (B.Γ.p 0).2 := by
        have b := nb_cases (W.nb (i := i) (by omega))
        rcases Nat.lt_or_ge y i with q | q
        · have a := ih q (by omega); omega
        · obtain rfl : i = y := by omega
          have e0 : W.D (i - 1) = 0 := by rw [F.same_D (i - 1) (by omega)]; exact D0 _
          have t := W.turn (i - 1) (by omega)
          rw [show i - 1 + 1 = i by omega, e0] at t
          have rt := F.right
          rw [D0] at rt
          have pi : (W.p i).2 = (B.Γ.p 0).2 := by rw [F.same_p i le_rfl]; exact (bare_row D0 i (by omega))
          have st := congrArg Prod.snd (W.step i (by omega))
          have st : (W.p (i + 1)).2 = (W.p i).2 + (u (W.D i)).2 := st
          have u1 : (u (-1)).2 = -1 := rfl
          have u2 : (u (-2)).2 = -1 := rfl
          rcases (show W.D i = -1 ∨ W.D i = -2 by omega) with e | e <;> rw [e] at st <;> omega
      rcases on2.lt_or_eq with q | q
      · exact q
      · exfalso
        have l := F.low (i + 1) h2
        have hh := F.high (i + 1) h2
        rw [g0, adv0, adv0] at l hh
        have pn : (B.Γ.p B.n).1 = (B.Γ.p 0).1 + B.n := (bare_col D0 B.n le_rfl)
        have jn : ((W.p (i + 1)).1 - (B.Γ.p 0).1).toNat ≤ B.n := by omega
        refine F.off (i + 1) h1 h2 _ jn ?_
        rw [bare_node D0 _ jn]
        exact Prod.ext (by change (B.Γ.p 0).1 + _ = _; omega) q.symm
  rw [← F.ends]; exact key m F.lt le_rfl

/-- **a start: everything that was given up lies below its row** -/
theorem bare_beneath {B : Board} (D0 : ∀ k, B.Γ.D k = 0) (ao : B.a = B.o) (F : FitsInZ Ω₀ K₀ B u) : Beneath Ω₀ K₀ (B.Γ.p 0).2 u := by
  have side : ∀ v, B.OnSide v → v.2 < (B.Γ.p 0).2 := fun v h => by
    rcases h with h | ⟨k, k1, -, k2 | ⟨-, k2⟩⟩
    · exact bare_below D0 h
    · omega
    · rw [D0, D0] at k2; exact absurd k2 (lt_irrefl _)
  refine ⟨fun X d d6 a b s hf hs => ?_, fun X d d6 a b n q => ?_⟩
  · rcases F.only X d d6 a b s hf hs with ⟨k, k1, k2, -⟩ | h | ⟨X', d', d6', h, h1, h2⟩
    · omega
    · exact Or.inl h
    · have h1 := side _ h1
      have h2 := bare_below D0 h2
      rcases fine_ends d6 d6' hf h with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inr ⟨by rw [e1]; exact h1, by rw [e2]; exact h2⟩
      · exact Or.inr ⟨by rw [e1]; exact h2, by rw [e2]; exact h1⟩
  · rcases F.right X d d6 a b n q with h | h | ⟨k, k1, k2, -⟩
    · exact Or.inl (bare_below D0 h)
    · exact Or.inr (bare_below D0 h)
    · omega

/-- **and back: a state beneath the row of a start, as wide as the region, fits it** -/
theorem beneath_fits {t : Board} (D0 : ∀ k, t.Γ.D k = 0) (ao : t.a = t.o) (wide : ∀ v ∈ Ω₀, (t.Γ.p 0).1 ≤ v.1 ∧ v.1 ≤ (t.Γ.p t.n).1) (h : Beneath Ω₀ K₀ r u) (le : r ≤ (t.Γ.p 0).2) : FitsInZ Ω₀ K₀ t u := by
  have on := t.o_lt
  have al := t.a_le
  have ra : (t.Γ.p t.a).2 = (t.Γ.p 0).2 := (bare_row D0 t.a (by omega))
  have rt : ∀ v ∈ Ω₀, v.2 < r → t.Right v := fun v hv h => right_bare D0 (by rw [ra]; omega) (wide v hv).1 (wide v hv).2
  refine ⟨fun s k => ?_, fun X d d6 a b s hf hs => ?_, fun _ _ e => ?_, fun X d p a b n => ?_, fun X d d6 a b n q => ?_⟩
  · obtain ⟨k, k1, k2, -⟩ := k; omega
  · rcases h.cut X d d6 a b s hf hs with q | ⟨q1, q2⟩
    · exact Or.inr (Or.inl q)
    · exact Or.inr (Or.inr ⟨X, d, d6, hf, Or.inl (rt X a q1), rt _ b q2⟩)
  · rw [D0, D0] at e; norm_num at e
  · by_contra q
    obtain ⟨k, k1, k2, rfl, e⟩ := p
    obtain rfl : X = t.Γ.p k := by
      rcases e with e | ⟨-, e, -⟩
      · exact e
      · exact absurd ((D0 _).trans (D0 _).symm) e
    have r0 : (t.Γ.p k).2 = (t.Γ.p 0).2 := (bare_row D0 k k2.le)
    have r1 : (t.Γ.p k + U (dir6 (t.Γ.D k))).2 = (t.Γ.p k).2 := by rw [D0, ← u_dir6]; exact add_zero _
    rcases h.opn _ _ (dir6_lt _) a b n q with k' | k' <;> omega
  · exact (h.opn X d d6 a b n q).imp (rt X a) fun k => Or.inl (rt _ b k)
end beneath

theorem Walk.rise {n : ℕ} (w : Walk n) (i : ℕ) : ∀ k, i + k ≤ n → (w.p (i + k)).2 ≤ (w.p i).2 + k
  | 0, _ => by simp
  | k + 1, h => by
    have a := w.rise i k (by omega)
    have b := nb_cases (w.nb (i := i + k) (by omega))
    rw [← Nat.add_assoc]; push_cast; omega

theorem U_row : ∀ d, d < 6 → (U d).2 ≤ 1 := by decide

/-! ## 2. The fitting states -/

section
variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {w W : ℤ} {I : Inv} {m : Model} {K₀ : Set Win.Step} {ℓ : Pic.Gen.Line} {Ω₀ : Set (ℤ × ℤ)}

/-- **the height of a try in phase 0.**  `3`: a new node is at most three edges from an old one (`UnitMove.tag`); `6`: the window of a try ends at most 11 fine rows above the front, the windows of an edge reach 6 fine rows down (the proof works from 4 on) -/
def High (Ω₀ : Set (ℤ × ℤ)) (K₀ : Set Win.Step) (s : State c K Kf Λ) (u : Cell) : Prop := s.ph = 0 → ¬ s.start →
  (∀ i, s.B.a ≤ i → i ≤ s.B.o → (s.B.Γ.p i).2 ≤ (s.B.Γ.p s.B.a).2 + 3 * (s.clock : ℤ)) ∧ Beneath Ω₀ K₀ ((s.B.Γ.p s.B.a).2 + 3 * (s.clock : ℤ) + 6) u

variable {Ω : State c K Kf (lawI c K Kf Λ x W I) → Set (ℤ × ℤ)} {s t : State c K Kf (lawI c K Kf Λ x W I)} {u : Cell}

/-- `fitLost` with `FitsInZ` -/
def fitK (Ω : State c K Kf (lawI c K Kf Λ x W I) → Set (ℤ × ℤ)) (K₀ : Set Win.Step) (m : Model) (s : State c K Kf (lawI c K Kf Λ x W I)) : Set Cell :=
  {u | FitsInZ (Ω s) K₀ s.B u ∧ (Cell.Held m.e₀ u ∧ ∀ q ∈ K₀, q ∈ u.M) ∧ (s.ph = 7 → Cell.Closed m.e₀ u) ∧ u.Coarse ∧ (¬ s.start → ArmIn u.M s.mark.past.p s.mark.past.e) ∧ Moored u s.mark.lost (3 * c.n)}

theorem lost_K : fitLost Ω K₀ m s ⊆ fitK Ω K₀ m s := fun _ h => ⟨h.1.1.1.toZ, h.1.1.2.1, h.1.1.2.2, h.1.2.1, h.1.2.2, h.2⟩

/-- `Good` with `FitsInZ` -/
def GoodZ (Ω₀ : Set (ℤ × ℤ)) (K₀ : Set Win.Step) (e₀ : Win.Step) (n : ℝ) (A : Past) (B : Board) (L : Set (ℤ × ℤ)) (u : Cell) : Prop :=
  FitsInZ Ω₀ K₀ B u ∧ (Cell.Held e₀ u ∧ ∀ q ∈ K₀, q ∈ u.M) ∧ u.Coarse ∧ ArmIn u.M A.p A.e ∧ Moored u L (3 * n)

theorem K_good (ns : ¬ s.start) (h : u ∈ fitK Ω K₀ m s) : GoodZ (Ω s) K₀ m.e₀ c.n s.mark.past s.B s.mark.lost u := ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1 ns, h.2.2.2.2.2⟩
theorem good_K (p7 : t.ph ≠ 7) (o : Ω t ⊆ Ω₀) (h : GoodZ Ω₀ K₀ m.e₀ c.n t.mark.past t.B t.mark.lost u) : u ∈ fitK Ω K₀ m t := ⟨h.1.mono o, h.2.1, fun e => absurd e p7, h.2.2.1, fun _ => h.2.2.2.1, h.2.2.2.2⟩

/-- a move without coins: boards, memory, lost points -/
theorem over_K (ns : ¬ s.start) (p7 : t.ph ≠ 7) (hΩ : Ω t ⊆ Ω s) (G : GeoOver (Ω t) s.B t.B) (off : t.B.Off K₀) (l : s.mark.lost ⊆ t.mark.lost)
    (mem : ∀ i, i < t.mark.past.e → (i < s.mark.past.e ∧ t.mark.past.p i = s.mark.past.p i ∧ t.mark.past.p (i + 1) = s.mark.past.p (i + 1)) ∨ ∃ k, s.B.a ≤ k ∧ k < s.B.o ∧ t.mark.past.p i = s.B.Γ.p k ∧ t.mark.past.p (i + 1) = s.B.Γ.p (k + 1)) :
    fitK Ω K₀ m s ⊆ fitK Ω K₀ m t := fun u h => by
  refine ⟨h.1.over hΩ G off, h.2.1, fun e => absurd e p7, h.2.2.2.1, fun _ i hi => ?_, h.2.2.2.2.2.mono l⟩
  rcases mem i hi with ⟨i1, e, e'⟩ | ⟨k, k1, k2, e, e'⟩
  · rw [e, e']; exact h.2.2.2.2.1 ns i i1
  · rw [e, e']; exact edge_chain h.1.chain k1 k2

/-- **one unit, for a board, a memory and lost points that are named** (replaces `six_run`): the tries are a run, and every result fits again -/
theorem core_run (hK : WholeK K₀) {n : ℝ} {Z : Set Cell} {A : Past} {B : Board} {L : Set (ℤ × ℤ)} {fs : List ℝ} {Rs : Fin 7 → Board} (S : UnitSix Ω₀ K₀ m Z A B fs Rs) (hu : u ∈ Z) (G : GoodZ Ω₀ K₀ m.e₀ n A B L u) :
    m.ens.Run u (B.steps fs.length) fs (u.losts (B.steps fs.length)) (u.cuts (B.steps fs.length)) ∧ (∀ i : Fin 7, (i : ℕ) < fs.length → GoodZ Ω₀ K₀ m.e₀ n A (Rs i) (L ∪ {lostPt B i}) ((u.cuts (B.steps i)).lose (B.stepAt i))) ∧
      ∀ (k : ℕ) (h : B.o + k < B.n), B.Done fs.length k → GoodZ Ω₀ K₀ m.e₀ n A (B.go k h) L (u.cuts (B.steps fs.length)) := by
  obtain ⟨l6, two, room, opn, away, keep, num, loss, off, arm⟩ := S
  obtain ⟨F, ⟨Hd, inK⟩, co, ar, Mr⟩ := G
  have held : ∀ i, Cell.Held m.e₀ (u.cuts (B.steps i)) := fun i => Hd.mono (Cell.cuts_U _ _) fun x hx => (Cell.mem_cuts _ _).2 (Or.inl hx)
  have free : ∀ i, i < fs.length → (u.cuts (B.steps i)).Free m.e₀ (B.stepAt i) := fun i hi =>
    ⟨F.clear_unit hK inK (by omega) (fun i3 => two (by omega)) (room i hi).1 (room i hi).2 (opn u hu i hi), opn u hu i hi, fun T hT e => away u hu i hi m.e₀ (ends_self _) T e hT⟩
  have Mo := moored_unit co B l6 (fun h => two h) (fun i hi => ⟨(free i hi).tri, (free i hi).opn⟩) Mr
  refine ⟨Model.run m _ _ u (by simp [Board.steps]) fun i h1 h2 => ?_, fun i hi => ⟨F.lose (loss i hi) (off i hi), ⟨(held _).lose (away u hu i hi), fun x hx => ⟨(Cell.mem_cuts _ _).2 (Or.inl (inK x hx)), keep u hu i hi x hx⟩⟩, (co.cuts _ _).lose _,
    armIn_lose (armIn_cuts ar _) (arm u hu i hi), Mo.2 i hi⟩, fun k h D => ⟨F.done D, ⟨held _, fun x hx => (Cell.mem_cuts _ _).2 (Or.inl (inK x hx))⟩, co.cuts _ _, armIn_cuts ar _, Mo.1 _ le_rfl⟩⟩
  have tk : (B.steps fs.length).take i = B.steps i := by unfold Board.steps; rw [← List.map_take, List.take_range, min_eq_left h2.le]
  have gt : (B.steps fs.length)[i] = B.stepAt i := by simp [Board.steps]
  rw [tk, gt]
  exact ⟨free i h2, num u hu i h2⟩

/-- **THE fitting states** -/
def fitEnd (Ω : State c K Kf (lawI c K Kf Λ x W I) → Set (ℤ × ℤ)) (K₀ : Set Win.Step) (m : Model) (s : State c K Kf (lawI c K Kf Λ x W I)) : Set Cell :=
  {u | (u ∈ fitK Ω K₀ m s ∧ High (Ω s) K₀ s u) ∨ (s.Low ∧ (Cell.Held m.e₀ u ∧ ∀ q ∈ K₀, q ∈ u.M) ∧ u.Coarse)}

/-- projection 1 -/
theorem end_K (lo : ¬ s.Low) (h : u ∈ fitEnd Ω K₀ m s) : u ∈ fitK Ω K₀ m s := h.elim (fun q => q.1) fun q => absurd q.1 lo
/-- projection 2 -/
theorem end_high (lo : ¬ s.Low) (h : u ∈ fitEnd Ω K₀ m s) : High (Ω s) K₀ s u := h.elim (fun q => q.2) fun q => absurd q.1 lo
/-- **from phase 1 on nothing is new** -/
theorem end_eq (p : s.ph ≠ 0) : fitEnd Ω K₀ m s = fitK Ω K₀ m s := Set.ext fun _ => ⟨end_K fun q => p q.1, fun h => Or.inl ⟨h, fun q => absurd q p⟩⟩
theorem end_held (h : u ∈ fitEnd Ω K₀ m s) : Cell.Held m.e₀ u ∧ ∀ q ∈ K₀, q ∈ u.M := h.elim (fun q => q.1.2.1) fun q => q.2.1
theorem start_end (st : s.start) (h : u ∈ fitK Ω K₀ m s) : u ∈ fitEnd Ω K₀ m s := Or.inl ⟨h, fun _ ns => absurd st ns⟩

theorem round_not_low {s : State c K Kf Λ} (rd : Round s) : ¬ s.Low := fun lo => by
  have p0 : s.ph = 0 := lo.1
  have ao := s.B.a_le
  have t0 : s.tag s.B.a = 0 := by have := s.tag_le s.B.a le_rfl ao; omega
  have := (rd s.B.a le_rfl ao (by omega)).2
  rw [t0] at this
  exact absurd lo.2 (not_lt.mpr (by exact_mod_cast this))

theorem osc_end {h : ℝ} (hO : ∀ u, Cell.Held m.e₀ u → m.ens.Osc u h) : ∀ s, ∀ u ∈ fitEnd Ω K₀ m s, m.ens.Osc u h := fun _ u hu => hO u (end_held hu).1
theorem shut_end {h : ℝ} (hO : ∀ s, s.ph = 7 → ∀ u ∈ fitK Ω K₀ m s, m.ens.Osc u h) : ∀ s, s.ph = 7 → ∀ u ∈ fitEnd Ω K₀ m s, m.ens.Osc u h := fun s p u hu => hO s p u (by rwa [end_eq (by omega)] at hu)

theorem turn_end (h : TurnR c K Kf (lawI c K Kf Λ x W I) m.ens (fitK Ω K₀ m)) : TurnR c K Kf (lawI c K Kf Λ x W I) m.ens (fitEnd Ω K₀ m) := fun C s a1 a2 a3 a4 a5 a6 a7 a8 => by
  obtain ⟨D, q⟩ := h C s a1 a2 a3 a4 a5 a6 a7 a8
  refine ⟨D, fun i => ⟨(q i).1, fun v hv => ?_⟩⟩
  have p := (q i).1.ph
  rw [end_eq (by omega)]
  exact (q i).2 (end_K (round_not_low a6) hv)

theorem last_end (h : LastR c K Kf (lawI c K Kf Λ x W I) m.ens (fitK Ω K₀ m)) : LastR c K Kf (lawI c K Kf Λ x W I) m.ens (fitEnd Ω K₀ m) := fun C s a1 a2 a3 a4 a5 a6 a7 => by
  obtain ⟨D, q⟩ := h C s a1 a2 a3 a4 a5 a6 a7
  refine ⟨D, fun i => ⟨(q i).1, fun v hv => ?_⟩⟩
  have p := (q i).1.ph
  rw [end_eq (by omega)]
  exact (q i).2 (end_K (round_not_low a5) hv)

theorem close_end (h : CloseR c K Kf (lawI c K Kf Λ x W I) m.ens (fitK Ω K₀ m)) : CloseR c K Kf (lawI c K Kf Λ x W I) m.ens (fitEnd Ω K₀ m) := fun C s a1 a2 a3 a4 a5 a6 => by
  obtain ⟨D, u1, u2, u3⟩ := h C s a1 a2 a3 a4 a5 a6
  have ph : ∀ i, (D.next s i).ph ≠ 0 := fun i => by
    rcases u1 with ⟨-, k⟩ | ⟨k, -⟩
    · have := (k i).ph; omega
    · rcases (k i).2 with k | k
      · omega
      · have := k.ph; omega
  refine ⟨D, u1, u2, fun d hd v hv => u3 d (fun i p v hv => hd i p v (by rw [end_eq (ph i)]; exact hv)) v (by rwa [end_eq (by omega)] at hv)⟩

/-! ## 3. A unit keeps the height -/

theorem high_rows (M : UnitMove s t) (H : ∀ i, s.B.a ≤ i → i ≤ s.B.o → (s.B.Γ.p i).2 ≤ (s.B.Γ.p s.B.a).2 + 3 * (s.clock : ℤ)) :
    ∀ i, t.B.a ≤ i → i ≤ t.B.o → (t.B.Γ.p i).2 ≤ (t.B.Γ.p t.B.a).2 + 3 * (t.clock : ℤ) := fun i i1 i2 => by
  have on := t.B.o_lt
  have ta := M.a
  have base : t.B.Γ.p t.B.a = s.B.Γ.p s.B.a := move_base M.path
  have ck : (t.clock : ℤ) = s.clock + 1 := by rw [M.clock]; push_cast; ring
  rw [ck, base]
  rcases M.tag i i1 i2 with ⟨a, e, -⟩ | ⟨a, -⟩
  · rw [e]; have := H i (by omega) a; omega
  rcases Nat.lt_or_ge i (t.B.a + 3) with l | l
  · obtain ⟨k, rfl⟩ : ∃ k, i = t.B.a + k := ⟨i - t.B.a, by omega⟩
    have := t.B.Γ.rise t.B.a k (by omega)
    rw [base] at this; omega
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 3 := ⟨i - 3, by omega⟩
    have n := t.B.Γ.rise k 3 (by omega)
    rcases M.tag k (by omega) (by omega) with ⟨b, e, -⟩ | ⟨b, -⟩
    · have := H k (by omega) b
      rw [e] at n; push_cast at n; omega
    · omega

theorem step_row (B : Board) (j : ℕ) : ∃ Y e, e < 6 ∧ Win.stp (B.stepAt j).1 (B.stepAt j).2 ∈ fine Y e ∧ Y.2 ≤ (B.Γ.p B.o).2 + 1 ∧ (Y + U e).2 ≤ (B.Γ.p B.o).2 + 2 := by
  have d6 := dir6_lt (B.Γ.D B.o)
  have u1 := U_row _ d6
  have h : (B.Γ.p B.o + if j / 3 = 0 then 0 else u (B.Γ.D B.o)).2 ≤ (B.Γ.p B.o).2 + 1 := by
    rw [u_dir6]; split_ifs
    · change (B.Γ.p B.o).2 + 0 ≤ _; omega
    · change (B.Γ.p B.o).2 + (U (dir6 (B.Γ.D B.o))).2 ≤ _; omega
  refine ⟨_, _, d6, fine_iff.2 ⟨j % 3, Nat.mod_lt _ (by norm_num), rfl⟩, h, ?_⟩
  change (B.Γ.p B.o + if j / 3 = 0 then 0 else u (B.Γ.D B.o)).2 + (U (dir6 (B.Γ.D B.o))).2 ≤ _
  omega

theorem high_cuts (M : UnitMove s t) (st : ¬ s.start) (H : High Ω₀ K₀ s u) (n : ℕ) : High Ω₀ K₀ t (u.cuts (s.B.steps n)) ∧ High Ω₀ K₀ t ((u.cuts (s.B.steps n)).lose (s.B.stepAt n)) := by
  have key : t.ph = 0 → (∀ i, t.B.a ≤ i → i ≤ t.B.o → (t.B.Γ.p i).2 ≤ (t.B.Γ.p t.B.a).2 + 3 * (t.clock : ℤ)) ∧ Beneath Ω₀ K₀ ((t.B.Γ.p t.B.a).2 + 3 * (t.clock : ℤ) + 6) (u.cuts (s.B.steps n)) ∧
      Beneath Ω₀ K₀ ((t.B.Γ.p t.B.a).2 + 3 * (t.clock : ℤ) + 6) ((u.cuts (s.B.steps n)).lose (s.B.stepAt n)) := fun p => by
    obtain ⟨h1, h2⟩ := H (M.ph.symm.trans p) st
    have base : t.B.Γ.p t.B.a = s.B.Γ.p s.B.a := move_base M.path
    have ck : (t.clock : ℤ) = s.clock + 1 := by rw [M.clock]; push_cast; ring
    have fo := h1 s.B.o s.B.a_le le_rfl
    have b1 : Beneath Ω₀ K₀ ((t.B.Γ.p t.B.a).2 + 3 * (t.clock : ℤ) + 6) (u.cuts (s.B.steps n)) := by
      refine (h2.mono (by rw [base, ck]; omega)).cuts fun v hv => ?_
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv
      obtain ⟨Y, e, e6, q, y1, y2⟩ := step_row s.B j
      exact ⟨Y, e, e6, q, by rw [base, ck]; omega, by rw [base, ck]; omega⟩
    refine ⟨high_rows M h1, b1, b1.lose fun T hT => ?_⟩
    have q : T.1.2 - 3 * (s.B.Γ.p s.B.o).2 ≤ 11 := (near_win hT).2.2.1
    rw [base, ck]; omega
  exact ⟨fun p _ => ⟨(key p).1, (key p).2.1⟩, fun p _ => ⟨(key p).1, (key p).2.2⟩⟩

/-- **the field `runs` for THE fitting states**, from `UnitSix` for these states -/
theorem runs_end {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} (hK : WholeK K₀) (hΩ : ∀ s t : State c K Kf (lawI c K Kf Λ x W I), s.ph = 0 → t.ph = 0 → Ω s = Ω t)
    (H : ∀ (s : State c K Kf (lawI c K Kf Λ x W I)) (l : List ℕ) (T N : ℕ), s.ph ≤ 5 → ¬ s.start → s.B.Sound l T N → ∀ t : Fin 7 → State c K Kf (lawI c K Kf Λ x W I),
      (∀ i : Fin 7, ((i : ℕ) < (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → TrT ℓ Q s l N i (t i)) → ¬ s.Low →
        UnitSix (Ω s) K₀ m (fitEnd Ω K₀ m s) s.mark.past s.B ((Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).map fun f : ℕ => (f : ℝ) / 10000) (fun i => (t i).B) ∧ ∀ i : Fin 7, ((i : ℕ) < (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → Ω (t i) ⊆ Ω s) :
    RunsU c K Kf (lawI c K Kf Λ x W I) m.ens (fitEnd Ω K₀ m) ℓ (TrT ℓ Q) := by
  intro s l T N p st S t hT lo u hu
  have hh := end_high lo hu
  obtain ⟨R, small⟩ := H s l T N p st S t hT lo
  have L := losses_len ℓ (Pic.unitK ⟨true, l, 0⟩ N)
  have T6 := hT 6 (Or.inr rfl)
  have Ti := fun (i : Fin 7) (hi : (i : ℕ) < (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).length) => hT i (Or.inl hi)
  obtain ⟨r, r1, r2⟩ := core_run (L := s.mark.lost) (n := c.n) hK R hu (K_good st (end_K lo hu))
  have e : ((Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).map fun f : ℕ => (f : ℝ) / 10000).length = (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).length := List.length_map _
  have ph : ∀ i, UnitMove s (t i) → (t i).ph ≠ 7 := fun i M => by have := M.ph; omega
  rw [e] at r1 r2
  refine ⟨_, _, _, r, fun i hi => ?_, ?_⟩
  · have hi' : (i : ℕ) < (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).length := by rw [Cell.losts_length] at hi; simpa [Board.steps] using hi
    have i6 : i ≠ 6 := fun h => by rw [h] at hi'; change 6 < _ at hi'; omega
    obtain ⟨a, b, -⟩ := trT_record _ _ _ _ _ (Ti i hi')
    have M := (Ti i hi').2.1
    have tk : (s.B.steps ((Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).map fun f : ℕ => (f : ℝ) / 10000).length).take i = s.B.steps i := by unfold Board.steps; rw [← List.map_take, List.take_range, min_eq_left (by rw [e]; exact hi'.le)]
    rw [Cell.losts_get, tk, show (s.B.steps ((Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).map fun f : ℕ => (f : ℝ) / 10000).length)[(i : ℕ)]'(by rw [Cell.losts_length] at hi; exact hi) = s.B.stepAt i by simp [Board.steps]]
    refine Or.inl ⟨good_K (ph i M) (small i (Or.inl hi')) (by rw [a, b i6]; exact r1 i hi'), fun q0 ns => ?_⟩
    rw [hΩ (t i) s q0 (M.ph.symm.trans q0)]; exact (high_cuts M st hh i).2 q0 ns
  · obtain ⟨a, -, b⟩ := trT_record _ _ _ _ _ T6
    have M := T6.2.1
    obtain ⟨k, h, D, eB⟩ := T6.2.2.2 rfl
    refine Or.inl ⟨good_K (ph 6 M) (small 6 (Or.inr rfl)) (by rw [a, b rfl, eB, e]; exact r2 k h D), fun q0 ns => ?_⟩
    rw [hΩ (t 6) s q0 (M.ph.symm.trans q0)]; exact (high_cuts M st hh _).1 q0 ns

/-! ## 4. Without this `FailR` is false -/

/-- **`FailR` is FALSE for `fitArm`** (so `plain_half_E` with `fitArm` has a false premise) as soon as the law has a failed try that began at the first node of `K'` with `x = 1`, and a state of the model that fits it: every later start lies in the same row or lower, and the first edge of the old chain
is cut in its row -/
theorem failR_false (k : KLine x w) {a : ℕ} (xa : x a = 1) (xb : x (a - 1) = 0) (ea : s.B.Γ.p s.B.a = kn x a) (fa : (ruleOf (Coins.still _)).failed c s) (D : s.B.Γ.D s.B.a = 0) (ao : s.B.a < s.B.o) (hK : ∀ e ∈ K₀, e.2 ≠ 0)
    (hΩ : ∀ t, kn x a ∈ Ω t ∧ kn x a + U 0 ∈ Ω t) (hu : u ∈ fitArm Ω K₀ m s) : ¬ FailR c K Kf (lawI c K Kf Λ x W I) m.ens (fitArm Ω K₀ m) := fun F => by
  obtain ⟨C, h⟩ := F (Coins.still _) s fa
  obtain ⟨t1, -, -, t4, t5⟩ := h 0
  generalize C.next s 0 = t at t1 t4 t5
  have v := t5 hu
  obtain ⟨b, -, eb⟩ := t.legal.1.2.1 t1
  obtain ⟨b1, b2, b3⟩ := t.legal.2.1 t1
  rw [eb] at b1
  have b1 : 1 ≤ x b := b1
  have ab : a ≤ b := by
    by_contra q
    have := (k.lip b (a - 1 - b)).1
    rw [show b + (a - 1 - b) = a - 1 by omega] at this
    omega
  have al := t.B.a_le
  have on := t.B.o_lt
  have row : (t.B.Γ.p 0).2 = -(b : ℤ) := (((bare_row b3 t.B.a (by omega))).symm.trans (congrArg Prod.snd eb))
  have mem : Win.stp (org (kn x a) 0 0) 0 ∈ fine (kn x a) 0 := fine_iff.2 ⟨0, by norm_num, rfl⟩
  have cutm : Win.stp (org (kn x a) 0 0) 0 ∈ u.M := hu.1.1.chain _ ⟨s.B.a, le_rfl, ao, Or.inl (by rw [D, ea]; exact mem)⟩
  rcases (bare_beneath b3 b2 v.1.1.toZ).cut _ 0 (by norm_num) (hΩ t).1 (hΩ t).2 _ mem cutm with q | q
  · exact hK _ q (by rw [stp0])
  · have q : -(a : ℤ) < _ := q.1
    rw [row] at q; omega
end

end KagomeFront

#print axioms KagomeFront.runs_end
#print axioms KagomeFront.failR_false
