/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.FitsSome

/-! # A completed unit: what `UnitIn.win` may ask for, and what it may not

**`three_units`: the clause `UnitIn` of `LeftZ` (AssembledZ.lean) contradicts the real process.**  `TrI` says of the result `6` only that the board went on by SOME number of edges; so the state after three completed units
in a row is also an allowed result of the first one, and `UnitIn.win` asks that six cut steps make a chain that is three edges longer.
**`Board.Done`**: the right field: how many edges go with three or six cut steps (table in Success.lean).  **`FitsIn.done`**: with it `win` is a THEOREM, for every region and every model.
**`GeoOver`, `FitsIn.over`, `over_in`**: the moves without coins (`Goes.turn`, `.last`, `.fail`) from ONE statement about two boards. -/

namespace KagomeFront

open Win Pic

/-- **three or six steps are cut: how many edges the chain grows**: one straight edge; two straight edges and no corner behind them; or one edge and its overshoot at a corner -/
def Board.Done (B : Board) (len m : ℕ) : Prop := (len = 3 ∧ m = 1 ∧ B.Γ.D (B.o + 1) = B.Γ.D B.o) ∨ (len = 6 ∧ m = 2 ∧ B.Γ.D (B.o + 1) = B.Γ.D B.o ∧ B.Γ.D (B.o + 2) = B.Γ.D (B.o + 1)) ∨
  (len = 6 ∧ m = 1 ∧ B.Γ.D (B.o + 1) ≠ B.Γ.D B.o)

section boards

variable {B : Board} {m : ℕ} {h : B.o + m < B.n}

theorem chain_go {s : Win.Step} (k : s ∈ B.chainCut) : s ∈ (B.go m h).chainCut := by
  obtain ⟨k, k1, k2, e⟩ := k
  exact ⟨k, k1, Nat.lt_of_lt_of_le k2 (Nat.le_add_right _ _), e⟩

theorem right_go {v : ℤ × ℤ} (k : B.Right v) : (B.go m h).Right v := by
  obtain ⟨y, y1, y2, F⟩ := k
  exact ⟨y, y1, y2.trans (Nat.le_add_right _ _), F⟩

theorem edge_go {X : ℤ × ℤ} {d : ℕ} (k : B.ChainEdge X d) : (B.go m h).ChainEdge X d := by
  obtain ⟨k, k1, k2, e⟩ := k
  exact ⟨k, k1, Nat.lt_of_lt_of_le k2 (Nat.le_add_right _ _), e⟩

theorem side_go (m1 : 1 ≤ m) {v : ℤ × ℤ} (k : B.OnSide v) : (B.go m h).OnSide v := by
  rcases k with k | ⟨k, k1, e, k2⟩
  · exact Or.inl (right_go k)
  · refine Or.inr ⟨k, k1, e, Or.inl ?_⟩
    change k < B.o + m
    rcases k2 with k2 | ⟨k2, -⟩ <;> omega

theorem given_go (m1 : 1 ≤ m) {s : Win.Step} (k : B.Given s) : (B.go m h).Given s := by
  obtain ⟨X, d, d6, e, a, b⟩ := k
  exact ⟨X, d, d6, e, side_go m1 a, right_go b⟩

theorem plans_go {X : ℤ × ℤ} {d : ℕ} (k : (B.go m h).Plans X d) : B.Plans X d := by
  obtain ⟨k, k1, k2, e⟩ := k
  exact ⟨k, (Nat.le_add_right _ _).trans k1, k2, e⟩

/-- the steps of the first edge (`j = 0`) and of the second one (`j = 1`) are steps of the unit -/
theorem mem_steps {j len : ℕ} (hl : 3 * j + 3 ≤ len) {s : Win.Step} (k : s ∈ fine (B.Γ.p B.o + if j = 0 then 0 else u (B.Γ.D B.o)) (dir6 (B.Γ.D B.o))) : ∃ v ∈ B.steps len, s = Win.stp v.1 v.2 := by
  have key : ∀ r, r < 3 → s = Win.stp (org (B.Γ.p B.o + if j = 0 then 0 else u (B.Γ.D B.o)) (dir6 (B.Γ.D B.o)) r) (dir6 (B.Γ.D B.o)) → ∃ v ∈ B.steps len, s = Win.stp v.1 v.2 := fun r hr e => by
    refine ⟨B.stepAt (3 * j + r), List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩, ?_⟩
    rw [e]; unfold Board.stepAt
    rw [show (3 * j + r) / 3 = j by omega, show (3 * j + r) % 3 = r by omega]
  simp only [fine, List.mem_cons, List.not_mem_nil, or_false] at k
  rcases k with k | k | k
  exacts [key 0 (by omega) k, key 1 (by omega) k, key 2 (by omega) k]

/-- and no others -/
theorem steps_mem {len : ℕ} {v : Try} (k : v ∈ B.steps len) : ∃ i, i < len ∧ Win.stp v.1 v.2 ∈ fine (B.Γ.p B.o + if i / 3 = 0 then 0 else u (B.Γ.D B.o)) (dir6 (B.Γ.D B.o)) := by
  obtain ⟨i, i1, rfl⟩ := List.mem_map.1 k
  refine ⟨i, List.mem_range.1 i1, ?_⟩
  have t3 : i % 3 < 3 := Nat.mod_lt _ (by decide)
  unfold Board.stepAt
  generalize i % 3 = r at t3
  simp only [fine, List.mem_cons, List.not_mem_nil, or_false]
  interval_cases r <;> simp

theorem next_node (h1 : B.o < B.n) : B.Γ.p (B.o + 1) = B.Γ.p B.o + u (B.Γ.D B.o) := B.Γ.step _ h1

theorem Cell.Open.cuts {z : Cell} {X : ℤ × ℤ} {d : ℕ} (k : z.Open X d) (ws : List Try) : (z.cuts ws).Open X d := fun i hi =>
  (k i hi).mono (z' := (z.cuts ws).add (own X d i)) (Cell.cuts_U _ _) fun s hs => hs.elim (fun q => Or.inl ((Cell.mem_cuts _ _).2 (Or.inl q))) Or.inr

/-- **`win`: after a completed unit a fitting state fits again**; no model, no `K'`, no `e_0`, every region -/
theorem FitsIn.done {Ω : Set (ℤ × ℤ)} {K₀ : Set Win.Step} {z : Cell} {len : ℕ} (F : FitsIn Ω K₀ B z) (D : B.Done len m) : FitsIn Ω K₀ (B.go m h) (z.cuts (B.steps len)) := by
  have on := B.o_lt
  have m1 : 1 ≤ m := by rcases D with ⟨-, a, -⟩ | ⟨-, a, -⟩ | ⟨-, a, -⟩ <;> omega
  have e0 : B.Γ.p B.o + (if (0 : ℕ) = 0 then 0 else u (B.Γ.D B.o)) = B.Γ.p B.o := by simp
  have e1 : B.Γ.p B.o + (if (1 : ℕ) = 0 then 0 else u (B.Γ.D B.o)) = B.Γ.p (B.o + 1) := by simp [next_node on]
  refine ⟨fun s k => (Cell.mem_cuts _ _).2 ?_, fun X d d6 o1 o2 s hf hs => ?_, fun _ _ e => ?_, fun X d p o1 o2 => (F.clear X d (plans_go p) o1 o2).cuts _, fun X d d6 o1 o2 q => ?_⟩
  · obtain ⟨k, k1, k2, e⟩ := k
    have k2 : k < B.o + m := k2
    have e : s ∈ fine (B.Γ.p k) (dir6 (B.Γ.D k)) ∨ B.Γ.D (k + 1) ≠ B.Γ.D k ∧ s ∈ fine (B.Γ.p (k + 1)) (dir6 (B.Γ.D k)) := e
    rcases Nat.lt_or_ge k B.o with c | c
    · exact Or.inl (F.chain s ⟨k, k1, c, e⟩)
    right
    rcases D with ⟨rfl, rfl, d1⟩ | ⟨rfl, rfl, d1, d2⟩ | ⟨rfl, rfl, d1⟩
    · obtain rfl : k = B.o := by omega
      rcases e with e | ⟨e, -⟩
      · exact mem_steps (j := 0) (by norm_num) (by rw [e0]; exact e)
      · exact absurd d1 e
    · obtain rfl | rfl : k = B.o ∨ k = B.o + 1 := by omega
      · rcases e with e | ⟨e, -⟩
        · exact mem_steps (j := 0) (by norm_num) (by rw [e0]; exact e)
        · exact absurd d1 e
      · rcases e with e | ⟨e, -⟩
        · exact mem_steps (j := 1) (by norm_num) (by rw [e1, ← d1]; exact e)
        · exact absurd d2 e
    · obtain rfl : k = B.o := by omega
      rcases e with e | ⟨-, e⟩
      · exact mem_steps (j := 0) (by norm_num) (by rw [e0]; exact e)
      · exact mem_steps (j := 1) (by norm_num) (by rw [e1]; exact e)
  · rcases (Cell.mem_cuts _ _).1 hs with q | ⟨v, v1, rfl⟩
    · rcases F.only X d d6 o1 o2 s hf q with q | q | q
      exacts [Or.inl (chain_go q), Or.inr (Or.inl q), Or.inr (Or.inr (given_go m1 q))]
    · left
      obtain ⟨i, i1, e⟩ := steps_mem v1
      by_cases c : i / 3 = 0
      · rw [if_pos c, add_zero] at e
        exact ⟨B.o, B.a_le, by change B.o < B.o + m; omega, Or.inl e⟩
      · rw [if_neg c, ← next_node on] at e
        rcases D with ⟨rfl, rfl, d1⟩ | ⟨rfl, rfl, d1, d2⟩ | ⟨rfl, rfl, d1⟩
        · omega
        · exact ⟨B.o + 1, B.a_le.trans (Nat.le_succ _), by change B.o + 1 < B.o + 2; omega, Or.inl (by change _ ∈ fine (B.Γ.p (B.o + 1)) (dir6 (B.Γ.D (B.o + 1))); rw [d1]; exact e)⟩
        · exact ⟨B.o, B.a_le, by change B.o < B.o + 1; omega, Or.inr ⟨d1, e⟩⟩
  · exfalso
    have e : B.Γ.D (B.o + m) = B.Γ.D (B.o + m - 1) + 2 := e
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have := B.right (B.o + j) (Nat.le_add_right _ _) (by omega)
    rw [show B.o + (j + 1) - 1 = B.o + j by omega, show B.o + (j + 1) = B.o + j + 1 by omega] at e
    omega
  · have q' : ¬ z.Open X d := fun k => q (k.cuts _)
    rcases F.right X d d6 o1 o2 q' with k | k | k
    exacts [Or.inl (right_go k), Or.inr (Or.inl (right_go k)), Or.inr (Or.inr (edge_go k))]

end boards

/-- three completed units in a row, for the boards -/
theorem board_three {B₀ B₁ B₂ B₃ : Board} (e1 : ∃ m h, B₁ = B₀.go m h) (e2 : ∃ m h, B₂ = B₁.go m h) (e3 : ∃ m h, B₃ = B₂.go m h) (l1 : B₀.o < B₁.o) (l2 : B₁.o < B₂.o) (l3 : B₂.o < B₃.o) {len : ℕ} (hl : len ≤ 6) :
    (∃ m h, B₃ = B₀.go m h) ∧ (∀ s ∈ B₀.chainCut, s ∈ B₂.chainCut) ∧ (∀ v ∈ B₀.steps len, Win.stp v.1 v.2 ∈ B₂.chainCut) ∧ Win.stp (B₂.stepAt 0).1 (B₂.stepAt 0).2 ∈ B₃.chainCut ∧ B₂.Γ.D B₂.o ≠ B₂.Γ.D (B₂.o - 1) + 2 := by
  obtain ⟨m, h, rfl⟩ := e1
  obtain ⟨m', h', rfl⟩ := e2
  obtain ⟨m'', h'', rfl⟩ := e3
  have on := B₀.o_lt
  have l1 : B₀.o < B₀.o + m := l1
  have l2 : B₀.o + m < B₀.o + m + m' := l2
  have l3 : B₀.o + m + m' < B₀.o + m + m' + m'' := l3
  have h'' : B₀.o + m + m' + m'' < B₀.n := h''
  refine ⟨⟨m + m' + m'', by omega, ?_⟩, fun s k => chain_go (chain_go k), fun v k => ?_, ?_, fun e => ?_⟩
  · simp only [Board.go, Nat.add_assoc]
  · obtain ⟨i, i1, e⟩ := steps_mem k
    by_cases c : i / 3 = 0
    · rw [if_pos c, add_zero] at e
      exact ⟨B₀.o, B₀.a_le, by change B₀.o < B₀.o + m + m'; omega, Or.inl e⟩
    · rw [if_neg c, ← next_node on] at e
      by_cases c' : B₀.Γ.D (B₀.o + 1) = B₀.Γ.D B₀.o
      · exact ⟨B₀.o + 1, B₀.a_le.trans (Nat.le_succ _), by change B₀.o + 1 < B₀.o + m + m'; omega, Or.inl (by change _ ∈ fine (B₀.Γ.p (B₀.o + 1)) (dir6 (B₀.Γ.D (B₀.o + 1))); rw [c']; exact e)⟩
      · exact ⟨B₀.o, B₀.a_le, by change B₀.o < B₀.o + m + m'; omega, Or.inr ⟨c', e⟩⟩
  · refine ⟨B₀.o + m + m', by have := B₀.a_le; change B₀.a ≤ _; omega, by change _ < B₀.o + m + m' + m''; omega, Or.inl ?_⟩
    have := steps_mem (B := (B₀.go m h).go m' h') (len := 1) (v := ((B₀.go m h).go m' h').stepAt 0) (List.mem_map.2 ⟨0, by simp, rfl⟩)
    obtain ⟨i, i1, e⟩ := this
    obtain rfl : i = 0 := by omega
    rw [if_pos (by norm_num), add_zero] at e
    exact e
  · have e : B₀.Γ.D (B₀.o + m + m') = B₀.Γ.D (B₀.o + m + m' - 1) + 2 := e
    obtain ⟨j, rfl⟩ : ∃ j, m' = j + 1 := ⟨m' - 1, by omega⟩
    have := B₀.right (B₀.o + m + j) (by omega) (by omega)
    rw [show B₀.o + m + (j + 1) - 1 = B₀.o + m + j by omega, show B₀.o + m + (j + 1) = B₀.o + m + j + 1 by omega] at e
    omega

section states

variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {W : ℤ} {I : Inv} {m : Model} {K₀ : Set Win.Step} {R : ℤ} {ℓ : Gen.Line} {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop}

/-- **one completed unit of the real process**, as `UnitN` (`unit_I`) gives it: the premises of the clause `UnitIn` of `LeftZ`, and the front has gone on.  `t`: the seven results -/
structure RealUnit (ℓ : Gen.Line) (Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop) (s : State c K Kf (lawI c K Kf Λ x W I)) (t : Fin 7 → State c K Kf (lawI c K Kf Λ x W I)) : Prop where
  ph : s.ph ≤ 5
  start : ¬ s.start
  low : ¬ s.Low
  on : s.B.o < (t 6).B.o
  tr : ∃ l T N, s.B.Sound l T N ∧ ∀ i : Fin 7, ((i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → TrI id Q s l N i (t i)

/-- **THE CLAUSE `UnitIn` OF `LeftZ` CANNOT HOLD**: it contradicts three completed units in a row of the real process, for every region, every `K₀`, every model -/
theorem three_units {Ω : State c K Kf (lawI c K Kf Λ x W I) → Set (ℤ × ℤ)} (hΩ : ∀ s, Ω s ⊆ ball R) (held : Cell.Held m.e₀ ⟨outside R, K₀⟩)
    (H : ∀ (s : State c K Kf (lawI c K Kf Λ x W I)) (l : List ℕ) (T N : ℕ), s.ph ≤ 5 → ¬ s.start → s.B.Sound l T N → ∀ t : Fin 7 → State c K Kf (lawI c K Kf Λ x W I),
      (∀ i : Fin 7, ((i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → TrI id Q s l N i (t i)) → ¬ s.Low → UnitIn Ω K₀ m s (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)) t)
    {s : State c K Kf (lawI c K Kf Λ x W I)} {t t' t'' : Fin 7 → State c K Kf (lawI c K Kf Λ x W I)} (str : s.B.Γ.D s.B.o ≠ s.B.Γ.D (s.B.o - 1) + 2)
    (r0 : RealUnit ℓ Q s t) (r1 : RealUnit ℓ Q (t 6) t') (r2 : RealUnit ℓ Q (t' 6) t'') : False := by
  classical
  obtain ⟨l, T, N, S, a⟩ := r0.tr
  obtain ⟨l', T', N', -, a'⟩ := r1.tr
  obtain ⟨l'', T'', N'', S'', a''⟩ := r2.tr
  obtain ⟨p1, -, g1⟩ := a 6 (Or.inr rfl)
  obtain ⟨p2, -, g2⟩ := a' 6 (Or.inr rfl)
  obtain ⟨p3, -, g3⟩ := a'' 6 (Or.inr rfl)
  obtain ⟨q1, g1⟩ := g1 rfl
  obtain ⟨q2, g2⟩ := g2 rfl
  obtain ⟨q3, g3⟩ := g3 rfl
  have len : (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ≤ 6 := by rcases losses_len ℓ (unitK ⟨true, l, 0⟩ N) with e | e <;> omega
  have len'' : 0 < (Gen.losses ℓ (unitK ⟨true, l'', 0⟩ N'')).length := by rcases losses_len ℓ (unitK ⟨true, l'', 0⟩ N'') with e | e <;> omega
  obtain ⟨b1, b2, b3, b4, b5⟩ := board_three g1 g2 g3 r0.on r1.on r2.on len
  have H0 := H s l T N r0.ph r0.start S (fun i => if i = 6 then t'' 6 else t i) (fun i hi => by
    by_cases c6 : i = 6
    · subst c6
      rw [if_pos rfl]
      exact ⟨p3.trans (p2.trans p1), fun h => absurd rfl h, fun _ => ⟨q3.trans (q2.trans q1), b1⟩⟩
    · rw [if_neg c6]; exact a i hi) r0.low
  have H2 := H (t' 6) l'' T'' N'' r2.ph r2.start S'' t'' a'' r2.low
  have u0 := chain_in (m := m) (K₀ := K₀) (R := R) (Ω := Ω) s (by have := r0.ph; omega) (hΩ s) held fun e => absurd e str
  have u2 := chain_in (m := m) (K₀ := K₀) (R := R) (Ω := Ω) (t' 6) (by have := r2.ph; omega) (hΩ _) held fun e => absurd e b5
  have w := (H0.win _ u0).chain _ (by simpa using b4)
  refine H2.opn _ u2 0 len'' ((Cell.mem_cuts _ _).2 (Or.inl ?_))
  rcases (Cell.mem_cuts _ _).1 w with (w | w) | ⟨v, v1, v2⟩
  · exact Or.inl w
  · exact Or.inr (b2 _ w)
  · rw [v2]; exact Or.inr (b3 v v1)

end states

/-! ## The moves without coins -/

/-- **What a move without coins asks of the two boards** (`Ω`: the nodes that count AFTER the move): the chain is not longer; what was cut or given up before is on the chain or on the right side now; the new plan does not
touch what may be lost; what may be lost has an end on the new right side -/
structure GeoOver (Ω : Set (ℤ × ℤ)) (B t : Board) : Prop where
  chain : ∀ s ∈ t.chainCut, s ∈ B.chainCut
  only : ∀ X d, d < 6 → X ∈ Ω → X + U d ∈ Ω → ∀ s ∈ fine X d, s ∈ B.chainCut ∨ B.Given s → s ∈ t.chainCut ∨ t.Given s
  whole : t.Γ.D t.o = t.Γ.D (t.o - 1) + 2 → (∀ s ∈ fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∈ B.chainCut) ∨ ∀ s ∈ fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∉ B.chainCut ∧ ¬ B.Given s
  new : ∀ X d, t.Plans X d → X ∈ Ω → X + U d ∈ Ω → ¬ B.Right X ∧ ¬ B.Right (X + U d) ∧ ¬ B.ChainEdge X d
  other : ∀ X d, d < 6 → X ∈ Ω → X + U d ∈ Ω → B.Right X ∨ B.Right (X + U d) ∨ B.ChainEdge X d → t.Right X ∨ t.Right (X + U d) ∨ t.ChainEdge X d

/-- **a fitting state goes over** -/
theorem FitsIn.over {Ω Ω' : Set (ℤ × ℤ)} {K₀ : Set Win.Step} {B t : Board} {z : Cell} (F : FitsIn Ω K₀ B z) (hΩ : Ω' ⊆ Ω) (G : GeoOver Ω' B t) (off : t.Off K₀) : FitsIn Ω' K₀ t z where
  chain s k := F.chain s (G.chain s k)
  only X d d6 o1 o2 s hf hs := by
    rcases F.only X d d6 (hΩ o1) (hΩ o2) s hf hs with k | k | k
    · exact (G.only X d d6 o1 o2 s hf (Or.inl k)).imp id Or.inr
    · exact Or.inr (Or.inl k)
    · exact (G.only X d d6 o1 o2 s hf (Or.inr k)).imp id Or.inr
  whole o1 o2 e := (G.whole e).imp (fun h s hs => F.chain s (h s hs)) fun h s hs q => by
    rcases F.only _ _ (dir6_lt _) (hΩ o1) (hΩ o2) s hs q with k | k | k
    exacts [(h s hs).1 k, off e s hs k, (h s hs).2 k]
  clear X d p o1 o2 := by
    have d6 : d < 6 := by obtain ⟨k, -, -, e, -⟩ := p; rw [e]; exact dir6_lt _
    obtain ⟨a, b, e⟩ := G.new X d p o1 o2
    by_contra q
    rcases F.right X d d6 (hΩ o1) (hΩ o2) q with k | k | k
    exacts [a k, b k, e k]
  right X d d6 o1 o2 q := G.other X d d6 o1 o2 (F.right X d d6 (hΩ o1) (hΩ o2) q)

/-- **the form that `Goes.turn`, `Goes.last`, `Goes.fail` need** -/
theorem over_in {c : Params} {K Kf : ℝ} {Λ : Law} {Ω : State c K Kf Λ → Set (ℤ × ℤ)} {K₀ : Set Win.Step} {m : Model} {s t : State c K Kf Λ} (p7 : t.ph ≠ 7) (hΩ : Ω t ⊆ Ω s) (G : GeoOver (Ω t) s.B t.B) (off : t.B.Off K₀) :
    fitZin Ω K₀ m s ⊆ fitZin Ω K₀ m t := fun _ hu => ⟨hu.1.over hΩ G off, hu.2.1, fun e => absurd e p7⟩

end KagomeFront

#print axioms KagomeFront.FitsIn.done
#print axioms KagomeFront.three_units
#print axioms KagomeFront.over_in
