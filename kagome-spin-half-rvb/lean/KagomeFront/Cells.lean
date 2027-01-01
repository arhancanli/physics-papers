/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.CutSteps
import KagomeFront.RealSteps

/-! # The states `(U, M)` of Section 5.1 on the lattice, and what one try reveals

`Cell`: lost triangles `U` and cut steps `M`.  `Reach`: the window of a step when `M` is cut (`win_iff`: the window of Window.lean).  `Cell.Free`: the premises of Lemma 5.1.  `Cell.lose`: `(U ∪ X, M without the steps inside X)`.
**What a try looks at is its window and nothing else**; the next tries look only at triangles that are not lost: `Clear.lose` (a window that does not touch the lost cell is the same after the loss, although `M` has lost the steps inside
the cell), `Clear.cut` (cutting makes windows smaller).  `apart_of_allowed`: `Allowed` (Lemma 6.1) gives the premise.  `Model`: Lemma 5.1 as a hypothesis about the ratios; `Model.ens`: the `Ensemble` of Real.lean.
`FitsB`: which states of the model fit a board; `QFit`: what the loss of a step asks of the new board, in the form of `Legalises`; `real_unit_fit`: with it the coins of a unit are real. -/

namespace KagomeFront

open Win

/-- a try: the step from the fine point `w.1` in the direction `w.2 < 6` -/
abbrev Try := (ℤ × ℤ) × ℕ

/-- the patch of the step from `p` in the direction `d` -/
def Near (p : ℤ × ℤ) (d : ℕ) (T : Tri) : Prop := ((T.1.1 - p.1, T.1.2 - p.2), T.2) ∈ patch d

/-- **the window** of the step from `p` in the direction `d` when the steps `M` are cut (Section 2.3) -/
inductive InWin (M : Set Win.Step) (p : ℤ × ℤ) (d : ℕ) : Tri → Prop
  | seed (T : Tri) : Near p d T → Win.stp p d ∈ sides T → InWin M p d T
  | pass (T T' : Tri) (s : Win.Step) : InWin M p d T → s ∈ sides T → s ∉ M → s ∈ sides T' → Near p d T' → InWin M p d T'

theorem win_iff {M : List Win.Step} {X : ℤ × ℤ} {d t : ℕ} {T : Tri} : Win.Win M X d t T ↔ InWin {s | Win.Cut M X d t s} (org X d t) d T := by
  constructor
  · intro w
    induction w with
    | seed T a b => exact .seed T a b
    | pass T T' s _ a b c e ih => exact .pass T T' s ih a b c e
  · intro w
    induction w with
    | seed T a b => exact .seed T a b
    | pass T T' s _ a b c e ih => exact .pass T T' s ih a b c e

theorem InWin.mono {M M' : Set Win.Step} (h : ∀ s ∈ M, s ∈ M') {p : ℤ × ℤ} {d : ℕ} {T : Tri} (w : InWin M' p d T) : InWin M p d T := by
  induction w with
  | seed T a b => exact .seed T a b
  | pass T T' s _ a b c e ih => exact .pass T T' s ih a (fun k => b (h s k)) c e

/-- a state `(U, M)`; the triangles outside of the region `B` of the text belong to `U` from the beginning -/
structure Cell where
  U : Set Tri
  M : Set Win.Step

namespace Cell

/-- the window of `w` in the state `z` -/
def win (z : Cell) (w : Try) : Set Tri := {T | InWin z.M w.1 w.2 T}
/-- more steps are cut -/
def add (z : Cell) (E : Set Win.Step) : Cell := ⟨z.U, z.M ∪ E⟩
/-- `(U, M + w)` -/
def cut (z : Cell) (w : Try) : Cell := ⟨z.U, insert (Win.stp w.1 w.2) z.M⟩
/-- `(U ∪ X, M without the steps inside X)`: a step stays cut if one of its triangles is not in `X` -/
def lose (z : Cell) (w : Try) : Cell := ⟨z.U ∪ z.win w, {s | s ∈ z.M ∧ ∃ T, s ∈ sides T ∧ T ∉ z.win w}⟩
def cuts (z : Cell) (ws : List Try) : Cell := ws.foldl cut z
/-- the states after the loss of the first, second, ... step -/
def losts : Cell → List Try → List Cell
  | _, [] => []
  | z, w :: ws => z.lose w :: (z.cut w).losts ws

/-- the window has no triangle and no uncut step in common with the lost cells -/
structure Clear (z : Cell) (w : Try) : Prop where
  tri : ∀ T ∈ z.win w, T ∉ z.U
  step : ∀ T ∈ z.win w, ∀ T' ∈ z.U, ∀ s, s ∈ sides T → s ∈ sides T' → s ∈ z.M

/-- **the premises of Lemma 5.1** for the step `w` in the state `z` (only the number `f(X) ≤ f < 1` is missing) -/
structure Free (e₀ : Win.Step) (z : Cell) (w : Try) : Prop extends Clear z w where
  opn : Win.stp w.1 w.2 ∉ z.M
  away : ∀ T ∈ z.win w, e₀ ∉ sides T

/-- the window of `w'`, when `E` is cut too, does not touch the window of `w` in the state `z` -/
def Apart (z : Cell) (w : Try) (E : Set Win.Step) (w' : Try) : Prop :=
  (∀ T ∈ (z.add E).win w', T ∉ z.win w) ∧ ∀ T ∈ (z.add E).win w', ∀ T' ∈ z.win w, ∀ s, s ∈ sides T → s ∈ sides T' → s ∈ z.M ∪ E

variable {z : Cell} {w w' : Try} {E : Set Win.Step}

theorem Clear.mono {z' : Cell} (h : z.Clear w) (hU : z'.U = z.U) (hM : ∀ s ∈ z.M, s ∈ z'.M) : z'.Clear w :=
  ⟨fun T hT => by rw [hU]; exact h.tri T (InWin.mono hM hT), fun T hT T' hT' s a b => hM s (h.step T (InWin.mono hM hT) T' (by rw [← hU]; exact hT') s a b)⟩

/-- cutting a step makes windows smaller -/
theorem Clear.cut (h : z.Clear w') : (z.cut w).Clear w' := h.mono rfl fun _ hs => Set.mem_insert_of_mem _ hs

/-- the steps inside the lost cell are gone, but a window that does not touch the cell does not see this -/
theorem win_lose (a : z.Apart w E w') {T : Tri} (h : T ∈ ((z.lose w).add E).win w') : T ∈ (z.add E).win w' := by
  change InWin _ _ _ _ at h
  change InWin _ _ _ _
  induction h with
  | seed T a b => exact .seed T a b
  | pass T T' s _ b c e g ih =>
    refine .pass T T' s ih b (fun hm => c ?_) e g
    rcases hm with hm | hm
    · exact Or.inl ⟨hm, T, b, a.1 T ih⟩
    · exact Or.inr hm

/-- **What a loss reveals does not disturb the next tries:** if the window of `w'` was clear and does not touch the cell that is lost now, it is clear afterwards. -/
theorem Clear.lose (h : (z.add E).Clear w') (a : z.Apart w E w') : ((z.lose w).add E).Clear w' where
  tri T hT hU := by
    have k := win_lose a hT
    rcases hU with hU | hU
    · exact h.tri T k hU
    · exact a.1 T k hU
  step T hT T' hU s b c := by
    have k := win_lose a hT
    have e : s ∈ z.M ∪ E := by
      rcases hU with hU | hU
      · exact h.step T k T' hU s b c
      · exact a.2 T k T' hU s b c
    rcases e with e | e
    · exact Or.inl ⟨e, T, b, a.1 T k⟩
    · exact Or.inr e

theorem cuts_U : ∀ (ws : List Try) (z : Cell), (z.cuts ws).U = z.U
  | [], _ => rfl
  | w :: ws, z => cuts_U ws (z.cut w)

theorem mem_cuts {s : Win.Step} : ∀ (ws : List Try) (z : Cell), s ∈ (z.cuts ws).M ↔ s ∈ z.M ∨ ∃ w ∈ ws, s = Win.stp w.1 w.2
  | [], z => by simp [cuts]
  | w :: ws, z => by
    have := mem_cuts (s := s) ws (z.cut w)
    change s ∈ ((z.cut w).cuts ws).M ↔ _
    rw [this]
    change (s = _ ∨ s ∈ z.M) ∨ _ ↔ _
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

theorem losts_length : ∀ (ws : List Try) (z : Cell), (z.losts ws).length = ws.length
  | [], _ => rfl
  | w :: ws, z => by simp [losts, losts_length ws]

theorem losts_get : ∀ (ws : List Try) (z : Cell) (i : ℕ) (h : i < (z.losts ws).length), (z.losts ws)[i] = (z.cuts (ws.take i)).lose (ws[i]'(by rwa [losts_length] at h))
  | [], _, i, h => by simp [losts] at h
  | w :: ws, z, 0, h => rfl
  | w :: ws, z, i + 1, h => losts_get ws (z.cut w) i (by simpa [losts] using h)

end Cell

/-- **`Allowed` (Lemma 6.1) says that the later window does not touch the cell that is lost now**; `z`: the state in which the step `j` of the edge from `(0,0)` to `(1,0)` is lost, `M`: the steps of which the geometry knows that they are cut -/
theorem apart_of_allowed {M : List Win.Step} {j d t : ℕ} {X : ℤ × ℤ} (A : Allowed M j X d) (ht : t < 3) {z : Cell} (hM : ∀ s ∈ M, s ∈ z.M) (hj : ∀ s ∈ (fine (0, 0) 0).take j, s ∈ z.M) :
    z.Apart (org (0, 0) 0 j, 0) {s | s ∈ (fine X d).take t} (org X d t, d) := by
  have a : ∀ T, T ∈ z.win (org (0, 0) 0 j, 0) → Win.Win M (0, 0) 0 j T := fun T h => win_iff.2 (InWin.mono (fun s hs => hs.1.elim (hM s) (hj s)) h)
  have b : ∀ T, T ∈ (z.add {s | s ∈ (fine X d).take t}).win (org X d t, d) → Win.Win M X d t T := fun T h => win_iff.2 (InWin.mono (fun s hs => hs.1.elim (fun k => Or.inl (hM s k)) Or.inr) h)
  refine ⟨fun T h1 h2 => A t ht (Or.inl ⟨T, b T h1, a T h2⟩), fun T h1 T' h2 s s1 s2 => ?_⟩
  by_contra c
  exact A t ht (Or.inr ⟨T, T', s, b T h1, a T' h2, s1, s2, fun k => c (k.1.elim (fun q => Or.inl (hM s q)) Or.inr), fun k => c (Or.inl (k.1.elim (hM s) (hj s)))⟩)

/-! ## The model -/

/-- **What is used of the model**: `R z`: all ratios `Z(M + e₀) / Z(M)` of functionals of the state; `Num z w f`: `f(X) ≤ f < 1` for the window `X` of `w`; `split`: Lemma 5.1 -/
structure Model where
  e₀ : Win.Step
  R : Cell → Set ℝ
  Num : Cell → Try → ℝ → Prop
  num : ∀ z w f, Num z w f → 0 ≤ f ∧ f ≤ 1
  split : ∀ z w f, z.Free e₀ w → Num z w f → ∀ x ∈ R z, ∃ a ∈ R (z.cut w), ∃ b ∈ R (z.lose w), x = (1 - f) * a + f * b

@[reducible] def Model.ens (m : Model) : Ensemble where
  St := Cell
  Step := Try
  R := m.R
  cut := Cell.cut
  lose := Cell.lose
  Tries z w f := z.Free m.e₀ w ∧ m.Num z w f
  unit z w f h := m.num z w f h.2
  split z w f h := m.split z w f h.1 h.2

theorem Model.run (m : Model) : ∀ (ws : List Try) (fs : List ℝ) (z : Cell), ws.length = fs.length →
    (∀ i (h : i < ws.length) (h' : i < fs.length), (z.cuts (ws.take i)).Free m.e₀ ws[i] ∧ m.Num (z.cuts (ws.take i)) ws[i] fs[i]) → m.ens.Run z ws fs (z.losts ws) (z.cuts ws)
  | [], [], z, _, _ => by simp only [Ensemble.Run]; exact ⟨rfl, rfl⟩
  | [], f :: fs, z, l, _ => by simp at l
  | w :: ws, [], z, l, _ => by simp at l
  | w :: ws, f :: fs, z, l, h => by
    simp only [Ensemble.Run]
    refine ⟨h 0 (by simp) (by simp), (z.cut w).losts ws, rfl, Model.run m ws fs (z.cut w) (by simpa using l) fun i h1 h2 => ?_⟩
    exact h (i + 1) (by simpa using h1) (by simpa using h2)

/-! ## Boards -/

/-- the steps of the chain that must be cut: its edges, and at every corner one more coarse edge of the older line -/
def Board.chainCut (B : Board) : Set Win.Step := {s | ∃ k, B.a ≤ k ∧ k < B.o ∧ (s ∈ fine (B.Γ.p k) (dir6 (B.Γ.D k)) ∨ B.Γ.D (k + 1) ≠ B.Γ.D k ∧ s ∈ fine (B.Γ.p (k + 1)) (dir6 (B.Γ.D k)))}

/-- the coarse edges that the plan of the board will try: its edges and its overshoots -/
def Board.Plans (B : Board) (X : ℤ × ℤ) (d : ℕ) : Prop := ∃ k, B.o ≤ k ∧ k < B.n ∧ d = dir6 (B.Γ.D k) ∧ (X = B.Γ.p k ∨ k + 1 < B.n ∧ B.Γ.D (k + 1) ≠ B.Γ.D k ∧ X = B.Γ.p (k + 1))

/-- strictly on the right of the path (chain and plan) -/
def Board.Right (B : Board) (v : ℤ × ℤ) : Prop := ∃ y, B.a ≤ y ∧ y ≤ B.o ∧ OnRight B.Γ B.g y v

/-- the steps `0, …, t - 1` of a coarse edge -/
def own (X : ℤ × ℤ) (d t : ℕ) : Set Win.Step := {s | s ∈ (fine X d).take t}

/-- all windows of the coarse edge are clear -/
def Cell.Open (z : Cell) (X : ℤ × ℤ) (d : ℕ) : Prop := ∀ t, t < 3 → (z.add (own X d t)).Clear (org X d t, d)

/-- **where a coarse edge that was given up earlier may begin**: strictly on the right, or at a node of the chain that the walk has left again; at the front itself only if the plan begins there with a left corner.
(Until 1 Jan 2027, 03:0x both ends had to be strictly on the right.  This is false as soon as a new plan begins at a corner of the old chain: NotLegal.lean, `not_legalises`) -/
def Board.OnSide (B : Board) (v : ℤ × ℤ) : Prop := B.Right v ∨ ∃ k, B.a ≤ k ∧ v = B.Γ.p k ∧ (k < B.o ∨ k = B.o ∧ B.Γ.D (B.o - 1) < B.Γ.D B.o)

/-- `(X, d)` is an edge of the chain, in one of its two directions -/
def Board.ChainEdge (B : Board) (X : ℤ × ℤ) (d : ℕ) : Prop := ∃ k, B.a ≤ k ∧ k < B.o ∧ (X = B.Γ.p k ∧ d = dir6 (B.Γ.D k) ∨ X = B.Γ.p (k + 1) ∧ d = dir6 (B.Γ.D k + 3))

/-- **The states of the model that fit a board.**  `K₀`: the steps of `K'`, cut from the beginning.  Tested on boards:  -/
structure FitsB (K₀ : Set Win.Step) (B : Board) (z : Cell) : Prop where
  chain : ∀ s ∈ B.chainCut, s ∈ z.M
  /-- every other cut step belongs to a coarse edge that ends on the right (given up earlier); it may have lost some of its steps -/
  only : ∀ s ∈ z.M, s ∈ B.chainCut ∨ s ∈ K₀ ∨ ∃ X d, d < 6 ∧ s ∈ fine X d ∧ B.OnSide X ∧ B.Right (X + U d)
  /-- a start to the left by 120 degrees: the edge at 60 degrees on its right is cut from end to end (window `W`) or not at all (window `T`) -/
  whole : B.Γ.D B.o = B.Γ.D (B.o - 1) + 2 → (∀ s ∈ fine (B.Γ.p B.o) (dir6 (B.Γ.D B.o - 1)), s ∈ z.M) ∨ ∀ s ∈ fine (B.Γ.p B.o) (dir6 (B.Γ.D B.o - 1)), s ∉ z.M
  clear : ∀ X d, B.Plans X d → z.Open X d
  /-- a coarse edge that touches a lost cell has an end on the right (Section 7), or it is an edge of the chain or of `K'` itself -/
  right : ∀ X d, d < 6 → ¬ z.Open X d → B.Right X ∨ B.Right (X + U d) ∨ B.ChainEdge X d ∨ ∀ s ∈ fine X d, s ∈ K₀

/-- the step number `i < 6` of the unit: the first edge of the plan, then one more in the same direction (the next edge or the overshoot) -/
def Board.stepAt (B : Board) (i : ℕ) : Try := (org (B.Γ.p B.o + if i / 3 = 0 then 0 else u (B.Γ.D B.o)) (dir6 (B.Γ.D B.o)) (i % 3), dir6 (B.Γ.D B.o))
def Board.steps (B : Board) (i : ℕ) : List Try := (List.range i).map B.stepAt

/-- **What the loss of the step `i` asks of the new board**: every state that fitted fits again after the loss.  The first exact statement that is left: `Legalises (QFit K₀)`. -/
def QFit (K₀ : Set Win.Step) (B : Board) (_ : List ℕ) (_ i : ℕ) (t : Board) (_ : List ℕ) : Prop := ∀ z, FitsB K₀ B z → FitsB K₀ t ((z.cuts (B.steps i)).lose (B.stepAt i))

theorem fine_take {X : ℤ × ℤ} {d t : ℕ} (ht : t < 3) {s : Win.Step} (h : s ∈ (fine X d).take t) : ∃ r, r < t ∧ s = Win.stp (org X d r) d := by
  interval_cases t
  · simp [fine] at h
  · simp only [fine, List.take_succ_cons, List.take_zero, List.mem_singleton] at h
    exact ⟨0, by omega, h⟩
  · simp only [fine, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩

/-- the windows of the unit are clear, whatever is lost already -/
theorem FitsB.clear_unit {K₀ : Set Win.Step} {B : Board} {z : Cell} (F : FitsB K₀ B z) {i : ℕ} (h6 : i < 6) (h : 3 ≤ i → B.o + 1 < B.n) : (z.cuts (B.steps i)).Clear (B.stepAt i) := by
  have t3 : i % 3 < 3 := Nat.mod_lt _ (by decide)
  have on := B.o_lt
  have P : B.Plans (B.Γ.p B.o + if i / 3 = 0 then 0 else u (B.Γ.D B.o)) (dir6 (B.Γ.D B.o)) := by
    split_ifs with c
    · exact ⟨B.o, le_rfl, on, rfl, Or.inl (add_zero _)⟩
    · have o1 := h (by omega)
      by_cases e : B.Γ.D (B.o + 1) = B.Γ.D B.o
      · exact ⟨B.o + 1, by omega, o1, by rw [e], Or.inl (B.Γ.step _ on).symm⟩
      · exact ⟨B.o, le_rfl, on, rfl, Or.inr ⟨o1, e, (B.Γ.step _ on).symm⟩⟩
  refine (F.clear _ _ P (i % 3) t3).mono (Cell.cuts_U _ _) fun s hs => (Cell.mem_cuts _ _).2 ?_
  rcases hs with hs | hs
  · exact Or.inl hs
  · obtain ⟨r, r1, r2⟩ := fine_take t3 hs
    refine Or.inr ⟨B.stepAt (3 * (i / 3) + r), List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩, ?_⟩
    rw [r2]
    unfold Board.stepAt
    rw [show (3 * (i / 3) + r) / 3 = i / 3 by omega, show (3 * (i / 3) + r) % 3 = r by omega]

/-- **The coins of a unit are real**, for any law: `loss` is `QFit` (from `Legalises (QFit K₀)` by `unit_state_coin`), `win` the same for a completed unit; `opn`, `away`: the steps are not cut yet and not near `e₀`; `num`: the table (Lemma 6.2 and the certificates) -/
theorem real_unit_fit {m : Model} {K₀ : Set Win.Step} {c : Params} {K Kf : ℝ} {Λ : Law} {D : Coins (State c K Kf Λ) (Fin 7)} {s : State c K Kf Λ} {k : ℕ} (hco : ∀ i : Fin 7, D.p s i = coin (Pic.losses k) i)
    (two : 3 < (Pic.losses k).length → s.B.o + 1 < s.B.n)
    (opn : ∀ z, FitsB K₀ s.B z → ∀ i, i < (Pic.losses k).length → Win.stp (s.B.stepAt i).1 (s.B.stepAt i).2 ∉ (z.cuts (s.B.steps i)).M)
    (away : ∀ z, FitsB K₀ s.B z → ∀ i, i < (Pic.losses k).length → ∀ T ∈ (z.cuts (s.B.steps i)).win (s.B.stepAt i), m.e₀ ∉ sides T)
    (num : ∀ z, FitsB K₀ s.B z → ∀ i (h : i < (Pic.losses k).length), m.Num (z.cuts (s.B.steps i)) (s.B.stepAt i) (((Pic.losses k)[i] : ℕ) / 10000))
    (loss : ∀ z, FitsB K₀ s.B z → ∀ i : Fin 7, (i : ℕ) < (Pic.losses k).length → FitsB K₀ (D.next s i).B ((z.cuts (s.B.steps i)).lose (s.B.stepAt i)))
    (win : ∀ z, FitsB K₀ s.B z → FitsB K₀ (D.next s 6).B (z.cuts (s.B.steps (Pic.losses k).length))) :
    m.ens.RealAt D (fun s => {z : Cell | FitsB K₀ s.B z}) s := by
  have l6 : (Pic.losses k).length ≤ 6 ∧ (3 < (Pic.losses k).length ∨ (Pic.losses k).length ≤ 3) := by rcases k with _ | _ | _ | k <;> simp [Pic.losses]
  have tk : ∀ i, i ≤ (Pic.losses k).length → (s.B.steps (Pic.losses k).length).take i = s.B.steps i := fun i hi => by
    unfold Board.steps; rw [← List.map_take, List.take_range, min_eq_left hi]
  have len : (s.B.steps (Pic.losses k).length).length = (Pic.losses k).length := by simp [Board.steps]
  have gt : ∀ i (h : i < (s.B.steps (Pic.losses k).length).length), (s.B.steps (Pic.losses k).length)[i] = s.B.stepAt i := fun i h => by simp [Board.steps]
  refine real_of_unit hco fun z hz => ⟨s.B.steps (Pic.losses k).length, Cell.losts z (s.B.steps (Pic.losses k).length), Cell.cuts z (s.B.steps (Pic.losses k).length), ?_, fun i hi => ?_, win z hz⟩
  · refine Model.run m _ _ z (by simp [Board.steps]) fun i h1 h2 => ?_
    have hi : i < (Pic.losses k).length := by rwa [len] at h1
    rw [tk i hi.le, gt i h1, List.getElem_map]
    exact ⟨⟨hz.clear_unit (by omega) fun i3 => two (by omega), opn z hz i hi, away z hz i hi⟩, num z hz i hi⟩
  · have hi' : (i : ℕ) < (Pic.losses k).length := by rwa [Cell.losts_length, len] at hi
    rw [Cell.losts_get, tk i hi'.le, gt]
    exact loss z hz i hi'

end KagomeFront

#print axioms KagomeFront.Cell.Clear.lose
#print axioms KagomeFront.apart_of_allowed
#print axioms KagomeFront.FitsB.clear_unit
#print axioms KagomeFront.real_unit_fit
