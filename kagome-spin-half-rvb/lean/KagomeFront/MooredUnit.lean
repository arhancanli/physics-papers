/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Moored

/-! # `Moored` is kept by every try of the walk; the recorded point lies on the lost cell, also for an overshoot

* `moored_start`, `moored_cut`, `moored_lose`, `moored_cuts`.
* **`lost_pt`**: the point `lostPt B i` that the walk records is a corner of a triangle of the window of the lost step `i`.  For an OVERSHOOT (`3 <= i`, a right corner at the next node) it is not an end of the lost step (`lostPt_not_end`): the record uses the next edge of the PLAN,
  not the overshoot.  It is still a corner of the lost cell, because a cell with cut steps on coarse edges only (`Coarse`) is joined up to there (`overT`, table checked by the kernel).
* **`closed_arm`**: a circuit of the walk (`Surrounds` with the arm `P` and `K'`) closes every state of the model in which these steps are cut and the lost triangles are `Moored`. -/

set_option maxHeartbeats 1600000
set_option maxRecDepth 100000

namespace KagomeFront

open Finset Win

/-! ## Seeds, ends, the start -/

def seedOk (d : ℕ) (A B : ℤ) (t : Bool) : Prop := Win.stp (0, 0) d ∈ sides ((A, B), t) → ((A, B), t) ∈ patch d
instance (d : ℕ) (A B : ℤ) (t : Bool) : Decidable (seedOk d A B t) := by unfold seedOk; infer_instance
theorem seedOk_all : ∀ d, d < 6 → ∀ A ∈ ([-1, 0, 1] : List ℤ), ∀ B ∈ ([-1, 0, 1] : List ℤ), ∀ t, seedOk d A B t := by decide

theorem near_seed {p : ℤ × ℤ} {d : ℕ} (d6 : d < 6) {T : Tri} (h : Win.stp p d ∈ sides T) : Near p d T := by
  obtain ⟨⟨a, b⟩, t⟩ := T; obtain ⟨p1, p2⟩ := p
  have key := seedOk_all
  have e : (a - p1 ∈ ([-1, 0, 1] : List ℤ) ∧ b - p2 ∈ ([-1, 0, 1] : List ℤ)) ∧ Win.stp (0, 0) d ∈ sides ((a - p1, b - p2), t) := by
    interval_cases d <;> cases t <;> simp only [Win.stp, go, U, sides, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h ⊢ <;> norm_num at h ⊢ <;> omega
  exact key d d6 _ e.1.1 _ e.1.2 t e.2

theorem ends_corners {p : ℤ × ℤ} {d : ℕ} (d6 : d < 6) {T : Tri} (h : Win.stp p d ∈ sides T) : p ∈ corners T ∧ go p d 1 ∈ corners T := by
  obtain ⟨⟨a, b⟩, t⟩ := T; obtain ⟨p1, p2⟩ := p
  interval_cases d <;> cases t <;> simp only [Win.stp, go, U, sides, corners, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h ⊢ <;> norm_num at h ⊢ <;> omega

/-- a step has a triangle -/
theorem has_seed (p : ℤ × ℤ) {d : ℕ} (d6 : d < 6) : ∃ T, Win.stp p d ∈ sides T := by
  by_cases h : d = 0 ∨ d = 1 ∨ d = 2
  · rcases h with rfl | rfl | rfl
    exacts [⟨(p, true), by simp [Win.stp, sides]⟩, ⟨(p, true), by simp [Win.stp, sides]⟩, ⟨(p, false), by simp [Win.stp, sides]⟩]
  · obtain rfl | rfl | rfl : d = 3 ∨ d = 4 ∨ d = 5 := by omega
    exacts [⟨(go p 3 1, true), by simp [Win.stp, sides]⟩, ⟨(go p 4 1, true), by simp [Win.stp, sides]⟩, ⟨(go p 5 1, false), by simp [Win.stp, sides]⟩]

/-- what is lost from the beginning lies outside -/
theorem moored_start {R : ℤ} {M : Set Win.Step} {L : Set (ℤ × ℤ)} {n : ℝ} (h : n ≤ ((3 * R + 12 : ℤ) : ℝ)) : Moored ⟨outside R, M⟩ L n := fun T hT => by
  refine ⟨T, .refl, T.1, Or.inl rfl, Or.inr ?_⟩
  by_contra c
  push_neg at c
  have c : ∀ j, advance j T.1 ≤ 3 * R + 12 := fun j => by
    have := (c j).trans h
    unfold av at this; exact_mod_cast this
  refine hT ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    have c0 := c 0; have c1 := c 1; have c2 := c 2; have c3 := c 3; have c4 := c 4; have c5 := c 5
    norm_num [advance, adv] at c0 c1 c2 c3 c4 c5
    omega

/-! ## One try -/

variable {z : Cell} {w : Try} {L : Set (ℤ × ℤ)} {n : ℝ}

theorem rtg_mono {α : Type*} {r p : α → α → Prop} (h : ∀ a b, r a b → p a b) {a b : α} (t : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b := by
  induction t with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (h _ _ e)

theorem moored_cut (d6 : w.2 < 6) (tri : ∀ T ∈ z.win w, T ∉ z.U) (Mo : Moored z L n) : Moored (z.cut w) L n := fun T hT => by
  obtain ⟨T', way, r⟩ := Mo T hT
  refine ⟨T', rtg_mono (fun A B => ?_) way, r⟩
  rintro ⟨b, s, s1, s2, s3⟩
  refine ⟨b, s, s1, s2, fun m => ?_⟩
  rcases m with rfl | m
  · exact tri B (InWin.seed B (near_seed d6 s2) s2) b
  · exact s3 m

theorem win_seed {T : Tri} (h : T ∈ z.win w) : ∃ S, Near w.1 w.2 S ∧ Win.stp w.1 w.2 ∈ sides S := by
  change InWin _ _ _ _ at h
  induction h with
  | seed T a b => exact ⟨T, a, b⟩
  | pass T T' s _ _ _ _ _ ih => exact ih

/-- a lost cell is joined in itself -/
theorem win_linked (opn : Win.stp w.1 w.2 ∉ z.M) {T S : Tri} (h : T ∈ z.win w) (a : Near w.1 w.2 S) (b : Win.stp w.1 w.2 ∈ sides S) :
    Relation.ReflTransGen (Linked (z.lose w)) T S ∧ Relation.ReflTransGen (Linked (z.lose w)) S T := by
  have inS : S ∈ z.win w := InWin.seed S a b
  have out : ∀ s, s ∉ z.M → s ∉ (z.lose w).M := fun s h k => h k.1
  change InWin _ _ _ _ at h
  induction h with
  | seed T a' b' => exact ⟨.single ⟨Or.inr inS, _, b', b, out _ opn⟩, .single ⟨Or.inr (InWin.seed T a' b'), _, b, b', out _ opn⟩⟩
  | pass T T' s hT s1 s2 s3 nr ih =>
    exact ⟨.head ⟨Or.inr hT, s, s3, s1, out _ s2⟩ ih.1, .tail ih.2 ⟨Or.inr (InWin.pass T T' s hT s1 s2 s3 nr), s, s1, s3, out _ s2⟩⟩

theorem moored_lose (opn : Win.stp w.1 w.2 ∉ z.M) {y : ℤ × ℤ} (pt : ∃ T ∈ z.win w, y ∈ corners T) (Mo : Moored z L n) : Moored (z.lose w) (L ∪ {y}) n := fun T hT => by
  rcases hT with hT | hT
  · obtain ⟨T', way, y', b, e⟩ := Mo T hT
    refine ⟨T', rtg_mono (fun A B => ?_) way, y', b, e.imp Or.inl id⟩
    rintro ⟨b, s, s1, s2, s3⟩
    exact ⟨Or.inl b, s, s1, s2, fun m => s3 m.1⟩
  · obtain ⟨T', h', hy⟩ := pt
    obtain ⟨S, a, b⟩ := win_seed hT
    exact ⟨T', (win_linked opn hT a b).1.trans (win_linked opn h' a b).2, y, hy, Or.inl (Or.inr rfl)⟩

theorem moored_cuts : ∀ (ws : List Try) (z : Cell), (∀ w ∈ ws, w.2 < 6) → (∀ i (h : i < ws.length), ∀ T ∈ (z.cuts (ws.take i)).win ws[i], T ∉ z.U) → Moored z L n → Moored (z.cuts ws) L n
  | [], _, _, _, Mo => Mo
  | w :: ws, z, d6, tri, Mo => moored_cuts ws (z.cut w) (fun w' h => d6 w' (List.mem_cons_of_mem _ h)) (fun i h T hT => tri (i + 1) (by simpa using h) T hT)
      (moored_cut (d6 w (by simp)) (fun T hT => tri 0 (by simp) T hT) Mo)

/-! ## The recorded point -/

/-- the cells of an overshoot at a right corner: for the direction `d` and the step `r` a chain of triangles from the lost step to the point that is recorded -/
def overT : List (List Tri) := [[((1, -1), false), ((1, -1), false), ((1, -1), false), ((1, -1), false)],
  [((2, -1), false), ((1, -1), true), ((2, -2), false), ((2, -2), false)],
  [((3, -1), false), ((2, -1), true), ((3, -2), false), ((2, -2), true)],
  [((0, 0), true), ((0, 0), true), ((0, 0), true), ((0, 0), true)],
  [((0, 1), true), ((1, 0), false), ((1, 0), true), ((1, 0), true)],
  [((0, 2), true), ((1, 1), false), ((1, 1), true), ((2, 0), false)],
  [((0, 0), false), ((0, 0), false), ((0, 0), false), ((0, 0), false)],
  [((-1, 1), false), ((-1, 1), true), ((0, 1), false), ((0, 1), false)],
  [((-2, 2), false), ((-2, 2), true), ((-1, 2), false), ((-1, 2), true)],
  [((-1, 0), true), ((-1, 0), true), ((-1, 0), true), ((-1, 0), true)],
  [((-2, 0), true), ((-1, 0), false), ((-2, 1), true), ((-2, 1), true)],
  [((-3, 0), true), ((-2, 0), false), ((-3, 1), true), ((-2, 1), false)],
  [((0, -1), false), ((0, -1), false), ((0, -1), false), ((0, -1), false)],
  [((0, -2), false), ((-1, -1), true), ((-1, -1), false), ((-1, -1), false)],
  [((0, -3), false), ((-1, -2), true), ((-1, -2), false), ((-2, -1), true)],
  [((0, -1), true), ((0, -1), true), ((0, -1), true), ((0, -1), true)],
  [((1, -2), true), ((1, -2), false), ((0, -2), true), ((0, -2), true)],
  [((2, -3), true), ((2, -3), false), ((1, -3), true), ((1, -3), false)]]

/-- a step that is not on a coarse edge -/
def offC (s : Win.Step) : Prop := (s.2 = 0 ∧ s.1.2 % 3 ≠ 0) ∨ (s.2 = 1 ∧ s.1.1 % 3 ≠ 0) ∨ (s.2 = 2 ∧ (s.1.1 + s.1.2) % 3 ≠ 0)
instance (s : Win.Step) : Decidable (offC s) := by unfold offC; infer_instance
instance (T : Tri) (y : ℤ × ℤ) : Decidable (y ∈ corners T) := by unfold corners; simp only [Set.mem_setOf_eq]; infer_instance

theorem off_coarse {X : ℤ × ℤ} {e : ℕ} (e6 : e < 6) {s : Win.Step} (h : s ∈ fine X e) : ¬ offC s := by
  obtain ⟨⟨p, r⟩, k⟩ := s
  interval_cases e <;> simp only [fine, Win.stp, org, go, U, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, offC] at h ⊢ <;> norm_num at h ⊢ <;> omega

def overC (d r j : ℕ) : Tri := (overT.getD (3 * d + r) []).getD j default
def linkOk (d r j : ℕ) : Prop := overC d r (j + 1) = overC d r j ∨ (((((overC d r (j + 1)).1.1 - (org (0, 0) d r).1, (overC d r (j + 1)).1.2 - (org (0, 0) d r).2), (overC d r (j + 1)).2) : Tri) ∈ patch d ∧
  ∃ s ∈ sides (overC d r j), s ∈ sides (overC d r (j + 1)) ∧ offC s)
instance (d r j : ℕ) : Decidable (linkOk d r j) := by unfold linkOk; infer_instance
def endOk (d r : ℕ) : Prop := Win.stp (org (0, 0) d r) d ∈ sides (overC d r 0) ∧ go (0, 0) ((d + 5) % 6) (if r = 0 then 1 else 2) ∈ corners (overC d r 3)
instance (d r : ℕ) : Decidable (endOk d r) := by unfold endOk; infer_instance
theorem over_ends : ∀ d, d < 6 → ∀ r, r < 3 → endOk d r := by decide
theorem over_links : ∀ d, d < 6 → ∀ r, r < 3 → ∀ j, j < 3 → linkOk d r j := by decide

def trT (v : ℤ × ℤ) (T : Tri) : Tri := ((T.1.1 + v.1, T.1.2 + v.2), T.2)
theorem sides_tr (v : ℤ × ℤ) {T : Tri} {s : Win.Step} (h : s ∈ sides T) : ((s.1.1 + v.1, s.1.2 + v.2), s.2) ∈ sides (trT v T) := by
  obtain ⟨⟨a, b⟩, t⟩ := T; obtain ⟨⟨p, r⟩, k⟩ := s
  cases t <;> simp only [trT, sides, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h ⊢ <;> omega
theorem corners_tr (v : ℤ × ℤ) {T : Tri} {y : ℤ × ℤ} (h : y ∈ corners T) : (y.1 + v.1, y.2 + v.2) ∈ corners (trT v T) := by
  obtain ⟨⟨a, b⟩, t⟩ := T; obtain ⟨p, r⟩ := y
  cases t <;> simp only [trT, corners, Set.mem_setOf_eq, Prod.mk.injEq] at h ⊢ <;> simp at h ⊢ <;> omega

/-- the recorded point is a corner of the lost cell of the overshoot -/
theorem over_pt (co : z.Coarse) (P : ℤ × ℤ) {d r : ℕ} (d6 : d < 6) (r3 : r < 3) : ∃ T ∈ z.win (org P d r, d), third P (P + U ((d + 5) % 6)) (if r = 0 then 1 else 2) ∈ corners T := by
  obtain ⟨h0, h1⟩ := over_ends d d6 r r3
  have h2 := over_links d d6 r r3
  unfold linkOk at h2
  generalize overC d r = l at h0 h1 h2
  let v : ℤ × ℤ := (3 * P.1, 3 * P.2)
  have eo : org P d r = ((org (0, 0) d r).1 + v.1, (org (0, 0) d r).2 + v.2) := by simp only [org, go, v]; exact Prod.ext (by simp; ring) (by simp; ring)
  have es : Win.stp (org P d r) d = (((Win.stp (org (0, 0) d r) d).1.1 + v.1, (Win.stp (org (0, 0) d r) d).1.2 + v.2), (Win.stp (org (0, 0) d r) d).2) := by
    rw [eo]; unfold Win.stp; split_ifs <;> simp only [go] <;> refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only <;> ring
  have all : ∀ j ≤ 3, trT v (l j) ∈ z.win (org P d r, d) := fun j => by
    induction j with
    | zero =>
      intro _
      have q := sides_tr v h0
      rw [← es] at q
      exact InWin.seed _ (near_seed d6 q) q
    | succ j ih =>
        intro hj
        have a := ih (by omega)
        rcases h2 j (by omega) with e | ⟨nr, s, s1, s2, s3⟩
        · rw [e]; exact a
        · refine InWin.pass _ _ _ a (sides_tr v s1) (fun m => ?_) (sides_tr v s2) ?_
          · obtain ⟨X, e, e6, h⟩ := co _ m
            refine off_coarse e6 h ?_
            unfold offC at s3 ⊢
            simp only [v]; omega
          · unfold Near trT
            rw [eo]
            simp only [add_sub_add_right_eq_sub]; exact nr
  refine ⟨_, all 3 le_rfl, ?_⟩
  have q := corners_tr v h1
  have e : third P (P + U ((d + 5) % 6)) (if r = 0 then 1 else 2) = ((go (0, 0) ((d + 5) % 6) (if r = 0 then 1 else 2)).1 + v.1, (go (0, 0) ((d + 5) % 6) (if r = 0 then 1 else 2)).2 + v.2) := by
    simp only [third, go, v, Prod.fst_add, Prod.snd_add]; exact Prod.ext (by simp only; ring) (by simp only; ring)
  rw [e]; exact q

/-- a step of the edge from `P` in the direction `d`: the recorded point is one of its ends -/
theorem end_pt (z : Cell) (P : ℤ × ℤ) {d r : ℕ} (d6 : d < 6) (r3 : r < 3) : ∃ T ∈ z.win (org P d r, d), third P (P + U d) (if r = 0 then 1 else 2) ∈ corners T := by
  obtain ⟨T, h⟩ := has_seed (org P d r) d6
  refine ⟨T, InWin.seed T (near_seed d6 h) h, ?_⟩
  obtain ⟨a, b⟩ := ends_corners d6 h
  have e1 : ∀ k : ℤ, third P (P + U d) k = (3 * P.1 + k * (U d).1, 3 * P.2 + k * (U d).2) := fun k => by simp only [third, Prod.fst_add, Prod.snd_add]; exact Prod.ext (by simp only; ring) (by simp only; ring)
  rw [e1]
  interval_cases r
  · convert b using 1; simp only [org, go]; exact Prod.ext (by simp) (by simp)
  · convert b using 1; simp only [org, go]; exact Prod.ext (by simp; ring) (by simp; ring)
  · convert a using 1; simp only [org, go]; exact Prod.ext (by simp) (by simp)

/-- **the recorded point lies on the lost cell**, for every try of a unit -/
theorem lost_pt (co : z.Coarse) (B : Board) {i : ℕ} (i6 : i < 6) (o2 : 3 ≤ i → B.o + 1 < B.n) : ∃ T ∈ (z.cuts (B.steps i)).win (B.stepAt i), lostPt B i ∈ corners T := by
  have co := co.cuts B i
  generalize z.cuts (B.steps i) = y at co
  by_cases c : i < 3
  · have := end_pt y (B.Γ.p B.o) (dir6_lt (B.Γ.D B.o)) c
    rw [← next_eq] at this
    rw [stepAt_first c]
    unfold lostPt
    rw [show i / 3 = 0 by omega, show i % 3 = i by omega, Nat.add_zero]; exact this
  · obtain ⟨j, rfl⟩ : ∃ j, i = 3 + j := ⟨i - 3, by omega⟩
    have on := o2 (by omega)
    have nx : B.Γ.p (B.o + 1 + 1) = B.Γ.p (B.o + 1) + U (dir6 (B.Γ.D (B.o + 1))) := by rw [B.Γ.step (B.o + 1) on, u_dir6]
    rw [stepAt_second (by omega)]
    unfold lostPt
    rw [show (3 + j) / 3 = 1 by omega, show (3 + j) % 3 = j by omega, nx]
    rcases B.right B.o le_rfl on with e | e
    · rw [e]; exact end_pt y _ (dir6_lt _) (by omega)
    · rw [e, show dir6 (B.Γ.D B.o - 1) = (dir6 (B.Γ.D B.o) + 5) % 6 by unfold dir6; omega]
      exact over_pt co _ (dir6_lt _) (by omega)

/-- for the overshoot at a right corner it is NOT an end of the lost step -/
theorem lostPt_not_end (B : Board) (on : B.o + 1 < B.n) (e : B.Γ.D (B.o + 1) = B.Γ.D B.o - 1) : lostPt B 3 ≠ (B.stepAt 3).1 ∧ lostPt B 3 ≠ go (B.stepAt 3).1 (B.stepAt 3).2 1 := by
  have nx : B.Γ.p (B.o + 1 + 1) = B.Γ.p (B.o + 1) + U ((dir6 (B.Γ.D B.o) + 5) % 6) := by rw [B.Γ.step (B.o + 1) on, u_dir6, e]; congr 2; unfold dir6; omega
  have s3 := stepAt_second (B := B) (j := 0) (by omega)
  have d6 := dir6_lt (B.Γ.D B.o)
  rw [show 3 + 0 = 3 from rfl] at s3
  unfold lostPt
  rw [s3, show 3 / 3 = 1 from rfl, nx]
  generalize dir6 (B.Γ.D B.o) = d at d6
  generalize B.Γ.p (B.o + 1) = P
  constructor <;> intro h <;> have h1 := congrArg Prod.fst h <;> have h2 := congrArg Prod.snd h <;> interval_cases d <;> simp [third, org, go, U] at h1 h2

theorem cuts_succ (z : Cell) (B : Board) (i : ℕ) : z.cuts (B.steps (i + 1)) = (z.cuts (B.steps i)).cut (B.stepAt i) := by
  unfold Board.steps Cell.cuts
  rw [List.range_succ, List.map_append, List.foldl_append]; rfl

/-- **a whole unit keeps the lost cells recorded**, in every one of its results -/
theorem moored_unit (co : z.Coarse) (B : Board) {len : ℕ} (l6 : len ≤ 6) (o2 : 3 < len → B.o + 1 < B.n)
    (free : ∀ i, i < len → (∀ T ∈ (z.cuts (B.steps i)).win (B.stepAt i), T ∉ (z.cuts (B.steps i)).U) ∧ Win.stp (B.stepAt i).1 (B.stepAt i).2 ∉ (z.cuts (B.steps i)).M) (Mo : Moored z L n) :
    (∀ i, i ≤ len → Moored (z.cuts (B.steps i)) L n) ∧ ∀ i, i < len → Moored ((z.cuts (B.steps i)).lose (B.stepAt i)) (L ∪ {lostPt B i}) n := by
  have a : ∀ i, i ≤ len → Moored (z.cuts (B.steps i)) L n := fun i => by
    induction i with
    | zero => exact fun _ => Mo
    | succ i ih => exact fun h => by rw [cuts_succ]; exact moored_cut (dir6_lt _) (free i (by omega)).1 (ih (by omega))
  exact ⟨a, fun i hi => moored_lose (free i hi).2 (lost_pt co B (by omega) fun _ => o2 (by omega)) (a i hi.le)⟩

/-! ## The circuit -/

theorem nbS {v w : ℤ × ℤ} (h : Nb v w) : Nb w v := by
  have k : u 0 = (1, 0) ∧ u 1 = (0, 1) ∧ u 2 = (-1, 1) ∧ u 3 = (-1, 0) ∧ u 4 = (0, -1) ∧ u 5 = (1, -1) := by decide
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := k
  rcases nb_cases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  exacts [⟨3, by rw [k3]; exact Prod.ext (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega)⟩, ⟨4, by rw [k4]; exact Prod.ext (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega)⟩,
    ⟨5, by rw [k5]; exact Prod.ext (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega)⟩, ⟨0, by rw [k0]; exact Prod.ext (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega)⟩,
    ⟨1, by rw [k1]; exact Prod.ext (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega)⟩, ⟨2, by rw [k2]; exact Prod.ext (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega)⟩]

theorem uses_stp {s : Win.Step} {v : ℤ × ℤ} {d : ℕ} (k : s.2 < 3) (d6 : d < 6) (h : Uses s v (go v d 1)) : s = Win.stp v d := by
  obtain ⟨⟨p, r⟩, k'⟩ := s; obtain ⟨a, b⟩ := v
  have k : k' < 3 := k
  interval_cases d <;> interval_cases k' <;> simp only [Uses, go, U, Win.stp, Prod.mk.injEq] at h ⊢ <;> (try norm_num at h ⊢) <;> (try omega)

/-- a move along a cut coarse edge uses a step of this edge -/
theorem uses_fine {a b : ℤ × ℤ} {r : ℤ} (r0 : 0 ≤ r) (r2 : r ≤ 2) (nb : Nb (third a b r) (third a b (r + 1))) {s : Win.Step} (k : s.2 < 3) (h : Uses s (third a b r) (third a b (r + 1))) : ∃ d, d < 6 ∧ b = a + U d ∧ s ∈ fine a d := by
  obtain ⟨e, he⟩ := nb
  rw [u_dir6] at he
  have d6 := dir6_lt e
  generalize dir6 e = d at he d6
  have b1 : b = a + U d := by
    have h1 := congrArg Prod.fst he; have h2 := congrArg Prod.snd he
    simp only [third, Prod.fst_add, Prod.snd_add] at h1 h2
    exact Prod.ext (by simp only [Prod.fst_add]; linarith) (by simp only [Prod.snd_add]; linarith)
  refine ⟨d, d6, b1, ?_⟩
  have e2 : third a b (r + 1) = go (third a b r) d 1 := by rw [he]; exact Prod.ext (by simp [go]) (by simp [go])
  rw [e2] at h
  rw [uses_stp k d6 h]
  have e3 : ∀ k : ℕ, third a b k = org a d k := fun k => by rw [b1]; simp only [third, org, go, Prod.fst_add, Prod.snd_add]; exact Prod.ext (by simp only; ring) (by simp only; ring)
  obtain rfl | rfl | rfl : r = ((0 : ℕ) : ℤ) ∨ r = ((1 : ℕ) : ℤ) ∨ r = ((2 : ℕ) : ℤ) := by omega
  all_goals rw [e3]; simp [fine]

/-- **A circuit of the walk closes the state of the model** -/
theorem closed_arm {x : ℕ → ℤ} {P : ℕ → ℤ × ℤ} {m N : ℕ} {n : ℝ} {M : ℕ} {q : ℕ → ℤ × ℤ} (H : Surrounds (fineCut (cutBy x P m)) L (3 * n) M q) (hN : n ≤ N) (hK : ∀ s ∈ kSteps x N, s ∈ z.M) (A : ArmIn z.M P m) (Mo : Moored z L (3 * n)) :
    z.Closed ((0, 0), 1) := by
  refine closed_of H (fun i hi s k h => ?_) Mo
  have key : ∀ v w, Nb v w → (∀ j, av j v ≤ 3 * n) → fineCut (cutBy x P m) v w → Uses s v w → s ∈ z.M := by
    rintro v w nb sz ⟨a, b, r, c, r0, r2, rfl, rfl⟩ us
    obtain ⟨d, d6, e, f⟩ := uses_fine r0 r2 nb k us
    rcases c with ⟨j, rfl, rfl⟩ | ⟨i, im, rfl, rfl⟩
    · refine hK s ⟨j, d, ?_, d6, e.symm, f⟩
      have q := sz 5
      unfold av at q
      rw [show ∀ v : ℤ × ℤ, advance 5 v = -v.2 from fun v => by simp [advance, adv]] at q
      have q' : ((3 * j + 1 : ℤ) : ℝ) ≤ ((-(third (kn x (j + 1)) (kn x j) r).2 : ℤ) : ℝ) := by
        have : 3 * (j : ℤ) + 1 ≤ -(third (kn x (j + 1)) (kn x j) r).2 := by simp only [third, kn]; push_cast; ring_nf; omega
        exact_mod_cast this
      have : ((3 * j + 1 : ℤ) : ℝ) ≤ ((3 * N : ℤ) : ℝ) := by
        have h3 := q'.trans (q.trans (by linarith : 3 * n ≤ 3 * (N : ℝ)))
        push_cast at h3 ⊢; linarith
      have : 3 * (j : ℤ) + 1 ≤ 3 * N := by exact_mod_cast this
      omega
    · exact A i im d d6 e s f
  obtain ⟨nb, c⟩ := H.edge i hi
  rcases c with c | c
  · exact key _ _ nb (H.size i (by omega)) c h
  · exact key _ _ (nbS nb) (H.size (i + 1) (by omega)) c (Or.symm h)

/-- **the closed arm is cut**: memory, chain, last edge -/
theorem arm_cut {u : Set Win.Step} {A : Past} {B : Board} {v : ℤ × ℤ} (last : A.p A.e = B.Γ.p B.a) (a : ArmIn u A.p A.e) (c : ∀ k, B.a ≤ k → k < B.o → EdgeIn u (B.Γ.p k) (B.Γ.p (k + 1))) (e : EdgeIn u (B.Γ.p B.o) v) :
    ArmIn u (A.arm B v) (A.len B) := fun i hi => by
  have ao := B.a_le
  unfold Past.len at hi
  have mid : ∀ i, A.e ≤ i → i ≤ A.e + (B.o - B.a) → A.arm B v i = B.Γ.p (B.a + (i - A.e)) := fun i h1 h2 => by
    unfold Past.arm
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · subst h; rw [if_pos le_rfl, last, Nat.sub_self, Nat.add_zero]
    · rw [if_neg (by omega), if_pos h2]
  rcases Nat.lt_or_ge i A.e with h | h
  · have := a i h
    unfold Past.arm; rw [if_pos h.le, if_pos (by omega)]; exact this
  · rcases Nat.lt_or_ge i (A.e + (B.o - B.a)) with g | g
    · rw [mid i h g.le, mid (i + 1) (by omega) (by omega), show B.a + (i + 1 - A.e) = B.a + (i - A.e) + 1 by omega]; exact c _ (by omega) (by omega)
    · rw [mid i h (by omega), show B.a + (i - A.e) = B.o by omega]
      have : A.arm B v (i + 1) = v := by unfold Past.arm; rw [if_neg (by omega), if_neg (by omega)]
      rw [this]; exact e

end KagomeFront

#print axioms KagomeFront.moored_unit
#print axioms KagomeFront.closed_arm
