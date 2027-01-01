/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.SeesArmLine

/-! # The windows at `K'` do not depend on what is cut behind `K'`

`lid`: the cell without lost triangles in which only the chain, `K'` and the steps at a triangle on the left of `K'` are cut.  If `z` fits on the nodes left of `K'` and on `K'` (`NearK`), `lid z` fits on ALL nodes of the deep rows (`lid_fits`), so `front_wide` applies to it; by `win_left` the window is the same in `z`.
**`unit_line`**: every try of a unit of phase 6 is not cut yet (field `opn`) and has a window of Lemma 9.2, also when the unit ends on `K'` and whatever is cut or lost behind `K'`.  Used of the fitting state: only the fields `chain`, `only`, `whole` of `FitsIn`, so also for `FitsInZ`. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win

variable {x : ℕ → ℤ} {w : ℤ}

/-- the point lies below the row 0 and strictly on the right of `K'` -/
def RightPt (x : ℕ → ℤ) (q : ℤ × ℤ) : Prop := q.2 < 0 ∧ ∀ m : ℕ, q.2 = -(m : ℤ) → kf x m < q.1

theorem seed_right (k : KLine x w) {p : ℤ × ℤ} {d : ℕ} (d6 : d < 6) (h : RightPt x p) {T : Tri} (hs : Win.stp p d ∈ sides T) : ¬ LeftTri x T := by
  obtain ⟨⟨a, b⟩, β⟩ := T
  obtain ⟨p1, p2⟩ := p
  obtain ⟨p0, h⟩ := h
  rintro ⟨l0, l⟩
  dsimp only at p0 h l0 l
  obtain ⟨m, hm⟩ : ∃ m : ℕ, b = -((m : ℤ) + 1) := ⟨(-b - 1).toNat, by omega⟩
  have l := l m hm
  have st := kf_step k m
  have q1 := h m
  have q2 := h (m + 1)
  push_cast at q2
  interval_cases d <;> cases β <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hs <;> rcases hs with e | e | e <;>
    (have e1 := congrArg (fun q : Win.Step => q.1.1) e
     have e2 := congrArg (fun q : Win.Step => q.1.2) e
     have e3 := congrArg (fun q : Win.Step => q.2) e
     clear e
     simp [Win.stp, Win.go, Win.U] at e1 e2 e3) <;>
    first
    | (have l := l.1 rfl; have q := q1 (by omega); omega)
    | (have l := l.1 rfl; have q := q2 (by omega); omega)
    | (have l := l.2 rfl; have q := q1 (by omega); omega)
    | (have l := l.2 rfl; have q := q2 (by omega); omega)

theorem edge_right (k : KLine x w) {v : ℤ × ℤ} {e : ℕ} (e6 : e < 6) {i : ℕ} (hi : v.2 = -((i : ℤ) + 1)) (i1 : 1 ≤ i) (l : x (i + 1) < v.1) {t : ℕ} (t3 : t < 3) : RightPt x (org v e t) := by
  unfold RightPt
  rw [org_fst, org_snd]
  rcases U_val e6 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> refine ⟨by omega, fun m hm => ?_⟩
  · rcases k.step (i + 1) with s | s
    · have q := kf_flat s (t := 0) (m := m) (by omega) (by omega); omega
    · have q := kf_slope s (t := 0) (m := m) (by omega) (by omega); push_cast at q; omega
  · rcases k.step i with s | s
    · have q := kf_flat s (t := 3 - t) (m := m) (by omega) (by omega); omega
    · have q := kf_slope s (t := 3 - t) (m := m) (by omega) (by omega); omega
  · rcases k.step i with s | s
    · have q := kf_flat s (t := 3 - t) (m := m) (by omega) (by omega); omega
    · have q := kf_slope s (t := 3 - t) (m := m) (by omega) (by omega); omega
  · rcases k.step (i + 1) with s | s
    · have q := kf_flat s (t := 0) (m := m) (by omega) (by omega); omega
    · have q := kf_slope s (t := 0) (m := m) (by omega) (by omega); push_cast at q; omega
  · rcases k.step (i + 1) with s | s
    · have q := kf_flat s (t := t) (m := m) (by omega) (by omega); omega
    · have q := kf_slope s (t := t) (m := m) (by omega) (by omega); omega
  · rcases k.step (i + 1) with s | s
    · have q := kf_flat s (t := t) (m := m) (by omega) (by omega); omega
    · have q := kf_slope s (t := t) (m := m) (by omega) (by omega); omega

/-- an edge with a step at a triangle on the left begins on the left or on `K'` -/
theorem begin_near (k : KLine x w) {X : ℤ × ℤ} {d : ℕ} (d6 : d < 6) {s : Win.Step} (hs : s ∈ fine X d) {T : Tri} (hT : LeftTri x T) (sT : s ∈ sides T) (deep : X.2 ≤ -2) : X ∈ NearK x := by
  obtain ⟨i, hi⟩ : ∃ i : ℕ, X.2 = -((i : ℤ) + 1) := ⟨(-X.2 - 1).toNat, by omega⟩
  by_contra n
  have l : x (i + 1) < X.1 := not_le.1 fun h => n (near_mem hi h)
  obtain ⟨r, r3, rfl⟩ := fine_iff.1 hs
  exact seed_right k d6 (edge_right k d6 hi (by omega) l r3) sT hT

theorem edge_near (k : KLine x w) {X : ℤ × ℤ} {d : ℕ} (d6 : d < 6) {s : Win.Step} (hs : s ∈ fine X d) {T : Tri} (hT : LeftTri x T) (sT : s ∈ sides T) (d1 : X.2 ≤ -2) (d2 : (X + U d).2 ≤ -2) : X ∈ NearK x ∧ X + U d ∈ NearK x := by
  refine ⟨begin_near k d6 hs hT sT d1, begin_near k (d := (d + 3) % 6) (Nat.mod_lt _ (by norm_num)) ?_ hT sT d2⟩
  have q := fine_back (X := X + U d) (d := (d + 3) % 6) (Nat.mod_lt _ (by norm_num))
  have key : ∀ d, d < 6 → U d + U ((d + 3) % 6) = 0 ∧ ((d + 3) % 6 + 3) % 6 = d := by decide
  rw [add_assoc, (key d d6).1, add_zero, (key d d6).2] at q
  exact q s hs

theorem some_side : ∀ (p : ℤ × ℤ) (d : ℕ), d < 6 → ∃ T, Win.stp p d ∈ sides T := fun p d d6 => by
  interval_cases d
  · exact ⟨(p, true), by simp [Win.stp, sides]⟩
  · exact ⟨(p, true), by simp [Win.stp, sides]⟩
  · exact ⟨(p, false), by simp [Win.stp, sides]⟩
  · exact ⟨(go p 3 1, true), by simp [Win.stp, sides]⟩
  · exact ⟨(go p 4 1, true), by simp [Win.stp, sides]⟩
  · exact ⟨(go p 5 1, false), by simp [Win.stp, sides]⟩

/-- the cell without what lies behind `K'` -/
def lid (x : ℕ → ℤ) (N : ℕ) (B : Board) (z : Cell) : Cell := ⟨∅, {q | q ∈ z.M ∧ (q ∈ B.chainCut ∨ q ∈ kSteps x N ∨ ∃ T, LeftTri x T ∧ q ∈ sides T)}⟩

theorem lid_open (x : ℕ → ℤ) (N : ℕ) (B : Board) (z : Cell) (X : ℤ × ℤ) (d : ℕ) : (lid x N B z).Open X d := fun _ _ => ⟨fun _ _ h => absurd h (Set.notMem_empty _), fun _ _ _ h => absurd h (Set.notMem_empty _)⟩

/-- the three fields of `FitsIn` that the windows need -/
structure Seen (Ω : Set (ℤ × ℤ)) (K₀ : Set Win.Step) (B : Board) (z : Cell) : Prop where
  chain : ∀ s ∈ B.chainCut, s ∈ z.M
  only : ∀ X d, d < 6 → X ∈ Ω → X + U d ∈ Ω → ∀ s ∈ fine X d, s ∈ z.M → s ∈ B.chainCut ∨ s ∈ K₀ ∨ B.Given s
  whole : B.Γ.p B.o ∈ Ω → B.Γ.p B.o + U (dir6 (B.Γ.D B.o - 1)) ∈ Ω → B.Γ.D B.o = B.Γ.D (B.o - 1) + 2 → (∀ s ∈ fine (B.Γ.p B.o) (dir6 (B.Γ.D B.o - 1)), s ∈ z.M) ∨ ∀ s ∈ fine (B.Γ.p B.o) (dir6 (B.Γ.D B.o - 1)), s ∉ z.M

theorem FitsIn.seen {Ω : Set (ℤ × ℤ)} {K₀ : Set Win.Step} {B : Board} {z : Cell} (F : FitsIn Ω K₀ B z) : Seen Ω K₀ B z := ⟨F.chain, F.only, F.whole⟩

theorem lid_fits (k : KLine x w) {N : ℕ} {B : Board} {z : Cell} (F : Seen (NearK x) (kSteps x N) B z) (l : LeftK x (B.Γ.p B.o)) (deep : (B.Γ.p B.o).2 ≤ -2) : FitsIn {v | v.2 ≤ -2} (kSteps x N) B (lid x N B z) where
  chain s hs := ⟨F.chain s hs, Or.inl hs⟩
  only X d d6 x1 x2 s hs h := by
    obtain ⟨hM, a | a | ⟨T, hT, sT⟩⟩ := h
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · obtain ⟨y1, y2⟩ := edge_near k d6 hs hT sT x1 x2
      exact F.only X d d6 y1 y2 s hs hM
  whole _ _ hD := by
    obtain ⟨n1, n2⟩ := near_fan k l deep
    rcases F.whole n1 (n2 _ (dir6_lt _)) hD with h | h
    · refine Or.inl fun s hs => ⟨h s hs, Or.inr (Or.inr ?_)⟩
      obtain ⟨r, r3, rfl⟩ := fine_iff.1 hs
      obtain ⟨T, hT⟩ := some_side (org (B.Γ.p B.o) (dir6 (B.Γ.D B.o - 1)) r) _ (dir6_lt (B.Γ.D B.o - 1))
      exact ⟨T, seed_left k (dir6_lt _) (edge_left k (dir6_lt _) l deep r3) hT, hT⟩
    · exact Or.inr fun s hs q => h s hs q.1
  clear X d _ _ _ := lid_open x N B z X d
  right X d _ _ _ h := absurd (lid_open x N B z X d) h

theorem step_new {X : ℤ × ℤ} {d j : ℕ} (d6 : d < 6) (j3 : j < 3) : Win.stp (org X d j) d ∉ (fine X d).take j := fun h => by
  obtain ⟨r, r1, e⟩ := (take_iff j3).1 h
  have e1 := congrArg (fun q : Win.Step => q.1.1) e
  have e2 := congrArg (fun q : Win.Step => q.1.2) e
  interval_cases d <;> simp [Win.stp, Win.org, Win.go, Win.U] at e1 e2 <;> omega

/-- **The tries of a unit of phase 6**: none is cut already, and each has a window of Lemma 9.2, also at `K'`, whatever is cut or lost behind `K'` -/
theorem unit_line (k : KLine x w) {N : ℕ} {B : Board} {z : Cell} (F : Seen (NearK x) (kSteps x N) B z) (hF : B.Fine) (co : z.Coarse) (inK : ∀ q ∈ kSteps x N, q ∈ z.M) {len : ℕ} (l6 : len ≤ 6) (o2 : B.o + 1 < B.n)
    (l : LeftK x (B.Γ.p B.o)) (l' : 3 < len → LeftK x (B.Γ.p (B.o + 1))) (deep : (B.Γ.p B.o).2 ≤ -8) (big : -(N : ℤ) + 7 ≤ (B.Γ.p B.o).2) :
    ∀ i, i < len → Win.stp (B.stepAt i).1 (B.stepAt i).2 ∉ (z.cuts (B.steps i)).M ∧ ∃ A C j, LooksWideW A C j (z.cuts (B.steps i)) (B.stepAt i) := fun i hi => by
  have d6 := dir6_lt (B.Γ.D B.o)
  have n6 : ∀ e, e < 6 → ∀ v : ℤ × ℤ, (v + U e).2 ≤ v.2 + 1 := fun e e6 v => by
    rw [Prod.snd_add]; rcases U_val e6 with ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ <;> rw [b] <;> omega
  have r1 := next_near k l (by omega)
  have F' := lid_fits k F l (by omega)
  have co' : (lid x N B z).Coarse := fun s hs => co s hs.1
  have inK' : ∀ q ∈ kSteps x N, q ∈ (lid x N B z).M := fun q hq => ⟨inK q hq, Or.inr (Or.inl hq)⟩
  have f1 : (B.Γ.fin B.o).2 ≤ (B.Γ.p (B.o + 1)).2 + 1 := by rw [fin_eq]; exact n6 _ d6 _
  have W : UnitAway {v | v.2 ≤ -2} (kSteps x N) B len :=
    ⟨⟨show (B.Γ.p B.o).2 ≤ -2 by omega, fun e e6 => show (B.Γ.p B.o + U e).2 ≤ -2 by have := n6 e e6 (B.Γ.p B.o); omega⟩, fun e e6 => show (B.Γ.p (B.o + 1) + U e).2 ≤ -2 by have := n6 e e6 (B.Γ.p (B.o + 1)); omega, fun _ e e6 => show (B.Γ.fin B.o + U e).2 ≤ -2 by have := n6 e e6 (B.Γ.fin B.o); omega,
      off_line (left_ne l), fun h => off_line (left_ne (l' h)), fun _ => B.left_next o2, fun _ => B.left_tip le_rfl o2⟩
  have bg : LeftK x (B.beg i) ∧ (B.beg i).2 ≤ -7 ∧ -(N : ℤ) + 6 ≤ (B.beg i).2 := by
    by_cases c : i < 3
    · have e : B.beg i = B.Γ.p B.o := by unfold Board.beg; rw [if_pos (by omega), add_zero]
      rw [e]; exact ⟨l, by omega, by omega⟩
    · have e : B.beg i = B.Γ.p (B.o + 1) := by unfold Board.beg; rw [if_neg (by omega), ← B.Γ.step B.o B.o_lt]
      rw [e]; exact ⟨l' (by omega), by omega, by omega⟩
  have t3 : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have o3 := org_snd (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3)
  have o4 : 3 * (B.beg i).2 - 2 ≤ (org (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3)).2 ∧ (org (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3)).2 ≤ 3 * (B.beg i).2 + 2 := by
    rw [o3]; rcases U_val d6 with ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ <;> rw [b] <;> constructor <;> omega
  have up : ∀ q, q ∈ ((lid x N B z).cuts (B.steps i)).M → q ∈ (z.cuts (B.steps i)).M := fun q h => (Cell.mem_cuts _ _).2 (((Cell.mem_cuts _ _).1 h).imp (fun a => a.1) id)
  have down : ∀ q T, LeftTri x T → q ∈ sides T → q ∈ (z.cuts (B.steps i)).M → q ∈ ((lid x N B z).cuts (B.steps i)).M := fun q T hT sT h => (Cell.mem_cuts _ _).2 (((Cell.mem_cuts _ _).1 h).imp (fun a => ⟨a, Or.inr (Or.inr ⟨T, hT, sT⟩)⟩) id)
  have left : ∀ T, T ∈ ((lid x N B z).cuts (B.steps i)).win (B.stepAt i) → LeftTri x T := fun T hT =>
    win_left k (M := ((lid x N B z).cuts (B.steps i)).M) (fun q hq => (Cell.mem_cuts _ _).2 (Or.inl (inK' q hq))) d6 (by omega) (by omega) (edge_left k d6 bg.1 (by omega) t3) hT
  have sl := edge_left k d6 bg.1 (by omega) t3
  constructor
  · intro h
    obtain ⟨T, sT⟩ := some_side (org (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3)) _ d6
    have h : Win.stp (B.stepAt i).1 (B.stepAt i).2 ∈ ((lid x N B z).cuts (B.steps i)).M := down _ T (seed_left k d6 sl sT) sT h
    by_cases c : i < 3
    · obtain ⟨A, C, H, -, -, -, r⟩ := F'.first_around hF co' (whole_k x N) inK' W c
      rw [stepAt_first c] at h
      exact step_new d6 c (r.rest _ (fine_iff.2 ⟨i, c, rfl⟩) h)
    · obtain ⟨j, rfl⟩ : ∃ j, i = 3 + j := ⟨i - 3, by omega⟩
      obtain ⟨C, -, -, r⟩ := F'.second_around hF co' (whole_k x N) inK' (by omega) o2 W (j := j) (by omega)
      rw [stepAt_second (by omega)] at h
      exact step_new d6 (by omega) (r.rest _ (fine_iff.2 ⟨j, by omega, rfl⟩) h)
  · obtain ⟨A, C, j, ok, s1, s2⟩ := front_wide F' hF co' (whole_k x N) inK' l6 (fun _ => o2) W i hi
    have sw := SameWin.win (z := (lid x N B z).cuts (B.steps i)) ⟨s1, s2⟩
    refine ⟨A, C, j, ok, fun s hs => up s (s1 s hs), fun T T' s hT sT ne sT' nr hM => s2 T T' s hT sT ne sT' nr (down s T (left T ?_) sT hM)⟩
    rw [sw]; exact hT

end KagomeFront

#print axioms KagomeFront.lid_fits
#print axioms KagomeFront.unit_line
