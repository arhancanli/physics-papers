/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.FitZ
import KagomeFront.SeesArmLine

/-! # THE region of the fitting states, by phase (the only place where a region is defined)

With the region `reg` (the whole ball up to phase 6) the field `turn` of `NeedsF` is false: at the raise 3 to 4 the chain is cut off at `h`; the cut steps of the erased part stay cut, lie on the left of the new board and inside the ball, and the clause `only` of `FitsInZ` fails for every next board.
Text, Section 9 (b): "what is older lies farther away for g = 3, on the other side of e_0, and does not belong to C-hat for g >= 4".
`regP`: phase 0 the ball; 1 to 3 without the nodes below `e_0` that lie left of `K'`, on it, or at most two columns to its right (there the base path of the new board runs); 4 only `x <= -1`; 5 that and `NearK`; 6 `NearK`, not beyond the target line; 7 nothing.
`Quiet`: the part of `K'` and of the nodes on its left that the walk has not reached yet is clean: nothing cut but `K'`, every edge open.
`reg_pair`: after a raise and after step (f) every edge of the new region is an edge of the old region or of the clean part.  `FitsInZ.overQ`, `over_Q`: a fitting state goes over, from `GeoQ` on the nodes that lie in BOTH regions. -/

set_option maxHeartbeats 800000

namespace KagomeFront

open Win Pic Cost

/-- left of `K'` or on it, from row 0 down -/
def NearK0 (x : ℕ → ℤ) : Set (ℤ × ℤ) := {v | v.2 ≤ 0 ∧ (LeftK x v ∨ ∃ b, v = kn x b)}

/-- the nodes that count in the phase `ph`; `T`: height of the target line -/
def phaseN (x : ℕ → ℤ) (ph : ℕ) (T : ℤ) : Set (ℤ × ℤ) :=
  {v | ph = 0 ∨ (1 ≤ ph ∧ ph ≤ 3 ∧ ∀ j : ℕ, 1 ≤ j → v.2 = -(j : ℤ) → x j + 2 < v.1) ∨ (ph = 4 ∧ v.1 ≤ -1) ∨ (ph = 5 ∧ (v.1 ≤ -1 ∨ v ∈ NearK x)) ∨ (ph = 6 ∧ v ∈ NearK x ∧ advance 5 v ≤ T)}

/-- the clean part -/
def quietN (R : ℤ) (x : ℕ → ℤ) (ph : ℕ) : Set (ℤ × ℤ) := {v | v ∈ ball R ∧ v ∈ NearK0 x ∧ (ph ≤ 3 ∨ ph = 4 ∧ -1 ≤ v.1)}

/-- nothing is cut between the nodes `N` but `K'`, and no lost triangle is seen from an edge between them -/
def Quiet (N : Set (ℤ × ℤ)) (K₀ : Set Win.Step) (u : Cell) : Prop := ∀ X d, d < 6 → X ∈ N → X + U d ∈ N → ¬ OnK K₀ X d → (∀ s ∈ fine X d, s ∉ u.M) ∧ u.Open X d

theorem Quiet.mono {N N' : Set (ℤ × ℤ)} {K₀ : Set Win.Step} {u : Cell} (h : Quiet N K₀ u) (i : N' ⊆ N) : Quiet N' K₀ u := fun X d d6 a b => h X d d6 (i a) (i b)

section
variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {w : ℤ}

/-- **THE region** -/
def regP (R : ℤ) (x : ℕ → ℤ) (s : State c K Kf Λ) : Set (ℤ × ℤ) := {v | v ∈ ball R ∧ v ∈ phaseN x s.ph (advance 5 (s.B.Γ.p s.B.n))}

theorem regP_ball {R : ℤ} {s : State c K Kf Λ} : regP R x s ⊆ ball R := fun _ h => h.1
theorem regP_zero {R : ℤ} {s : State c K Kf Λ} (h : s.ph = 0) : regP R x s = ball R := Set.ext fun _ => ⟨fun q => q.1, fun q => ⟨q, Or.inl h⟩⟩
theorem regP_seven {R : ℤ} {s : State c K Kf Λ} (h : s.ph = 7) : regP R x s = ∅ := by
  ext v; refine ⟨fun q => ?_, False.elim⟩
  rcases q.2 with a | ⟨-, a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ <;> omega

/-- **a unit does not change the region** (the target line does not move) -/
theorem regP_unit {R : ℤ} {s t : State c K Kf Λ} (M : UnitMove s t) : regP R x t = regP R x s := by
  have e := M.ph
  by_cases h : s.ph = 6
  · have gs : s.B.g = 5 := by rw [s.dir_eq, if_neg (by omega)]
    have gt : t.B.g = s.B.g := by rw [s.dir_eq, t.dir_eq, e]
    have q := (move_goal gt M.path).1
    rw [gs] at q
    unfold regP; rw [q, e]
  · ext v
    refine and_congr_right fun _ => ?_
    change (t.ph = 0 ∨ _) ↔ (s.ph = 0 ∨ _)
    rw [e]
    simp only [h, false_and]

theorem KLine.pos (k : KLine x w) : ∀ j, 0 ≤ x j
  | 0 => k.zero.ge
  | j + 1 => by have := k.pos j; rcases k.step j with h | h <;> omega
theorem KLine.le_row (k : KLine x w) : ∀ j : ℕ, x j ≤ j
  | 0 => by rw [k.zero]; rfl
  | j + 1 => by have := k.le_row j; push_cast; rcases k.step j with h | h <;> omega

theorem quiet_mono {R : ℤ} {p q : ℕ} (h : p ≤ q) : quietN R x q ⊆ quietN R x p := fun v ⟨a, b, e⟩ => ⟨a, b, by rcases e with e | ⟨e, f⟩ <;> [exact Or.inl (by omega); exact (Nat.lt_or_ge p 4).imp (fun l => by omega) fun l => ⟨by omega, f⟩]⟩

theorem U_small : ∀ d, d < 6 → -1 ≤ (U d).1 ∧ (U d).1 ≤ 1 ∧ -1 ≤ (U d).2 ∧ (U d).2 ≤ 1 := by decide

/-- **every edge of the new region is an edge of the old region or of the clean part** -/
theorem phase_pair (k : KLine x w) {R : ℤ} {p d : ℕ} {T T' : ℤ} {X : ℤ × ℤ} (d6 : d < 6) (p5 : p ≤ 5) (b1 : X ∈ ball R) (b2 : X + U d ∈ ball R) (h1 : X ∈ phaseN x (p + 1) T') (h2 : X + U d ∈ phaseN x (p + 1) T') :
    (X ∈ phaseN x p T ∧ X + U d ∈ phaseN x p T) ∨ (X ∈ quietN R x p ∧ X + U d ∈ quietN R x p) := by
  obtain ⟨u1, u2, u3, u4⟩ := U_small d d6
  have e1 : (X + U d).1 = X.1 + (U d).1 := rfl
  have e2 : (X + U d).2 = X.2 + (U d).2 := rfl
  generalize X + U d = Y at *
  have pos := k.pos
  have left : ∀ v : ℤ × ℤ, v.1 ≤ -1 → v.2 ≤ 0 → v ∈ NearK0 x := fun v a b => ⟨b, Or.inl fun j _ => by have := pos j; omega⟩
  have up : ∀ v, v ∈ NearK x → v ∈ NearK0 x := fun v h => ⟨by have := h.1; omega, h.2⟩
  rcases (show p = 0 ∨ (p = 1 ∨ p = 2) ∨ p = 3 ∨ p = 4 ∨ p = 5 by omega) with rfl | q | rfl | rfl | rfl
  · exact Or.inl ⟨Or.inl rfl, Or.inl rfl⟩
  · have f : ∀ v, v ∈ phaseN x (p + 1) T' → v ∈ phaseN x p T := fun v h => by
      rcases h with a | ⟨-, -, a⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩
      · omega
      · exact Or.inr (Or.inl ⟨by omega, by omega, a⟩)
      all_goals omega
    exact Or.inl ⟨f _ h1, f _ h2⟩
  · have f : ∀ v, v ∈ phaseN x (3 + 1) T' → v.1 ≤ -1 := fun v h => by
      rcases h with a | ⟨-, a, -⟩ | ⟨-, a⟩ | ⟨a, -⟩ | ⟨a, -⟩ <;> omega
    have f1 := f _ h1; have f2 := f _ h2
    by_cases r : 0 ≤ X.2 ∧ 0 ≤ Y.2
    · exact Or.inl ⟨Or.inr (Or.inl ⟨by norm_num, le_rfl, fun j j1 e => by have := r.1; omega⟩), Or.inr (Or.inl ⟨by norm_num, le_rfl, fun j j1 e => by have := r.2; omega⟩)⟩
    · exact Or.inr ⟨⟨b1, left _ f1 (by omega), Or.inl le_rfl⟩, ⟨b2, left _ f2 (by omega), Or.inl le_rfl⟩⟩
  · have f : ∀ v, v ∈ phaseN x (4 + 1) T' → v.1 ≤ -1 ∨ v ∈ NearK x := fun v h => by
      rcases h with a | ⟨-, a, -⟩ | ⟨a, -⟩ | ⟨-, a⟩ | ⟨a, -⟩
      · omega
      · omega
      · omega
      · exact a
      · omega
    have f1 := f _ h1; have f2 := f _ h2
    by_cases r : X.1 ≤ -1 ∧ Y.1 ≤ -1
    · exact Or.inl ⟨Or.inr (Or.inr (Or.inl ⟨rfl, r.1⟩)), Or.inr (Or.inr (Or.inl ⟨rfl, r.2⟩))⟩
    · have row : X.2 ≤ 0 ∧ Y.2 ≤ 0 := by
        rcases f1 with a | a <;> rcases f2 with b | b
        · exact absurd ⟨a, b⟩ r
        · have := b.1; omega
        · have := a.1; omega
        · have := a.1; have := b.1; omega
      exact Or.inr ⟨⟨b1, f1.elim (fun a => left _ a row.1) (up _), Or.inr ⟨rfl, by omega⟩⟩, ⟨b2, f2.elim (fun a => left _ a row.2) (up _), Or.inr ⟨rfl, by omega⟩⟩⟩
  · have f : ∀ v, v ∈ phaseN x (5 + 1) T' → v ∈ NearK x := fun v h => by
      rcases h with a | ⟨-, a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨-, a, -⟩
      · omega
      · omega
      · omega
      · omega
      · exact a
    exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (f _ h1)⟩))), Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (f _ h2)⟩)))⟩

theorem reg_pair (k : KLine x w) {R : ℤ} {s t : State c K Kf Λ} (ph : t.ph = s.ph + 1) (p5 : s.ph ≤ 5) {X : ℤ × ℤ} {d : ℕ} (d6 : d < 6) (h1 : X ∈ regP R x t) (h2 : X + U d ∈ regP R x t) :
    (X ∈ regP R x s ∧ X + U d ∈ regP R x s) ∨ (X ∈ quietN R x s.ph ∧ X + U d ∈ quietN R x s.ph) := by
  have a := h1.2; have b := h2.2
  rw [ph] at a b
  exact (phase_pair k d6 p5 h1.1 h2.1 a b (T := advance 5 (s.B.Γ.p s.B.n))).imp (fun q => ⟨⟨h1.1, q.1⟩, ⟨h2.1, q.2⟩⟩) id

/-- **near the front of the phases 1 to 4 every node counts, and none is in the clean part** (`v`: front or chain node of this phase, in its sector; `v'`: at most 8 columns and rows away) -/
theorem front_reg (k : KLine x w) {R : ℤ} {p : ℕ} {T : ℤ} {v v' : ℤ × ℤ} (p1 : 1 ≤ p) (p4 : p ≤ 4) (a : 30 ≤ advance ((p : ℤ) - 1) v) (b : 30 ≤ advance (p : ℤ) v) (n1 : |v'.1 - v.1| ≤ 8) (n2 : |v'.2 - v.2| ≤ 8) :
    v' ∈ phaseN x p T ∧ v' ∉ quietN R x p := by
  obtain ⟨e0, e1, e2, e3, e4, -⟩ := adv_xy v
  have n1 := abs_le.1 n1; have n2 := abs_le.1 n2
  have le := k.le_row
  have far : 10 ≤ v'.1 + v'.2 ∧ 10 ≤ v'.1 ∨ 10 ≤ v'.2 → (∀ j : ℕ, 1 ≤ j → v'.2 = -(j : ℤ) → x j + 2 < v'.1) ∧ v' ∉ NearK0 x := fun h => by
    refine ⟨fun j j1 e => by have := le j; omega, fun q => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j : ℕ, v'.2 = -(j : ℤ) := ⟨(-v'.2).toNat, by have := q.1; omega⟩
    have := le j
    rcases q.2 with q | ⟨i, q⟩
    · have := q j hj; omega
    · have i1 : v'.1 = x i := congrArg Prod.fst q
      have i2 : v'.2 = -(i : ℤ) := congrArg Prod.snd q
      have := le i; omega
  rcases (show p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 by omega) with rfl | rfl | rfl | rfl <;> norm_num at a b
  · obtain ⟨f1, f2⟩ := far (Or.inl (by omega)); exact ⟨Or.inr (Or.inl ⟨le_rfl, by norm_num, f1⟩), fun q => f2 q.2.1⟩
  · obtain ⟨f1, f2⟩ := far (Or.inr (by omega)); exact ⟨Or.inr (Or.inl ⟨by norm_num, by norm_num, f1⟩), fun q => f2 q.2.1⟩
  · obtain ⟨f1, f2⟩ := far (Or.inr (by omega)); exact ⟨Or.inr (Or.inl ⟨by norm_num, le_rfl, f1⟩), fun q => f2 q.2.1⟩
  · exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)), fun q => by rcases q.2.2 with h | ⟨-, h⟩ <;> omega⟩
end

/-- **what a raise, or step (f), asks of the two boards**: `GeoOver` on the nodes `Ω`, but for a start to the left by 120 degrees only that it is the old start (then the clause `whole` of the old board is used) -/
structure GeoQ (Ω : Set (ℤ × ℤ)) (B t : Board) : Prop where
  chain : ∀ s ∈ t.chainCut, s ∈ B.chainCut
  only : ∀ X d, d < 6 → X ∈ Ω → X + U d ∈ Ω → ∀ s ∈ fine X d, s ∈ B.chainCut ∨ B.Given s → s ∈ t.chainCut ∨ t.Given s
  start : t.Γ.D t.o = t.Γ.D (t.o - 1) + 2 → t.Γ.p t.o = B.Γ.p B.o ∧ t.Γ.D t.o = B.Γ.D B.o ∧ t.Γ.D (t.o - 1) = B.Γ.D (B.o - 1)
  new : ∀ X d, t.Plans X d → X ∈ Ω → X + U d ∈ Ω → ¬ B.Right X ∧ ¬ B.Right (X + U d) ∧ ¬ B.ChainEdge X d
  other : ∀ X d, d < 6 → X ∈ Ω → X + U d ∈ Ω → B.Right X ∨ B.Right (X + U d) ∨ B.ChainEdge X d → t.Right X ∨ t.Right (X + U d) ∨ t.ChainEdge X d

/-- **a fitting state goes over**, `GeoQ` only on the nodes of both regions -/
theorem FitsInZ.overQ {Ω Ω' N : Set (ℤ × ℤ)} {K₀ : Set Win.Step} {B t : Board} {u : Cell} (F : FitsInZ Ω K₀ B u) (q : Quiet N K₀ u) (pair : ∀ X d, d < 6 → X ∈ Ω' → X + U d ∈ Ω' → (X ∈ Ω ∧ X + U d ∈ Ω) ∨ (X ∈ N ∧ X + U d ∈ N))
    (G : GeoQ (Ω ∩ Ω') B t) (off : t.Off K₀) : FitsInZ Ω' K₀ t u where
  chain s k := F.chain s (G.chain s k)
  only X d d6 o1 o2 s hf hs := by
    by_cases nk : OnK K₀ X d
    · exact Or.inr (Or.inl (nk s hf))
    rcases pair X d d6 o1 o2 with ⟨a, b⟩ | ⟨a, b⟩
    · rcases F.only X d d6 a b s hf hs with k | k | k
      · exact (G.only X d d6 ⟨a, o1⟩ ⟨b, o2⟩ s hf (Or.inl k)).imp id Or.inr
      · exact Or.inr (Or.inl k)
      · exact (G.only X d d6 ⟨a, o1⟩ ⟨b, o2⟩ s hf (Or.inr k)).imp id Or.inr
    · exact absurd hs ((q X d d6 a b nk).1 s hf)
  whole o1 o2 e := by
    have d6 := dir6_lt (t.Γ.D t.o - 1)
    have nk : ¬ OnK K₀ (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)) := fun h => by
      have m : Win.stp (org (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)) 0) (dir6 (t.Γ.D t.o - 1)) ∈ fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)) := fine_iff.2 ⟨0, by norm_num, rfl⟩
      exact off e _ m (h _ m)
    rcases pair _ _ d6 o1 o2 with ⟨a, b⟩ | ⟨a, b⟩
    · obtain ⟨g1, g2, g3⟩ := G.start e
      rw [g1] at a; rw [g1, g2] at b; rw [g1, g2]
      exact F.whole a b (by rw [← g2, ← g3]; exact e)
    · exact Or.inr (q _ _ d6 a b nk).1
  clear X d p o1 o2 nk := by
    have d6 : d < 6 := by obtain ⟨k, -, -, e, -⟩ := p; rw [e]; exact dir6_lt _
    rcases pair X d d6 o1 o2 with ⟨a, b⟩ | ⟨a, b⟩
    · obtain ⟨g1, g2, g3⟩ := G.new X d p ⟨a, o1⟩ ⟨b, o2⟩
      by_contra q
      rcases F.right X d d6 a b nk q with k | k | k
      exacts [g1 k, g2 k, g3 k]
    · exact (q X d d6 a b nk).2
  right X d d6 o1 o2 nk no := by
    rcases pair X d d6 o1 o2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact G.other X d d6 ⟨a, o1⟩ ⟨b, o2⟩ (F.right X d d6 a b nk no)
    · exact absurd (q X d d6 a b nk).2 no

/-! ## The fitting states with this region, and what is left of `turn` and `last` -/

section
variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {w W : ℤ} {I : Inv} {m : Model} {K₀ : Set Win.Step} {R : ℤ}

/-- **`fitK` with the region `regP` and the clean part** -/
def fitQ (R : ℤ) (K₀ : Set Win.Step) (m : Model) (s : State c K Kf (lawI c K Kf Λ x W I)) : Set Cell := {u | u ∈ fitK (regP R x) K₀ m s ∧ Quiet (quietN R x s.ph) K₀ u}

variable {s t : State c K Kf (lawI c K Kf Λ x W I)}

/-- what a raise, or step (f), has to give: statements about two boards and the memory -/
structure GoesOver (R : ℤ) (K₀ : Set Win.Step) (s t : State c K Kf (lawI c K Kf Λ x W I)) : Prop where
  geo : GeoQ (regP R x s ∩ regP R x t) s.B t.B
  off : t.B.Off K₀
  lost : s.mark.lost ⊆ t.mark.lost
  mem : ∀ i, i < t.mark.past.e → (i < s.mark.past.e ∧ t.mark.past.p i = s.mark.past.p i ∧ t.mark.past.p (i + 1) = s.mark.past.p (i + 1)) ∨ ∃ k, s.B.a ≤ k ∧ k < s.B.o ∧ t.mark.past.p i = s.B.Γ.p k ∧ t.mark.past.p (i + 1) = s.B.Γ.p (k + 1)

/-- **a raise and step (f) keep the fitting states** -/
theorem over_Q (k : KLine x w) (ns : ¬ s.start) (ph : t.ph = s.ph + 1) (p5 : s.ph ≤ 5) (G : GoesOver R K₀ s t) : fitQ R K₀ m s ⊆ fitQ R K₀ m t := fun u ⟨h, q⟩ => by
  refine ⟨⟨h.1.overQ q (fun X d d6 a b => reg_pair k ph p5 d6 a b) G.geo G.off, h.2.1, fun e => by omega, h.2.2.2.1, fun _ i hi => ?_, h.2.2.2.2.2.mono G.lost⟩, q.mono (quiet_mono (by omega))⟩
  rcases G.mem i hi with ⟨i1, e, e'⟩ | ⟨k, k1, k2, e, e'⟩
  · rw [e, e']; exact h.2.2.2.2.1 ns i i1
  · rw [e, e']; exact edge_chain h.1.chain k1 k2

/-- **what is left of `turn`** -/
def TurnGeo (R : ℤ) (K₀ : Set Win.Step) (c : Params) (K Kf : ℝ) (Λ : Law) (x : ℕ → ℤ) (W : ℤ) (I : Inv) : Prop := ∀ (C : Coins (State c K Kf (lawI c K Kf Λ x W I)) (Fin 7)) (s : State c K Kf (lawI c K Kf Λ x W I)), s.ph ≤ 4 → ¬ s.start → ¬ (ruleOf C).failed c s → s.turn →
  (ruleOf C).safe c s → Round s → (ruleOf C).Sector c s → Due s → ∃ t, TurnMove s t ∧ GoesOver R K₀ s t

/-- **what is left of `last`** -/
def LastGeo (R : ℤ) (K₀ : Set Win.Step) (c : Params) (K Kf : ℝ) (Λ : Law) (x : ℕ → ℤ) (W : ℤ) (I : Inv) : Prop := ∀ (C : Coins (State c K Kf (lawI c K Kf Λ x W I)) (Fin 7)) (s : State c K Kf (lawI c K Kf Λ x W I)), s.ph = 5 → ¬ s.start → s.turn →
  (ruleOf C).safe c s → Round s → (ruleOf C).Sector c s → Due s → ∃ t, LastMove s t ∧ GoesOver R K₀ s t

theorem turnR_Q (k : KLine x w) (H : TurnGeo R K₀ c K Kf Λ x W I) : TurnR c K Kf (lawI c K Kf Λ x W I) m.ens (fitQ R K₀ m) := fun C s a1 a2 a3 a4 a5 a6 a7 a8 => by
  obtain ⟨t, M, G⟩ := H C s a1 a2 a3 a4 a5 a6 a7 a8
  exact ⟨Coins.to t, fun _ => ⟨M, over_Q k a2 M.ph (by omega) G⟩⟩

theorem lastR_Q (k : KLine x w) (H : LastGeo R K₀ c K Kf Λ x W I) : LastR c K Kf (lawI c K Kf Λ x W I) m.ens (fitQ R K₀ m) := fun C s a1 a2 a3 a4 a5 a6 a7 => by
  obtain ⟨t, M, G⟩ := H C s a1 a2 a3 a4 a5 a6 a7
  exact ⟨Coins.to t, fun _ => ⟨M, over_Q k a2 (show t.ph = s.ph + 1 by have := M.ph; omega) (by omega) G⟩⟩

/-- **with one region for all phases no state fits once an edge of the memory lies on the left of the board** (so `turn` of `NeedsF` is false): one edge of the memory inside the region, off `K'`, off the chain, not given up -/
theorem fitK_empty {Ω : State c K Kf (lawI c K Kf Λ x W I) → Set (ℤ × ℤ)} (ns : ¬ s.start) {i d : ℕ} {q : Win.Step} (hi : i < s.mark.past.e) (d6 : d < 6) (e : s.mark.past.p (i + 1) = s.mark.past.p i + U d) (o1 : s.mark.past.p i ∈ Ω s) (o2 : s.mark.past.p (i + 1) ∈ Ω s)
    (hq : q ∈ fine (s.mark.past.p i) d) (n1 : q ∉ s.B.chainCut) (n2 : q ∉ K₀) (n3 : ¬ s.B.Given q) : fitK Ω K₀ m s = ∅ := Set.eq_empty_of_forall_notMem fun u h => by
  have cu : q ∈ u.M := h.2.2.2.2.1 ns i hi d d6 e q hq
  rcases h.1.only _ d d6 o1 (by rw [← e]; exact o2) q hq cu with k | k | k
  exacts [n1 k, n2 k, n3 k]
end

end KagomeFront

#print axioms KagomeFront.regP_unit
#print axioms KagomeFront.front_reg
#print axioms KagomeFront.turnR_Q
#print axioms KagomeFront.lastR_Q
#print axioms KagomeFront.fitK_empty
