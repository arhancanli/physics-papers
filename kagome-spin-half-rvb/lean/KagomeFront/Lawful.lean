/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Board
import KagomeFront.Phase

/-! # The walk on the lattice has the properties of Section 9

`State`: a board with the cost of its plan, the phase, a few marks, and for every node of the chain its *tag*, the phase in which the node was cut.
`UnitMove`, `TurnMove`, `LastMove`: what one step may do with the path, the chain and the tags.
`Follows`: the moves that the rule has to make in states that are safe and *round* (every node of the chain lies in the sector of its tag).  Every line is about ONE step and about paths on the lattice.
`lawful_of_follows`: a walk that follows the moves has all properties of `Rule.Lawful`. -/

namespace KagomeFront

open Finset

/-- the front lies on the last ray of the plan, and the last edge of the chain too.  Then the next unit is `K_2`, two edges of this ray; after them the final direction may be raised (`Board.ready_of_two`). -/
def Board.Half (B : Board) : Prop := B.Γ.D B.o = B.g ∧ B.Γ.D (B.o - 1) = B.g

/-- further marks of a state and the condition that the rule keeps true: which chains, plans, dead nodes and costs are legal.  `lawful_of_follows` holds for every such condition; the one of the
paper is written down in `Legal`. -/
structure Law where
  Mark : Type
  legal : (ph clock : ℕ) → (start late turn : Prop) → (V : ℝ) → Board → (tag : ℕ → ℕ) → Mark → Prop

/-- a state of the walk; `K`: a plan costs `η` for every edge, up to `K`; `Kf`: size of a try at its beginning -/
structure State (c : Params) (K Kf : ℝ) (Λ : Law) where
  ph : ℕ
  clock : ℕ
  start : Prop
  late : Prop
  turn : Prop
  V : ℝ
  B : Board
  /-- the phase in which the node number `i` of the chain was cut -/
  tag : ℕ → ℕ
  dir_eq : B.g = if ph ≤ 5 then (ph : ℤ) else 5
  below : ph ≤ 3 → ∃ i i' : ℕ, B.Γ.p B.a = ((i' : ℤ), -(i : ℤ) - i') ∧ (ph = 0 → |(i : ℝ) - i'| ≤ c.K₂)
  above : 4 ≤ ph → ph ≤ 6 → ∃ i i' : ℕ, B.Γ.p B.a = (-(i' : ℤ), (i : ℤ) + i')
  cost_ge : ¬ start → ph ≤ 6 → c.η * ((B.n : ℝ) - B.o) ≤ V + K
  /-- a plan that is only a last ray, up to its first edge -/
  cost_last : ¬ start → ph ≤ 6 → (∀ k, B.o + 1 ≤ k → k < B.n → B.Γ.D k = B.g) → V ≤ c.η * ((B.n : ℝ) - B.o) + K
  late_of : ph ≤ 5 → ¬ start → 2 * av (B.g - 1) (B.Γ.p B.o) ≤ av B.g (B.Γ.p B.o) → late
  turn_late : turn → late
  tag_le : ∀ i, B.a ≤ i → i ≤ B.o → tag i ≤ ph
  tag_mono : ∀ i j, B.a ≤ i → i ≤ j → j ≤ B.o → tag i ≤ tag j
  mark : Λ.Mark
  legal : Λ.legal ph clock start late turn V B tag mark
  fresh : ph = 0 → ¬ start → clock = 0 → ∀ i, B.a ≤ i → i ≤ B.o → tag i = 0 ∧ ∀ j, |av j (B.Γ.p i) - av j (B.Γ.p B.o)| ≤ Kf

variable {c : Params} {K Kf : ℝ} {Λ : Law} {ι : Type*} [Fintype ι]

/-- the walk as data for Section 9 -/
noncomputable def ruleOf (C : Coins (State c K Kf Λ) ι) : Rule (State c K Kf Λ) ι where
  toCoins := C
  ph := State.ph
  start := State.start
  clock := State.clock
  late := State.late
  turn := State.turn
  half := fun s => s.B.Half
  V := State.V
  r := fun s => ((s.B.rr : ℤ) : ℝ)
  front := fun s => s.B.Γ.p s.B.o
  goal := fun s => s.B.Γ.p s.B.n
  base := fun s => s.B.Γ.p s.B.a

/-- one unit with the same final direction and the same target line -/
structure UnitMove (s t : State c K Kf Λ) : Prop where
  low : s.ph ≤ 6
  ph : t.ph = s.ph
  start : ¬ t.start
  clock : t.clock = s.clock + 1
  path : Ahead s.B t.B ∨ Renew s.B t.B
  tag : ∀ i, t.B.a ≤ i → i ≤ t.B.o → (i ≤ s.B.o ∧ t.B.Γ.p i = s.B.Γ.p i ∧ t.tag i = s.tag i) ∨ (t.B.o ≤ i + 2 ∧ t.tag i = t.ph)
  late : t.late → s.late ∨ 2 * av (s.B.g - 1) (t.B.Γ.p t.B.o) ≤ av s.B.g (t.B.Γ.p t.B.o) + c.K₂
  late' : s.late → t.late

/-- step (b): the final direction is raised.  The new chain is a part `a', ..., a' + m` of the old one that ends at the old front or one node before it; for `g + 1 ≥ 4` it begins on `h` (`State.above`). -/
structure TurnMove (s t : State c K Kf Λ) : Prop where
  turn : s.turn
  low : s.ph ≤ 4
  ph : t.ph = s.ph + 1
  start : ¬ t.start
  chain : ∃ a' m, s.B.a ≤ a' ∧ t.B.o = t.B.a + m ∧ a' + m ≤ s.B.o ∧ s.B.o ≤ a' + m + 1 ∧
    ∀ i, i ≤ m → t.B.Γ.p (t.B.a + i) = s.B.Γ.p (a' + i) ∧ t.tag (t.B.a + i) = s.tag (a' + i)
  far : c.n ≤ av (s.B.g + 1) (t.B.Γ.p t.B.n)
  cost : t.V ≤ c.η * (av (s.B.g + 1) (t.B.Γ.p t.B.n) - av (s.B.g + 1) (t.B.Γ.p t.B.o)) + c.K₂ * (1 + (s.V - c.η * ((s.B.rr : ℤ) : ℝ)) + c.K₁)
  late : t.late → 2 * av s.B.g (t.B.Γ.p t.B.o) ≤ av (s.B.g + 1) (t.B.Γ.p t.B.o) + c.K₂

/-- step (f): the target line is put anew -/
structure LastMove (s t : State c K Kf Λ) : Prop where
  turn : s.turn
  low : s.ph = 5
  ph : t.ph = 6
  start : ¬ t.start
  a : t.B.a = s.B.a
  o : t.B.o = s.B.o
  chain : ∀ i, s.B.a ≤ i → i ≤ s.B.o → t.B.Γ.p i = s.B.Γ.p i ∧ t.tag i = s.tag i
  below : s.B.top ≤ advance 5 (t.B.Γ.p t.B.n)
  cost : t.V ≤ c.K₂ * (1 + (s.V - c.η * ((s.B.rr : ℤ) : ℝ)) + c.K₁)

/-- every node of the chain lies in the sector of the phase in which it was cut -/
def Round (s : State c K Kf Λ) : Prop := ∀ i, s.B.a ≤ i → i ≤ s.B.o → s.tag i ≤ 5 →
  c.n / 1048576 ≤ av ((s.tag i : ℤ) - 1) (s.B.Γ.p i) ∧ c.n / 1048576 ≤ av (s.tag i) (s.B.Γ.p i)

/-- the plan is hardly more than its last ray, and the front is not far from the place where the final direction is due to be raised; its advance `g + 1` is at least `n / 2^22` already -/
def Due (s : State c K Kf Λ) : Prop := s.V - c.η * ((s.B.rr : ℤ) : ℝ) ≤ c.η * c.n / 2097152 ∧
  2 * av (s.B.g - 1) (s.B.Γ.p s.B.o) ≤ av s.B.g (s.B.Γ.p s.B.o) + c.n / 131072 ∧ av (s.B.g - 1) (s.B.Γ.p s.B.o) + c.n / 4194304 ≤ av s.B.g (s.B.Γ.p s.B.o)

/-- **What the rule does in the state `s`.**  In a state that is not safe or not round it may do nothing (`moves`). -/
structure At (C : Coins (State c K Kf Λ) ι) (s : State c K Kf Λ) : Prop where
  moves : ¬ s.start → ¬ (ruleOf C).failed c s → ∀ i, C.next s i = s ∨ UnitMove s (C.next s i) ∨ TurnMove s (C.next s i) ∨ LastMove s (C.next s i) ∨ (C.next s i).ph = 7
  /-- (a) a try begins at a node of `K'` -/
  begins : s.start → s.ph = 0 ∧ c.ps ≤ (ruleOf C).chance (fun t => ¬ t.start) s ∧ ∀ i, (ruleOf C).Fresh c s (C.next s i) ∨
    ((C.next s i).start ∧ av 0 (s.B.Γ.p s.B.a) - c.K₂ ≤ av 0 ((C.next s i).B.Γ.p (C.next s i).B.a) ∧ av 0 ((C.next s i).B.Γ.p (C.next s i).B.a) ≤ av 0 (s.B.Γ.p s.B.a))
  /-- (a) after a failed try the next one begins a little higher -/
  fails : (ruleOf C).failed c s → ∀ i, (C.next s i).start ∧ av 0 (s.B.Γ.p s.B.a) - c.K₂ * (s.clock + 1) ≤ av 0 ((C.next s i).B.Γ.p (C.next s i).B.a) ∧
    av 0 ((C.next s i).B.Γ.p (C.next s i).B.a) ≤ av 0 (s.B.Γ.p s.B.a)
  /-- **(8.1) with Lemmas 7.3 and 7.4**; `Sector` of the front is needed for the directions of the last 34 edges (`low_of`) -/
  unit : s.ph ≤ 5 → ¬ s.start → ¬ (ruleOf C).failed c s → ¬ s.turn → (ruleOf C).safe c s → (1 ≤ s.ph → Round s ∧ (ruleOf C).Sector c s) →
    (ruleOf C).Fall c s ∧ (∀ i, UnitMove s (C.next s i)) ∧ (s.late → (ruleOf C).Two c.p₀ State.turn (fun t => t.B.Half) s)
  /-- (b) -/
  turned : s.ph ≤ 4 → ¬ s.start → ¬ (ruleOf C).failed c s → s.turn → (ruleOf C).safe c s → Round s → (ruleOf C).Sector c s → Due s → ∀ i, TurnMove s (C.next s i)
  /-- (f) -/
  last : s.ph = 5 → ¬ s.start → s.turn → (ruleOf C).safe c s → Round s → (ruleOf C).Sector c s → Due s → ∀ i, LastMove s (C.next s i)
  /-- (d), (e), (f) -/
  close : s.ph = 6 → ¬ s.start → (ruleOf C).safe c s → Round s → c.n / 1048576 ≤ av 5 (s.B.Γ.p s.B.o) → s.V - c.η * ((s.B.rr : ℤ) : ℝ) ≤ c.η * c.n / 2097152 → ((ruleOf C).Fall c s ∧ ∀ i, UnitMove s (C.next s i)) ∨
    ((∀ i, (C.next s i).V - s.V ≤ c.J ∧ ((C.next s i).ph = 7 ∨ UnitMove s (C.next s i))) ∧ c.pc ≤ (ruleOf C).chance (fun t => t.ph = 7) s)

/-- the walk follows the rule in every state -/
def Follows (C : Coins (State c K Kf Λ) ι) : Prop := ∀ s, At C s

/-- relations between the constants -/
structure Room (c : Params) (K Kf : ℝ) : Prop where
  η : 0 < c.η
  J : 0 ≤ c.J
  K0 : 0 ≤ K
  K₁ : K + c.J + 2 * c.η ≤ c.K₁
  Kf2 : 2 ≤ Kf
  K₂ : Kf + 2 ≤ c.K₂
  n : Kf ≤ c.n / 1048576

section

variable {C : Coins (State c K Kf Λ) ι} (h : Room c K Kf)

theorem dir_g (s : State c K Kf Λ) : (ruleOf C).dir s = s.B.g := s.dir_eq.symm

theorem UnitMove.g {s t : State c K Kf Λ} (M : UnitMove s t) : t.B.g = s.B.g := by rw [t.dir_eq, s.dir_eq, M.ph]

theorem UnitMove.a {s t : State c K Kf Λ} (M : UnitMove s t) : t.B.a = s.B.a := by
  rcases M.path with A | ⟨y, V⟩
  · exact A.a
  · exact V.a

include h

/-- Lemma 7.2 and Lemma 8.1 for one unit -/
theorem UnitMove.stay {s t : State c K Kf Λ} (M : UnitMove s t) (ns : ¬ s.start) (rise : t.V - s.V ≤ c.J) : (ruleOf C).Stay c s t := by
  have hg := M.g
  have hη := h.η
  have G := move_goal hg M.path
  have T := move_two hg M.path
  have e1 : t.B.rr = advance t.B.g (t.B.Γ.p t.B.n) - t.B.top := rfl
  have e2 : s.B.rr = advance s.B.g (s.B.Γ.p s.B.n) - s.B.top := rfl
  rw [hg] at e1
  have two : s.B.rr - 2 ≤ t.B.rr := by omega
  have two' : ((s.B.rr : ℤ) : ℝ) - 2 ≤ ((t.B.rr : ℤ) : ℝ) := by exact_mod_cast two
  refine ⟨M.ph, M.start, M.clock, move_base M.path, ?_, ?_, two', fun lower => ?_, fun l => ?_, M.late'⟩
  · rw [dir_g]; exact G.1
  · rw [dir_g]; exact G.2
  · have lower' : t.B.rr < s.B.rr := by exact_mod_cast (show ((t.B.rr : ℤ) : ℝ) < ((s.B.rr : ℤ) : ℝ) from lower)
    change t.V - c.η * ((t.B.rr : ℤ) : ℝ) ≤ c.K₁
    have K1 := h.K₁
    have J0 := h.J
    rcases move_down hg M.path lower' with ⟨D, l⟩ | ⟨D, l⟩
    · have v := t.cost_last M.start (by rw [M.ph]; exact M.low) D
      have l' : (t.B.n : ℝ) - t.B.o ≤ ((t.B.rr : ℤ) : ℝ) := by exact_mod_cast l
      have := mul_le_mul_of_nonneg_left l' hη.le
      linarith
    · have v := s.cost_last ns M.low D
      have l' : (s.B.n : ℝ) - s.B.o ≤ ((s.B.rr : ℤ) : ℝ) := by exact_mod_cast l
      have h1 := mul_le_mul_of_nonneg_left l' hη.le
      have h2 := mul_le_mul_of_nonneg_left two' hη.le
      linarith
  · rw [dir_g]; exact M.late l

/-- the numbers of a plan: `plan` in `Lawful` -/
theorem State.plan (s : State c K Kf Λ) (ns : ¬ s.start) (p : s.ph ≤ 6) : 0 ≤ ((s.B.rr : ℤ) : ℝ) ∧
    |c.η * (av s.B.g (s.B.Γ.p s.B.n) - av s.B.g (s.B.Γ.p s.B.o) - ((s.B.rr : ℤ) : ℝ))| ≤ s.V - c.η * ((s.B.rr : ℤ) : ℝ) + c.K₁ ∧
    |c.η * (av (s.B.g - 1) (s.B.Γ.p s.B.n) - av (s.B.g - 1) (s.B.Γ.p s.B.o))| ≤ s.V - c.η * ((s.B.rr : ℤ) : ℝ) + c.K₁ := by
  have hη := h.η
  have K1 := h.K₁
  have J0 := h.J
  have v := s.cost_ge ns p
  obtain ⟨n1, n2, n3, n4⟩ := s.B.plan_num
  have m1 : av s.B.g (s.B.Γ.p s.B.n) - av s.B.g (s.B.Γ.p s.B.o) ≤ (s.B.n : ℝ) - s.B.o := by unfold av; exact_mod_cast n1
  have m2 : ((s.B.rr : ℤ) : ℝ) ≤ av s.B.g (s.B.Γ.p s.B.n) - av s.B.g (s.B.Γ.p s.B.o) := by unfold av; exact_mod_cast n2
  have m3 : -((s.B.n : ℝ) - s.B.o - ((s.B.rr : ℤ) : ℝ)) ≤ av (s.B.g - 1) (s.B.Γ.p s.B.n) - av (s.B.g - 1) (s.B.Γ.p s.B.o) := by unfold av; exact_mod_cast n3
  have m4 : av (s.B.g - 1) (s.B.Γ.p s.B.n) - av (s.B.g - 1) (s.B.Γ.p s.B.o) ≤ (s.B.n : ℝ) - s.B.o - ((s.B.rr : ℤ) : ℝ) := by unfold av; exact_mod_cast n4
  refine ⟨by exact_mod_cast s.B.rr_pos.le, ?_, ?_⟩
  · have a1 := mul_le_mul_of_nonneg_left m1 hη.le
    have a2 := mul_le_mul_of_nonneg_left m2 hη.le
    rw [abs_le]; constructor <;> linarith
  · have a1 := mul_le_mul_of_nonneg_left m3 hη.le
    have a2 := mul_le_mul_of_nonneg_left m4 hη.le
    rw [abs_le]; constructor <;> linarith

/-- every node of the chain was close to the front at a time that belongs to its tag -/
def Stamped (f : ℕ → State c K Kf Λ) (τ k : ℕ) : Prop := ∀ i, (f k).B.a ≤ i → i ≤ (f k).B.o →
  ∃ l, τ ≤ l ∧ l ≤ k ∧ (f l).ph = (f k).tag i ∧ ∀ j, |av j ((f k).B.Γ.p i) - av j ((f l).B.Γ.p (f l).B.o)| ≤ Kf

theorem stamped (F : Follows C) {N : ℕ} {s : State c K Kf Λ} {f : ℕ → State c K Kf Λ} (hs : (ruleOf C).Path N s f) {τ : ℕ} :
    ∀ k, τ ≤ k → k ≤ N → (ruleOf C).Began c f τ k → (f k).ph ≤ 6 → Stamped f τ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _ b _ i h1 h2
    obtain ⟨t1, t2⟩ := (f τ).fresh b.2.1 (b.2.2.2 τ le_rfl le_rfl).1 b.2.2.1 i h1 h2
    exact ⟨τ, le_rfl, le_rfl, by rw [t1]; exact b.2.1, t2⟩
  | succ k hk ih =>
    intro hN b p6
    have b' : (ruleOf C).Began c f τ k := ⟨hk, b.2.1, b.2.2.1, fun j a1 a2 => b.2.2.2 j a1 (by omega)⟩
    obtain ⟨q1, q2⟩ := b.2.2.2 k hk (by omega)
    obtain ⟨i0, hi0⟩ := hs.2 k (by omega)
    have mv := (F (f k)).moves q1 q2 i0
    change f (k + 1) = C.next (f k) i0 at hi0
    rw [← hi0] at mv
    have old : (f k).ph ≤ 6 → Stamped f τ k := fun h => ih (by omega) b' h
    rcases mv with e | M | M | M | e
    · intro i h1 h2
      rw [e] at h1 h2 p6
      obtain ⟨l, l1, l2, l3, l4⟩ := old p6 i h1 h2
      exact ⟨l, l1, by omega, by rw [e]; exact l3, by rw [e]; exact l4⟩
    · intro i h1 h2
      rcases M.tag i h1 h2 with ⟨u1, u2, u3⟩ | ⟨u1, u2⟩
      · obtain ⟨l, l1, l2, l3, l4⟩ := old M.low i (by rw [← M.a]; exact h1) u1
        exact ⟨l, l1, by omega, by rw [u3]; exact l3, by rw [u2]; exact l4⟩
      · refine ⟨k + 1, by omega, le_rfl, u2.symm, fun j => ?_⟩
        have := (f (k + 1)).B.Γ.near j h2 u1 (f (k + 1)).B.o_lt.le
        rw [abs_sub_comm]
        push_cast at this
        exact this.trans h.Kf2
    · obtain ⟨a', m, c1, c2, c3, c4, c5⟩ := M.chain
      intro i h1 h2
      obtain ⟨i', rfl⟩ : ∃ i', i = (f (k + 1)).B.a + i' := ⟨i - (f (k + 1)).B.a, by omega⟩
      obtain ⟨d1, d2⟩ := c5 i' (by omega)
      obtain ⟨l, l1, l2, l3, l4⟩ := old (by have := M.low; omega) (a' + i') (by omega) (by omega)
      exact ⟨l, l1, by omega, by rw [d2]; exact l3, by rw [d1]; exact l4⟩
    · intro i h1 h2
      rw [M.a] at h1
      rw [M.o] at h2
      obtain ⟨d1, d2⟩ := M.chain i h1 h2
      obtain ⟨l, l1, l2, l3, l4⟩ := old (by have := M.low; omega) i h1 h2
      exact ⟨l, l1, by omega, by rw [d2]; exact l3, by rw [d1]; exact l4⟩
    · omega

/-- on a tame path every state is round -/
theorem round_of {f : ℕ → State c K Kf Λ} {τ k : ℕ} (T : (ruleOf C).Tame c f τ k) (S : Stamped f τ k) : Round (f k) := by
  intro i h1 h2 h5
  obtain ⟨l, l1, l2, l3, l4⟩ := S i h1 h2
  have q := T.1 l l1 l2 (by change (f l).ph ≤ 5; omega)
  rw [Rule.dir_of (w := ruleOf C) (g := (f k).tag i) l3 h5] at q
  obtain ⟨q1, q2⟩ := q
  change c.n / 524288 ≤ av (((f k).tag i : ℤ) - 1) ((f l).B.Γ.p (f l).B.o) at q1
  change c.n / 524288 ≤ av ((f k).tag i : ℤ) ((f l).B.Γ.p (f l).B.o) at q2
  have a1 := abs_le.mp (l4 (((f k).tag i : ℤ) - 1))
  have a2 := abs_le.mp (l4 ((f k).tag i : ℤ))
  have := h.n
  constructor <;> linarith [a1.1, a2.1]

/-- a node of the chain on the left of `e_0` (or on `h`) was not cut in the phases 0 and 1 -/
theorem tag_two {s : State c K Kf Λ} (R : Round s) {i : ℕ} (h1 : s.B.a ≤ i) (h2 : i ≤ s.B.o) (h0 : av 0 (s.B.Γ.p i) ≤ 0) : 2 ≤ s.tag i := by
  by_contra hh
  obtain ⟨r1, r2⟩ := R i h1 h2 (by omega)
  have := h.n; have := h.Kf2
  rcases (show s.tag i = 0 ∨ s.tag i = 1 by omega) with e | e
  · rw [e] at r2
    have : av ((0 : ℕ) : ℤ) (s.B.Γ.p i) = av 0 (s.B.Γ.p i) := rfl
    linarith
  · rw [e] at r1
    have : av (((1 : ℕ) : ℤ) - 1) (s.B.Γ.p i) = av 0 (s.B.Γ.p i) := by norm_num
    linarith

theorem State.above_zero (s : State c K Kf Λ) (h4 : 4 ≤ s.ph) (h6 : s.ph ≤ 6) : av 0 (s.B.Γ.p s.B.a) ≤ 0 := by
  obtain ⟨i, i', e⟩ := s.above h4 h6
  rw [e]
  have : advance 0 (-(i' : ℤ), (i : ℤ) + i') = -i' := by simp [advance, adv]
  unfold av
  rw [this]
  exact_mod_cast (by omega : -(i' : ℤ) ≤ 0)

/-- **The chain crosses `h`.**  When the final direction `3` is raised, the chain has a node straight above `e_0`; it was cut in phase `2`, so (`tag_mono`) all later nodes were cut in the phases `2` and `3`. -/
theorem crosses {s : State c K Kf Λ} (R : Round s) (S : (ruleOf C).Sector c s) (p3 : s.ph = 3) :
    ∃ i, s.B.a ≤ i ∧ i ≤ s.B.o ∧ s.tag i = 2 ∧ (s.B.Γ.p i).1 = 0 ∧ 0 < (s.B.Γ.p i).2 := by
  classical
  have hn := h.n; have hf := h.Kf2
  have a0 : ∀ v : ℤ × ℤ, av 0 v = (v.1 : ℝ) := fun v => by unfold av advance adv; simp
  have a1 : ∀ v : ℤ × ℤ, av 1 v = (v.1 : ℝ) + v.2 := fun v => by unfold av advance adv; norm_num
  have a3 : ∀ v : ℤ × ℤ, av 3 v = -(v.1 : ℝ) := fun v => by unfold av advance adv; norm_num
  have front : (s.B.Γ.p s.B.o).1 ≤ 0 := by
    have q := (S (by change s.ph ≤ 5; omega)).2
    rw [Rule.dir_of (w := ruleOf C) (g := 3) p3 (by norm_num)] at q
    change c.n / 524288 ≤ av 3 (s.B.Γ.p s.B.o) at q
    rw [a3] at q
    have : ((s.B.Γ.p s.B.o).1 : ℝ) ≤ 0 := by linarith
    exact_mod_cast this
  have base : 0 ≤ (s.B.Γ.p s.B.a).1 := by
    obtain ⟨i, i', e, -⟩ := s.below (by omega)
    rw [e]; exact Int.natCast_nonneg _
  have ex : ∃ i, s.B.a ≤ i ∧ (s.B.Γ.p i).1 ≤ 0 := ⟨s.B.o, s.B.a_le, front⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec ex
  have h3 : Nat.find ex ≤ s.B.o := Nat.find_min' ex ⟨s.B.a_le, front⟩
  have no := fun j (hj : j < Nat.find ex) => Nat.find_min ex hj
  generalize Nat.find ex = i at h1 h2 h3 no
  have x0 : (s.B.Γ.p i).1 = 0 := by
    rcases Nat.lt_or_ge s.B.a i with hi | hi
    · have p1 := no (i - 1) (by omega)
      have l := (s.B.Γ.lip 0 (i - 1) 1 (by have := s.B.o_lt; omega)).1
      rw [show i - 1 + 1 = i by omega] at l
      have e0 : ∀ v : ℤ × ℤ, advance 0 v = v.1 := fun v => by unfold advance adv; simp
      rw [e0, e0] at l
      have : ¬ (s.B.Γ.p (i - 1)).1 ≤ 0 := fun hh => p1 ⟨by omega, hh⟩
      push_cast at l
      omega
    · obtain rfl : i = s.B.a := by omega
      omega
  have t3 : s.tag i ≤ 3 := (s.tag_le i h1 h3).trans p3.le
  obtain ⟨r1, r2⟩ := R i h1 h3 (by omega)
  have xr : ((s.B.Γ.p i).1 : ℝ) = 0 := by exact_mod_cast x0
  rcases (show s.tag i = 0 ∨ s.tag i = 1 ∨ s.tag i = 2 ∨ s.tag i = 3 by omega) with e | e | e | e
  · rw [e] at r2
    change _ ≤ av 0 (s.B.Γ.p i) at r2
    rw [a0, xr] at r2; linarith
  · rw [e, show ((1 : ℕ) : ℤ) - 1 = 0 by norm_num, a0, xr] at r1; linarith
  · rw [e, show ((2 : ℕ) : ℤ) - 1 = 1 by norm_num, a1, xr] at r1
    refine ⟨i, h1, h3, e, x0, ?_⟩
    have : (0 : ℝ) < ((s.B.Γ.p i).2 : ℝ) := by linarith
    exact_mod_cast this
  · rw [e] at r2
    change _ ≤ av 3 (s.B.Γ.p i) at r2
    rw [a3, xr] at r2; linarith

/-- the nodes of the chain are not older than the phase `g - 3` -/
theorem tag_ge {s : State c K Kf Λ} (R : Round s) (p : s.ph ≤ 6) {i : ℕ} (h1 : s.B.a ≤ i) (h2 : i ≤ s.B.o) : s.B.g ≤ s.tag i + 3 := by
  have d := s.dir_eq
  rcases Nat.lt_or_ge s.ph 4 with h' | h'
  · rw [if_pos (by omega)] at d; omega
  · have t := tag_two h R le_rfl s.B.a_le (s.above_zero h h' p)
    have := s.tag_mono s.B.a i le_rfl h1 h2
    split_ifs at d <;> omega

/-- **A walk that follows the moves has the properties of Section 9.** -/
theorem lawful_of_follows (F : Follows C) : (ruleOf C).Lawful c where
  begins := fun s => (F s).begins
  fails := fun s => (F s).fails
  below := fun s p => s.below p
  above := fun s p q => s.above p q
  plan := fun s p ns => by
    obtain ⟨a1, a2, a3⟩ := s.plan h ns p
    rw [dir_g]; exact ⟨a1, a2, a3⟩
  unit := fun s p ns nf nt sf => by
    obtain ⟨u1, u2, -⟩ := (F s).unit (by change s.ph = 0 at p; omega) ns nf nt sf (fun h' => by change s.ph = 0 at p; omega)
    exact ⟨u1, fun i => (u2 i).stay h ns (u1.2.1 i)⟩
  unit' := fun N s f hs τ k hk b T p1 p5 nt sf => by
    have R := round_of h T (stamped h F hs k b.1 hk.le b (by change (f k).ph ≤ 5 at p5; omega))
    obtain ⟨ns, nf⟩ := b.2.2.2 k b.1 le_rfl
    obtain ⟨u1, u2, -⟩ := (F (f k)).unit p5 ns nf nt sf (fun _ => ⟨R, T.1 k b.1 le_rfl⟩)
    exact ⟨u1, fun i => (u2 i).stay h ns (u1.2.1 i)⟩
  late := fun s p ns l => by rw [dir_g] at l; exact s.late_of p ns l
  raise := fun N s f hs τ k hk b T p5 nt sf l => by
    have R := round_of h T (stamped h F hs k b.1 hk.le b (by change (f k).ph ≤ 5 at p5; omega))
    obtain ⟨ns, nf⟩ := b.2.2.2 k b.1 le_rfl
    exact ((F (f k)).unit p5 ns nf nt sf (fun _ => ⟨R, T.1 k b.1 le_rfl⟩)).2.2 l
  turn_late := fun s => s.turn_late
  turned := fun N s f hs τ k hk b T p4 tu sf => by
    have R := round_of h T (stamped h F hs k b.1 hk.le b (by change (f k).ph ≤ 4 at p4; omega))
    obtain ⟨ns, nf⟩ := b.2.2.2 k b.1 le_rfl
    obtain ⟨d1, d2⟩ := T.2 (by omega) tu
    rw [dir_g] at d2
    obtain ⟨i, hi⟩ := hs.2 k hk
    have M := (F (f k)).turned p4 ns nf tu sf R (T.1 k b.1 le_rfl) ⟨d1, d2⟩ i
    change f (k + 1) = C.next (f k) i at hi
    rw [← hi] at M
    refine ⟨M.ph, M.start, fun j => ?_, by rw [dir_g]; exact M.far, by rw [dir_g]; exact M.cost, fun l => by rw [dir_g]; exact M.late l⟩
    obtain ⟨a', m, c1, c2, c3, c4, c5⟩ := M.chain
    have e := (c5 m le_rfl).1
    rw [← c2] at e
    change |av j ((f (k + 1)).B.Γ.p (f (k + 1)).B.o) - av j ((f k).B.Γ.p (f k).B.o)| ≤ c.K₂
    rw [e, abs_sub_comm]
    have := (f k).B.Γ.near j c3 c4 (f k).B.o_lt.le
    push_cast at this
    have := h.Kf2; have := h.K₂
    linarith
  last := fun N s f hs τ k hk b T p5 tu sf => by
    have R := round_of h T (stamped h F hs k b.1 hk.le b (by change (f k).ph = 5 at p5; omega))
    obtain ⟨ns, nf⟩ := b.2.2.2 k b.1 le_rfl
    obtain ⟨d1, d2⟩ := T.2 (by omega) tu
    rw [dir_g] at d2
    obtain ⟨i, hi⟩ := hs.2 k hk
    have M := (F (f k)).last p5 ns tu sf R (T.1 k b.1 le_rfl) ⟨d1, d2⟩ i
    change f (k + 1) = C.next (f k) i at hi
    rw [← hi] at M
    have g5 : (f k).B.g = 5 := by rw [(f k).dir_eq, if_pos (by change (f k).ph = 5 at p5; omega), show (f k).ph = 5 from p5]; rfl
    refine ⟨M.ph, M.start, fun j => ?_, ?_, M.cost⟩
    · change |av j ((f (k + 1)).B.Γ.p (f (k + 1)).B.o) - av j ((f k).B.Γ.p (f k).B.o)| ≤ c.K₂
      rw [M.o, (M.chain _ (f k).B.a_le le_rfl).1, sub_self, abs_zero]
      have := h.Kf2; have := h.K₂; linarith
    · change av 5 ((f k).B.Γ.p (f k).B.n) - (((f k).B.rr : ℤ) : ℝ) ≤ av 5 ((f (k + 1)).B.Γ.p (f (k + 1)).B.n)
      have e : (f k).B.rr = advance (f k).B.g ((f k).B.Γ.p (f k).B.n) - (f k).B.top := rfl
      rw [g5] at e
      have := M.below
      unfold av
      exact_mod_cast (by omega)
  close := fun N s f hs τ k hk b T p6 sf lo hX => by
    have R := round_of h T (stamped h F hs k b.1 hk.le b (by change (f k).ph = 6 at p6; omega))
    obtain ⟨ns, nf⟩ := b.2.2.2 k b.1 le_rfl
    have p6' : (f k).ph = 6 := p6
    have g5 : (f k).B.g = 5 := by rw [(f k).dir_eq, if_neg (by omega)]
    have st : ∀ t : State c K Kf Λ, UnitMove (f k) t → (ruleOf C).StayLast (f k) t := fun t M =>
      ⟨M.ph.trans p6', M.start, by have := (move_goal M.g M.path).1; rw [g5] at this; exact this⟩
    rcases (F (f k)).close p6 ns sf R lo hX with ⟨u1, u2⟩ | ⟨u1, u2⟩
    · exact Or.inl ⟨u1, fun i => st _ (u2 i)⟩
    · exact Or.inr ⟨fun i => ⟨(u1 i).1, (u1 i).2.imp id (st _)⟩, u2⟩
  jump := fun N s f hs τ k hk b T p6 nt sf q6 => by
    have p6' : (f k).ph ≤ 6 := p6
    have S := stamped h F hs k b.1 hk.le b p6
    have R := round_of h T S
    obtain ⟨ns, nf⟩ := b.2.2.2 k b.1 le_rfl
    have h2 := h.Kf2; have h3 := h.K₂
    have now : (ruleOf C).Older f τ k ((ruleOf C).dir (f k)) k := by
      refine ⟨b.1, le_rfl, ?_⟩
      rw [dir_g, (f k).dir_eq]
      change _ ≤ ((f k).ph : ℤ) + 3
      split_ifs <;> omega
    obtain ⟨i, hi⟩ := hs.2 k hk
    have mv := (F (f k)).moves ns nf i
    change f (k + 1) = C.next (f k) i at hi
    rw [← hi] at mv
    change ∃ j, _ ∧ ∀ i, |av i ((f (k + 1)).B.Γ.p (f (k + 1)).B.o) - av i ((f j).B.Γ.p (f j).B.o)| ≤ c.K₂
    rcases mv with e | M | M | M | e
    · refine ⟨k, now, fun j => ?_⟩
      rw [e, sub_self, abs_zero]; linarith
    · rcases M.path with A | ⟨y, V⟩
      · refine ⟨k, now, fun j => ?_⟩
        have l1 := A.lt; have l2 := A.le; have l3 := (f (k + 1)).B.o_lt; have l4 := A.n
        rw [A.p _ (by omega)]
        have := (f k).B.Γ.near j l1.le l2 (by omega)
        push_cast at this
        linarith
      · have yo := V.y_le; have yv := V.y_lt; have y1 := V.a_le; have ea := V.a; have y2 := V.o_ge; have y3 := V.o_le
        have e := V.p y le_rfl
        have tip : ∀ j, |av j ((f (k + 1)).B.Γ.p (f (k + 1)).B.o) - av j ((f k).B.Γ.p y)| ≤ 1 := fun j => by
          rw [← e]
          have := (f (k + 1)).B.Γ.near j y2 y3 (f (k + 1)).B.o_lt.le
          push_cast at this; exact this
        rcases Nat.lt_or_ge y (f k).B.o with l | l
        · obtain ⟨l0, l1, l2, l3, l4⟩ := S y y1 l.le
          refine ⟨l0, ⟨l1, l2, ?_⟩, fun j => ?_⟩
          · rw [dir_g]
            change _ ≤ ((f l0).ph : ℤ) + 3
            rw [l3]
            exact tag_ge h R p6' y1 l.le
          · have b1 := abs_le.mp (tip j)
            have b2 := abs_le.mp (l4 j)
            rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
        · refine ⟨k, now, fun j => ?_⟩
          have b1 := abs_le.mp (tip j)
          have b2 := (f k).B.Γ.near j l (show y ≤ (f k).B.o + 1 by omega) yv.le
          push_cast at b2
          have b2 := abs_le.mp b2
          rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
    · exact absurd ⟨by have := M.low; change (f k).ph ≤ 5; omega, M.turn⟩ nt
    · exact absurd ⟨by have := M.low; change (f k).ph ≤ 5; omega, M.turn⟩ nt
    · exact absurd q6 (by change ¬ (f (k + 1)).ph ≤ 6; omega)
  chain := fun N s f hs τ k hk b T p4 tu sf => by
    have p4' : (f k).ph ≤ 4 := p4
    have S := stamped h F hs k b.1 hk.le b (by omega)
    have R := round_of h T S
    obtain ⟨ns, nf⟩ := b.2.2.2 k b.1 le_rfl
    obtain ⟨d1, d2⟩ := T.2 (by omega) tu
    rw [dir_g] at d2
    obtain ⟨i, hi⟩ := hs.2 k hk
    have M := (F (f k)).turned p4 ns nf tu sf R (T.1 k b.1 le_rfl) ⟨d1, d2⟩ i
    change f (k + 1) = C.next (f k) i at hi
    rw [← hi] at M
    obtain ⟨a', m, c1, c2, c3, c4, c5⟩ := M.chain
    obtain ⟨j, j1, j2, j3⟩ := (f (k + 1)).B.top_at
    obtain ⟨j', rfl⟩ : ∃ j', j = (f (k + 1)).B.a + j' := ⟨j - (f (k + 1)).B.a, by omega⟩
    obtain ⟨e1, e2⟩ := c5 j' (by omega)
    obtain ⟨l0, l1, l2, l3, l4⟩ := S (a' + j') (by omega) (by omega)
    have dk := (f k).dir_eq
    rw [if_pos (by omega)] at dk
    have dt := (f (k + 1)).dir_eq
    rw [if_pos (by have := M.ph; omega), M.ph] at dt
    have gt : (f (k + 1)).B.g = (f k).B.g + 1 := by rw [dt, dk]; push_cast; ring
    refine ⟨l0, ⟨l1, l2, ?_⟩, ?_⟩
    · rw [dir_g, dk]
      change ((f k).ph : ℤ) + 1 ≤ ((f l0).ph : ℤ) + 3
      rw [l3]
      rcases Nat.lt_or_ge (f k).ph 3 with h' | h'
      · omega
      · have z := (f (k + 1)).above_zero h (by have := M.ph; omega) (by have := M.ph; omega)
        have e0 := (c5 0 (by omega)).1
        rw [add_zero, add_zero] at e0
        rw [e0] at z
        have t := tag_two h R c1 (by omega) z
        have := (f k).tag_mono a' (a' + j') c1 (by omega) (by omega)
        omega
    · rw [dir_g]
      change av ((f k).B.g + 1) ((f (k + 1)).B.Γ.p (f (k + 1)).B.n) - (((f (k + 1)).B.rr : ℤ) : ℝ) ≤ av ((f k).B.g + 1) ((f l0).B.Γ.p (f l0).B.o) + c.K₂
      have e : (f (k + 1)).B.rr = advance (f (k + 1)).B.g ((f (k + 1)).B.Γ.p (f (k + 1)).B.n) - (f (k + 1)).B.top := rfl
      rw [← j3, gt, e1] at e
      have b2 := abs_le.mp (l4 ((f k).B.g + 1))
      have e' : (((f (k + 1)).B.rr : ℤ) : ℝ) = av ((f k).B.g + 1) ((f (k + 1)).B.Γ.p (f (k + 1)).B.n) - av ((f k).B.g + 1) ((f k).B.Γ.p (a' + j')) := by unfold av; rw [e]; push_cast; ring
      rw [e']
      have := h.Kf2; have := h.K₂
      linarith [b2.2]

end

end KagomeFront
