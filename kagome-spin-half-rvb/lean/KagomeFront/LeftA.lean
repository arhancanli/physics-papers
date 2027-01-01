/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.UnitState
import KagomeFront.Starts

/-! # What is left for line A, as a list of statements

`lawS` (LawS) is the invariant that the rule keeps true for line A (without the lost cells, which only step (d) needs).  `UnitS` is proved (`unit_state`, from `BeginningsK`); `TurnedA`, `LastA`, `BeginsA`, `FailsA`, `CloseA` are statements about ONE step, NOT proved here;
`steps_of_left` proves that they imply `Steps`, the only hypothesis of `circuit_lattice`.  `Blocks` is what step (d) has to give. -/

namespace KagomeFront

open Pic

/-- a start state at every place `A` of `K'` -/
theorem lawS_start {c : Params} {K Kf : ℝ} {i i' : ℕ} (hi : |(i : ℝ) - i'| ≤ c.K₂) (hs : ∀ j, |av j ((i' : ℤ), -(i : ℤ) - i')| ≤ c.n / 4) : ∃ t : State c K Kf (lawS c.n), t.start ∧ t.ph = 0 ∧ t.B.Γ.p t.B.a = ((i' : ℤ), -(i : ℤ) - i') := by
  obtain ⟨B', e, H⟩ := start_state (K := K) (Kf := Kf) (Λ := (lawS c.n)) hi
  obtain ⟨t, t1, t2, t3⟩ := H 0 () ⟨fun _ j => by rw [e]; exact hs j, fun h => absurd trivial h⟩
  exact ⟨t, t1, t2, by rw [t3]; exact e⟩

section

variable (c : Params) (K Kf : ℝ) (ι : Type) [Fintype ι]

/-- step (b); from `turned_move` (start at the last corner), `turned_rear` (at the node before the front), `Board.Turn.fine`, `under_tips0`, `under_tips3` and the cost of the new last ray -/
def TurnedA : Prop := ∀ (C : Coins (State c K Kf (lawS c.n)) ι) (s : State c K Kf (lawS c.n)), s.ph ≤ 4 → ¬ s.start → ¬ (ruleOf C).failed c s → s.turn → (ruleOf C).safe c s → Round s → (ruleOf C).Sector c s → Due s →
  ∃ D : Coins (State c K Kf (lawS c.n)) ι, ∀ i, TurnMove s (D.next s i)

/-- step (f); from `last_move` and `Board.cut` -/
def LastA : Prop := ∀ (C : Coins (State c K Kf (lawS c.n)) ι) (s : State c K Kf (lawS c.n)), s.ph = 5 → ¬ s.start → s.turn → (ruleOf C).safe c s → Round s → (ruleOf C).Sector c s → Due s →
  ∃ D : Coins (State c K Kf (lawS c.n)) ι, ∀ i, LastMove s (D.next s i)

/-- step (a), a try begins in phase 0 (a start in another phase is excluded by `Law.tidy`); from `fresh_state` -/
def BeginsA : Prop := ∀ (C : Coins (State c K Kf (lawS c.n)) ι) (s : State c K Kf (lawS c.n)), s.start → s.ph = 0 → ∃ D : Coins (State c K Kf (lawS c.n)) ι, c.ps ≤ (ruleOf D).chance (fun t => ¬ t.start) s ∧
  ∀ i, (ruleOf D).Fresh c s (D.next s i) ∨ ((D.next s i).start ∧ av 0 (s.B.Γ.p s.B.a) - c.K₂ ≤ av 0 ((D.next s i).B.Γ.p (D.next s i).B.a) ∧ av 0 ((D.next s i).B.Γ.p (D.next s i).B.a) ≤ av 0 (s.B.Γ.p s.B.a))

/-- step (a), after a failed try; from `lawS_start` -/
def FailsA : Prop := ∀ (C : Coins (State c K Kf (lawS c.n)) ι) (s : State c K Kf (lawS c.n)), (ruleOf C).failed c s → ∃ D : Coins (State c K Kf (lawS c.n)) ι, ∀ i, (D.next s i).start ∧
  av 0 (s.B.Γ.p s.B.a) - c.K₂ * (s.clock + 1) ≤ av 0 ((D.next s i).B.Γ.p (D.next s i).B.a) ∧ av 0 ((D.next s i).B.Γ.p (D.next s i).B.a) ≤ av 0 (s.B.Γ.p s.B.a)

/-- steps (d), (e), (f): a unit that does not touch `K'`, or one that closes the circuit with a chance of at least `pc` (Lemma 9.2) -/
def CloseA : Prop := ∀ (C : Coins (State c K Kf (lawS c.n)) ι) (s : State c K Kf (lawS c.n)), s.ph = 6 → ¬ s.start → (ruleOf C).safe c s → Round s → ∃ D : Coins (State c K Kf (lawS c.n)) ι,
  ((ruleOf D).Fall c s ∧ ∀ i, UnitMove s (D.next s i)) ∨ ((∀ i, (D.next s i).V - s.V ≤ c.J ∧ ((D.next s i).ph = 7 ∨ UnitMove s (D.next s i))) ∧ c.pc ≤ (ruleOf D).chance (fun t => t.ph = 7) s)

end

/-- **`UnitS` (proved) and five statements give `Steps`.** -/
theorem steps_of_left {c : Params} {K Kf : ℝ} (C₀ : Coins (State c K Kf (lawS c.n)) (Fin 7)) (h1 : UnitS c K Kf) (h2 : TurnedA c K Kf (Fin 7)) (h3 : LastA c K Kf (Fin 7)) (h4 : BeginsA c K Kf (Fin 7))
    (h5 : FailsA c K Kf (Fin 7)) (h6 : CloseA c K Kf (Fin 7)) : ∀ s : State c K Kf (lawS c.n), (s.start → s.ph = 0) → ∃ D : Coins (State c K Kf (lawS c.n)) (Fin 7), At D s := by
  classical
  intro s tidy
  let St : Coins (State c K Kf (lawS c.n)) (Fin 7) := { C₀ with next := fun t _ => t }
  by_cases st : s.start
  · have b1 := tidy st
    obtain ⟨D, b2, b3⟩ := h4 C₀ s st b1
    exact ⟨D, fun h => absurd st h, fun _ => ⟨b1, b2, b3⟩, fun h => absurd st h.2.1, fun _ h => absurd st h, fun _ h => absurd st h, fun _ h => absurd st h, fun _ h => absurd st h⟩
  by_cases fa : (ruleOf C₀).failed c s
  · have p0 : s.ph = 0 := fa.1
    obtain ⟨D, hD⟩ := h5 C₀ s fa
    exact ⟨D, fun _ h => absurd fa h, fun h => absurd h st, fun _ => hD, fun _ _ h => absurd fa h, fun _ _ h => absurd fa h, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  by_cases p6 : s.ph = 6
  · by_cases ok : (ruleOf C₀).safe c s ∧ Round s
    · obtain ⟨D, hD⟩ := h6 C₀ s p6 st ok.1 ok.2
      refine ⟨D, fun _ _ i => ?_, fun h => absurd h st, fun h => absurd h fa, fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ _ _ _ _ _ => hD⟩
      rcases hD with ⟨-, u⟩ | ⟨u, -⟩
      · exact Or.inr (Or.inl (u i))
      · rcases (u i).2 with q | q
        · exact Or.inr (Or.inr (Or.inr (Or.inr q)))
        · exact Or.inr (Or.inl q)
    · exact ⟨St, fun _ _ _ => Or.inl rfl, fun h => absurd h st, fun h => absurd h fa, fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ _ a b _ _ => absurd ⟨a, b⟩ ok⟩
  by_cases tu : s.turn
  · by_cases ok : (ruleOf C₀).safe c s ∧ Round s ∧ (ruleOf C₀).Sector c s ∧ Due s
    · rcases (show s.ph ≤ 4 ∨ s.ph = 5 ∨ 7 ≤ s.ph by omega) with p | p | p
      · obtain ⟨D, hD⟩ := h2 C₀ s p st fa tu ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
        exact ⟨D, fun _ _ i => Or.inr (Or.inr (Or.inl (hD i))), fun h => absurd h st, fun h => absurd h fa, fun _ _ _ h => absurd tu h, fun _ _ _ _ _ _ _ _ => hD, fun h => absurd h (by omega), fun h => absurd h p6⟩
      · obtain ⟨D, hD⟩ := h3 C₀ s p st tu ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
        exact ⟨D, fun _ _ i => Or.inr (Or.inr (Or.inr (Or.inl (hD i)))), fun h => absurd h st, fun h => absurd h fa, fun _ _ _ h => absurd tu h, fun h => absurd h (by omega), fun _ _ _ _ _ _ _ => hD, fun h => absurd h p6⟩
      · exact ⟨St, fun _ _ _ => Or.inl rfl, fun h => absurd h st, fun h => absurd h fa, fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h p6⟩
    · exact ⟨St, fun _ _ _ => Or.inl rfl, fun h => absurd h st, fun h => absurd h fa, fun _ _ _ h => absurd tu h, fun _ _ _ _ a b d e => absurd ⟨a, b, d, e⟩ ok, fun _ _ _ a b d e => absurd ⟨a, b, d, e⟩ ok,
        fun h => absurd h p6⟩
  by_cases ok : s.ph ≤ 5 ∧ (ruleOf C₀).safe c s ∧ (1 ≤ s.ph → Round s ∧ (ruleOf C₀).Sector c s)
  · obtain ⟨D, u1, u2, u3⟩ := h1 C₀ s ok.1 st tu ok.2.1 ok.2.2
    exact ⟨D, fun _ _ i => Or.inr (Or.inl (u2 i)), fun h => absurd h st, fun h => absurd h fa, fun _ _ _ _ _ _ => ⟨u1, u2, u3⟩, fun _ _ _ h => absurd h tu, fun _ _ h => absurd h tu, fun h => absurd h p6⟩
  · exact ⟨St, fun _ _ _ => Or.inl rfl, fun h => absurd h st, fun h => absurd h fa, fun a _ _ _ b d => absurd ⟨a, b, d⟩ ok, fun _ _ _ h => absurd h tu, fun _ _ h => absurd h tu, fun h => absurd h p6⟩

/-! ## Step (d), two statements (NOT proved) -/

/-- step (d): the nodes of `A` separate `e_0` from the points farther away than `n` -/
def Blocks (n : ℝ) (A : Set (ℤ × ℤ)) : Prop := ∀ (m : ℕ) (q : Walk m), q.p 0 = (0, 0) → (∃ j, n < av j (q.p m)) → ∃ i, i ≤ m ∧ q.p i ∈ A

/-- **step (d)**: `κ` is the line `K'` up to `e_0`, `κ.p x` the start and `κ.p y` the end of the arm `w`, which goes once round `e_0` (its directions grow from `0` to `5` or `6`) and meets `K'` only there -/
def ClosedA : Prop := ∀ (n : ℝ) (L m x y : ℕ) (κ : Walk L) (w : Walk m), κ.p L = (0, 0) → (∀ i, i < L → κ.D i = 1 ∨ κ.D i = 2) → x < L → y < L → w.p 0 = κ.p x → w.p m = κ.p y →
  (∀ i j, 0 < i → i < m → j ≤ L → w.p i ≠ κ.p j) → w.D 0 = 0 → (w.D (m - 1) = 5 ∨ w.D (m - 1) = 6) → (∀ i j, i ≤ m → av j (w.p i) ≤ n) →
  Blocks n ({v | ∃ i, i ≤ m ∧ v = w.p i} ∪ {v | ∃ i, min x y ≤ i ∧ i ≤ max x y ∧ v = κ.p i})

end KagomeFront
