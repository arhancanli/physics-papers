/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Fine
import KagomeFront.Closed
import KagomeFront.Walker

/-! # The law with `K'`, the memory of the arm and the lost cells, on top of any law

`lawS` and `lawF` ask NOTHING of a state with `ph = 7`.  In `lawK Λ` such a state has a circuit in the sense of the text (`Surrounds`, Circle.lean): `lawK_closed`.  `Λ` is any law (`lawF f n` for the lines A, B, C); the state as `Λ` sees it is part of the memory, so `UnitF`, `TurnedF`, `BeginsF`,
`FailsF` are used as they are.  `W`: in the phase `g = 5` the walk is `late` as soon as the front is at most `W` before the middle line of `K'` (`-2 x - y <= W`), or if it is so for `Λ`, and step (f) follows at once, without `Ready`.  `LastK`, `CloseK`: the statements that replace `LastA`, `CloseA`, `LastF`, `CloseF`; NOT proved here. -/

namespace KagomeFront

/-- the memory: the state as the law `Λ` sees it, the erased part of the arm, one point of every lost cell (in the lattice of steps) -/
structure Mem (c : Params) (K Kf : ℝ) (Λ : Law) where
  low : State c K Kf Λ
  past : Past
  lost : Set (ℤ × ℤ)

/-- **the law with the closing.**  `(p i).1`, `(p i).2`: the coordinates of the nodes; `-2 x - y` is `0` on the vertical line through `e_0` and positive on its left, below `e_0` -/
def lawK (c : Params) (K Kf : ℝ) (Λ : Law) (x : ℕ → ℤ) (W : ℤ) : Law where
  Mark := Mem c K Kf Λ
  legal ph clock start late turn V B tag mk :=
    (ph ≤ 6 → mk.low.ph = ph ∧ mk.low.clock = clock ∧ (mk.low.start ↔ start) ∧ mk.low.V = V ∧ mk.low.B = B ∧ mk.low.tag = tag ∧ (ph ≠ 5 → (mk.low.late ↔ late) ∧ (mk.low.turn ↔ turn))) ∧
    (start → ∃ a : ℕ, 1 ≤ a ∧ B.Γ.p B.a = kn x a) ∧
    (¬ start → ph ≤ 6 → mk.past.Fits x c.n B tag ∧ ∀ i, B.a ≤ i → i ≤ B.o → ∀ j, av j (B.Γ.p i) ≤ c.n) ∧
    (¬ start → ph ≤ 5 → c.n ≤ av B.g (B.Γ.p B.n)) ∧
    (¬ start → ph = 5 → (turn ↔ late) ∧ (late ↔ mk.low.late ∨ -2 * (B.Γ.p B.o).1 - (B.Γ.p B.o).2 ≤ W) ∧ (late → ((-2 * (B.Γ.p B.o).1 - (B.Γ.p B.o).2 : ℤ) : ℝ) ≤ c.K₂) ∧
      ∀ i, B.a ≤ i → i ≤ B.o → (B.Γ.p i).2 ≤ 0 → W - 6 < -2 * (B.Γ.p i).1 - (B.Γ.p i).2 ∧ (¬ late → W - 2 < -2 * (B.Γ.p i).1 - (B.Γ.p i).2)) ∧
    (¬ start → ph = 6 → (∀ i, B.a ≤ i → i ≤ B.o → LeftK x (B.Γ.p i) ∧ (tag i = 6 → (B.Γ.p i).2 ≤ -1)) ∧ 9 ≤ B.rr ∧ ∃ T : ℕ, 9 ≤ T ∧ (B.Γ.p B.n).2 = -(T : ℤ) ∧ x (T - 9) + 9 ≤ (B.Γ.p B.n).1) ∧
    (ph = 7 → ∃ (P : ℕ → ℤ × ℤ) (m M : ℕ) (q : ℕ → ℤ × ℤ), Surrounds (fineCut (cutBy x P m)) mk.lost (3 * c.n) M q)

variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {w W : ℤ}

/-- **What `ph = 7` means**: a closed circuit of cut steps (steps of `K'` below `e_0` and of the arm) surrounds `e_0`, and all lost cells are outside. -/
theorem lawK_closed (s : State c K Kf (lawK c K Kf Λ x W)) (h : s.ph = 7) : ∃ (P : ℕ → ℤ × ℤ) (m M : ℕ) (q : ℕ → ℤ × ℤ), Surrounds (fineCut (cutBy x P m)) s.mark.lost (3 * c.n) M q := s.legal.2.2.2.2.2.2 h

/-- in the phase `g = 5` the chain is on the left of `K'` and does not touch it -/
theorem lawK_left (k : KLine x w) (hW : w + 6 ≤ W) (s : State c K Kf (lawK c K Kf Λ x W)) (ns : ¬ s.start) (h : s.ph = 5) {i : ℕ} (h1 : s.B.a ≤ i) (h2 : i ≤ s.B.o) : LeftK x (s.B.Γ.p i) := by
  intro j hj
  have := (s.legal.2.2.2.2.1 ns h).2.2.2 i h1 h2 (by omega)
  exact k.left_of (by omega) j hj

/-- if the final direction is not raised here, it is not raised for `Λ` either: so the unit of `Λ` may be used -/
theorem lawK_turn (s : State c K Kf (lawK c K Kf Λ x W)) (ns : ¬ s.start) (h : s.ph ≤ 5) (nt : ¬ s.turn) : ¬ s.mark.low.turn := by
  rcases Nat.lt_or_ge s.ph 5 with p | p
  · exact fun a => nt (((s.legal.1 (by omega)).2.2.2.2.2.2 (by omega)).2.1 a)
  · have q := s.legal.2.2.2.2.1 ns (by omega)
    exact fun a => nt (q.1.2 (q.2.1.2 (Or.inl (s.mark.low.turn_late a))))

section

variable (c : Params) (K Kf : ℝ) (Λ : Law) (x : ℕ → ℤ) (W : ℤ) (ι : Type) [Fintype ι]

/-- step (f): the target line is put anew, nine steps below the chain and below the place where the plan crosses `K'`; from `Board.line_behind`, `Board.cut_sound` -/
def LastK : Prop := ∀ (C : Coins (State c K Kf (lawK c K Kf Λ x W)) ι) (s : State c K Kf (lawK c K Kf Λ x W)), s.ph = 5 → ¬ s.start → s.turn → (ruleOf C).safe c s → Round s → (ruleOf C).Sector c s → Due s →
  ∃ D : Coins (State c K Kf (lawK c K Kf Λ x W)) ι, ∀ i, LastMove s (D.next s i)

/-- steps (d), (e), (f).  `low`: the front is far below `e_0`; this premise is missing in `At.close` and has to be proved for typical paths (text: "the walk stays between 2^-17 n and n/2") -/
def CloseK : Prop := ∀ (C : Coins (State c K Kf (lawK c K Kf Λ x W)) ι) (s : State c K Kf (lawK c K Kf Λ x W)), s.ph = 6 → ¬ s.start → (ruleOf C).safe c s → Round s → c.n / 1048576 ≤ av 5 (s.B.Γ.p s.B.o) →
  ∃ D : Coins (State c K Kf (lawK c K Kf Λ x W)) ι, ((ruleOf D).Fall c s ∧ ∀ i, UnitMove s (D.next s i)) ∨
    ((∀ i, (D.next s i).V - s.V ≤ c.J ∧ ((D.next s i).ph = 7 ∨ UnitMove s (D.next s i))) ∧ c.pc ≤ (ruleOf D).chance (fun t => t.ph = 7) s)

end

end KagomeFront
