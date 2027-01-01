/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Success
import KagomeFront.BaseLaw

/-! # The law of the walk for line A

`lawS n`: what the rule keeps true between two units.  `Board.Base` (BaseLaw): the base path of the phase.  `Board.Small`: the nodes of the chain are within `n/2 + 2` of `e_0`, the front within `n/2 + 3`,
in every advance; this follows from `Rule.safe` alone and gives `Under.small`.  A unit keeps both: `Base.unit`, `Small.unit`. -/

namespace KagomeFront

open Pic

namespace Board

/-- the chain lies in the region of the walk -/
structure Small (B : Board) (n : ℝ) : Prop where
  chain : ∀ i, B.a ≤ i → i < B.o → ∀ j, |av j (B.Γ.p i)| ≤ n / 2 + 2
  front : ∀ j, |av j (B.Γ.p B.o)| ≤ n / 2 + 3

variable {s t : Board}

/-- a unit does not touch the base path -/
theorem same_base (way : Ahead s t ∨ Renew s t) : t.a = s.a ∧ (∀ i, i < s.a → t.Γ.D i = s.Γ.D i) ∧ t.Γ.p 0 = s.Γ.p 0 := by
  have a1 := s.a_le
  have a2 := s.o_lt
  rcases way with A | ⟨y, A⟩
  · exact ⟨A.a, fun i hi => A.D i (by omega), A.p 0 (Nat.zero_le _)⟩
  · have := A.a_le
    exact ⟨A.a, fun i hi => A.D i (by omega), A.p 0 (Nat.zero_le _)⟩

theorem Base.unit {ph : ℕ} (H : s.Base ph) (way : Ahead s t ∨ Renew s t) : t.Base ph := H.same (same_base way).1 (same_base way).2.1

/-- **`small_unit`**: if the front was within `n/2` of `e_0` (`Rule.safe`), a unit keeps `Small` -/
theorem Small.unit {n : ℝ} (H : s.Small n) (way : Ahead s t ∨ Renew s t) (front : ∀ j, |av j (s.Γ.p s.o)| ≤ n / 2) : t.Small n := by
  have on := s.o_lt
  have tn := t.o_lt
  have old : ∀ i, s.a ≤ i → i ≤ s.o + 1 → ∀ j, |av j (s.Γ.p i)| ≤ n / 2 + 2 := fun i h1 h2 j => by
    rcases Nat.lt_or_ge i s.o with c | c
    · exact H.chain i h1 c j
    · have a := abs_le.1 (s.Γ.near j (m := 1) c h2 (by omega))
      have b := abs_le.1 (front j)
      push_cast at a
      rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  rcases way with A | ⟨y, A⟩
  · have e1 := A.n; have e2 := A.a; have e3 := A.le; have e4 := A.lt
    refine ⟨fun i h1 h2 j => ?_, fun j => ?_⟩
    · rw [A.p i (by omega)]; exact old i (by omega) (by omega) j
    · rw [A.p t.o (by omega)]
      have a := abs_le.1 (s.Γ.near j (m := 2) e4.le e3 (by omega))
      have b := abs_le.1 (front j)
      push_cast at a
      rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  · have e1 := A.y_le; have e2 := A.a; have e3 := A.o_ge; have e4 := A.o_le; have e5 := A.a_le
    refine ⟨fun i h1 h2 j => ?_, fun j => ?_⟩
    · rw [A.p i (by omega)]; exact old i (by omega) (by omega) j
    · have a := abs_le.1 (t.Γ.near j (m := 1) e3 e4 tn.le)
      have b := abs_le.1 (old y e5 e1 j)
      rw [A.p y le_rfl] at a
      push_cast at a
      rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- the field `small` of `Under` -/
theorem Small.ge {n : ℝ} (H : s.Small n) (hn : 6 ≤ n) {i : ℕ} (h1 : s.a ≤ i) (h2 : i ≤ s.o) (j : ℤ) : -n ≤ av j (s.Γ.p i) := by
  rcases Nat.lt_or_ge i s.o with c | c
  · have := (abs_le.1 (H.chain i h1 c j)).1; linarith
  · obtain rfl : i = s.o := by omega
    have := (abs_le.1 (H.front j)).1; linarith

end Board

/-- **The law for line A.**  A start, and the first node of the chain in phase 0, lie within `n/4` of `e_0`.  Between two units the board is `Tagged` and `Sound` (invariant, plan, class, parity), the base path is that of the phase, the chain is `Small`, the final direction is
raised exactly if it is due and the board is `Ready`, and `V` is the cost of the plan by the weights (thousandths). -/
def lawS (n : ℝ) : Law where
  Mark := Unit
  legal ph _ start late turn V B tag _ := (start ∨ ph = 0 → ∀ j, |av j (B.Γ.p B.a)| ≤ n / 4) ∧ (¬ start → ph ≤ 6 → B.Tagged tag ∧ B.Base ph ∧ B.Small n ∧ (turn ↔ late ∧ ph ≤ 5 ∧ B.Ready) ∧
    ∃ (l : List ℕ) (T N : ℕ), B.Sound l T N ∧ V = (oldCost ⟨true, l, 0⟩ T N : ℕ))

end KagomeFront
