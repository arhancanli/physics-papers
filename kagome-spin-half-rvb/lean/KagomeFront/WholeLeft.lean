/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WholeCost
import KagomeFront.Reduce

/-! # From a beginning to the whole plan: what is left

`WholeT` is `Whole` with `TipsFree`.  `whole_of`: it follows from (8.1) for beginnings with an allowance `e` (`BeginningsE e`: finite trees, line A) and from the geometric statement `Push e`.
Nothing here is assumed anywhere: `BeginningsE e` and `Push e` are hypotheses of `whole_of`. -/

namespace KagomeFront

open Pic

/-- what is known of a board, its plan `l`, the class `(T, N)` of the present ray and the cost of the plan -/
structure Board.Good (B : Board) (l : List ℕ) (r T N J₀ : ℕ) : Prop where
  rays : B.Rays l
  tips : B.TipsFree
  lengths : Lengths l
  far : B.a + 34 ≤ B.o
  legal : ∀ j, j < 34 → Legal ⟨true, l, 0⟩ B.back j
  chain : ∀ j, j < B.o - B.a → Far ⟨true, l, 0⟩ B.back j
  cls : B.Cls r T N
  cheap : ((oldCost ⟨true, l, 0⟩ T N + J₀ : ℕ) : ℤ) ≤ 616177 * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a))

/-- (8.1) for whole plans -/
def WholeT : Prop := ∃ J₀ : ℕ, ∀ (B : Board) (l : List ℕ) (r T N : ℕ), B.Good l r T N J₀ → ∃ m, m ≤ B.o - B.a ∧ Solved ⟨true, l, 0⟩ B.back m T N

/-- (8.1) for a beginning of the plan, with the allowance `e l N i` for the plan after the loss of step `i`; no allowance if the beginning is the whole plan -/
def BeginningsE (e : List ℕ → ℕ → ℕ → ℕ) : Prop := ∃ J₀ : ℕ, ∀ (B : Board) (l : List ℕ) (r T N : ℕ), B.Good l r T N J₀ →
  (∃ m, m ≤ B.o - B.a ∧ Solved ⟨true, l, 0⟩ B.back m T N) ∨
    ∃ k, 1 ≤ k ∧ k < l.length ∧ ∃ m, m ≤ B.o - B.a ∧ SolvedE ⟨false, l.take k, 0⟩ B.back m T N (e l N)

/-- **the rest of the plan, moved out of the dead nodes**: every new plan of a beginning can be continued to a virtual plan for the whole of the old plan; this costs at most `e l N i` more than the old rest.
If no later ray of the old plan comes near the lost edge, the new plan is followed by the old rest (`joining_plan`) and nothing has to be paid. -/
def Push (e : List ℕ → ℕ → ℕ → ℕ) : Prop := ∃ J₀ : ℕ, ∀ (B : Board) (l : List ℕ) (r T N : ℕ), B.Good l r T N J₀ → ∀ k m, 1 ≤ k → k < l.length → m ≤ B.o - B.a →
  ∀ i x kd P d R, i < 6 → Plan ⟨false, l.take k, 0⟩ B.back m T N i x kd P d R →
    ∃ x' kd' P' d' R', x' ≤ x + e l N i + restCost true 0 (l.drop k) ∧ Plan ⟨true, l, 0⟩ B.back (B.o - B.a) T N i x' kd' P' d' R'

theorem Board.Good.mono {B : Board} {l : List ℕ} {r T N J J' : ℕ} (h : B.Good l r T N J') (hJ : J ≤ J') : B.Good l r T N J :=
  { h with cheap := le_trans (by exact_mod_cast Nat.add_le_add_left hJ _) h.cheap }

/-- **(8.1) for whole plans from the two statements that are left** -/
theorem whole_of {e : List ℕ → ℕ → ℕ → ℕ} (hb : BeginningsE e) (hp : Push e) : WholeT := by
  obtain ⟨J₁, h1⟩ := hb
  obtain ⟨J₂, h2⟩ := hp
  refine ⟨max J₁ J₂, fun B l r T N h => ?_⟩
  rcases h1 B l r T N (h.mono (le_max_left _ _)) with h' | ⟨k, k1, k2, m, hm, s⟩
  · exact h'
  · refine ⟨B.o - B.a, le_rfl, ?_⟩
    have ht : l.take k ≠ [] := by
      rw [← List.length_pos_iff, List.length_take]; omega
    have hd : l.drop k ≠ [] := by
      rw [← List.length_pos_iff, List.length_drop]; omega
    have key := solved_app (m' := B.o - B.a) ht hd s (fun i x kd P d R hi p => by
      obtain ⟨x', kd', P', d', R', a1, a2⟩ := h2 B l r T N (h.mono (le_max_right _ _)) k m k1 k2 hm i x kd P d R hi p
      exact ⟨x', kd', P', d', R', a1, by rw [List.take_append_drop]; exact a2⟩)
    rwa [List.take_append_drop] at key

/-- `BeginningsT` (Lemmas 8.3 and 8.4 as they are proved now) is `BeginningsE` without any allowance; by `rest_dead` this is not enough for `Push` -/
theorem beginningsE_zero (h : BeginningsT) : BeginningsE (fun _ _ _ => 0) := by
  obtain ⟨J₀, h⟩ := h
  refine ⟨J₀, fun B l r T N g => ?_⟩
  obtain ⟨k, k1, k2, m, hm, s⟩ := h B l g.rays g.tips g.lengths g.far g.legal g.chain r T N g.cls g.cheap
  by_cases hk : k = l.length
  · subst hk
    left; refine ⟨m, hm, ?_⟩
    simpa using s
  · right; refine ⟨k, k1, by omega, m, hm, ?_⟩
    rw [decide_eq_false hk] at s
    exact solvedE_zero s

end KagomeFront
