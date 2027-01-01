/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WallLeft
import KagomeFront.LineB.Nine

/-! # The front is well ahead of the base path

**`Board.away`**: from `GoodL.cheap` and the lower bound of the cost (`Fare.ge`): a plan is shorter than the way from `p a` to the target line, by as much as one likes.  This is what excludes a front beside `p a` (`m = a`); `Board.Low` does not.
`Board.base_apart`: so no edge near the base path is touched. -/

namespace KagomeFront

open Win Finset

section
open Pic

theorem Board.away {ℓ : Gen.Line} (P : Fare (costG ℓ) ℓ.eta) {B : Board} {l : List ℕ} {r T N J : ℕ} (h : B.GoodL ℓ l r T N J) (hJ : 22 * ℓ.eta ≤ J) : advance B.g (B.Γ.p B.a) + 8 ≤ advance B.g (B.Γ.p B.o) := by
  have on := B.o_lt
  have c := h.cheap
  have g := P.ge l T N h.cls.type (Board.lengths_two h.lengths)
  have s : l.sum = B.n - B.o := by rw [← h.rays.1]; first | exact (dirs_length l 0).symm | exact (dirs_sum l 0).symm
  have q := B.plan_num.1
  have e0 : (0 : ℤ) < ℓ.eta := by exact_mod_cast P.pos
  rw [s] at g
  have g' : (ℓ.eta : ℤ) * ((B.n : ℤ) - B.o) ≤ (costG ℓ l T N : ℕ) + 14 * ℓ.eta := by
    have : ((ℓ.eta * (B.n - B.o) : ℕ) : ℤ) ≤ ((costG ℓ l T N + 14 * ℓ.eta : ℕ) : ℤ) := by exact_mod_cast g
    push_cast [Nat.cast_sub on.le] at this
    exact this
  have c' : ((costG ℓ l T N : ℕ) : ℤ) + J ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) := by
    have : ((costG ℓ l T N + J : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) := c
    push_cast at this
    exact this
  have j' : (22 : ℤ) * ℓ.eta ≤ J := by exact_mod_cast hJ
  have k : (ℓ.eta : ℤ) * ((B.n : ℤ) - B.o + 8) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) := by nlinarith
  have := le_of_mul_le_mul_left k e0
  omega

end

theorem Board.base_apart {B : Board} {i : ℕ} (aw : advance B.g (B.Γ.p B.a) + 8 ≤ advance B.g (B.Γ.p B.o)) {X : ℤ × ℤ} {d : ℕ} (d6 : d < 6) (h1 : advance B.g X ≤ advance B.g (B.Γ.p B.a) + 2) (h2 : advance B.g (X + U d) ≤ advance B.g (B.Γ.p B.a) + 2)
    {j : ℕ} (j3 : j < 3) : (B.bare i).Apart (B.stepAt i) (own X d j) (Win.org X d j, d) := by
  have far : ∀ T, InWin ((B.bare i).M ∪ own X d j) (Win.org X d j) d T → ∀ v ∈ corners (co T), advance B.g v ≤ advance B.g (B.Γ.p B.a) + 3 := fun T h v hv => by
    rcases (inWin_near h).cover d6 j3 with c | c
    · have := corner_adv B.g hv (at_co c); omega
    · have := corner_adv B.g hv (at_co c); omega
  have ex : ∀ A : Tri, ∃ v, v ∈ corners A := fun A => by
    obtain ⟨⟨a, b⟩, t⟩ := A
    cases t
    · exact ⟨(a, b), mem_dn.2 (.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨(a, b), mem_up.2 (.inl ⟨rfl, rfl⟩)⟩
  have no : ∀ T, InWin ((B.bare i).M ∪ own X d j) (Win.org X d j) d T → ∀ T' ∈ (B.bare i).win (B.stepAt i), ∀ v, v ∈ corners (co T) → v ∈ corners (co T') → False := fun T h T' h' v q1 q2 => by
    have := far T h v q1
    have := (Board.front_near B.g h' q2).1
    omega
  refine ⟨fun T hT hW => ?_, fun T hT T' hT' s s1 s2 => ?_⟩
  · obtain ⟨v, hv⟩ := ex (co T)
    exact no T hT T hW v hv hv
  · exfalso
    rcases co_pass s1 s2 with q | ⟨X', d', d3, fs, a1, a2⟩
    · obtain ⟨v, hv⟩ := ex (co T)
      exact no T hT T' hT' v hv (q ▸ hv)
    · exact no T hT T' hT' X' (side_ends d3 a1).1 (side_ends d3 a2).1

end KagomeFront
#print axioms KagomeFront.Board.away
#print axioms KagomeFront.Board.base_apart
