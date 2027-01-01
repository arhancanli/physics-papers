/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Cells

/-! # The two values of the oscillation that the walk needs: `h₁` always, `0` when the circuit is closed

`Model.Bounded`: Lemma 3.3 (iii).  `Model.Local`: Section 5.2 ("the ratio depends on the inside only"), said without a circuit: no lost triangle can be reached from `e_0` across steps that are not cut.  Both are statements
about the MODEL and are proved on paper only.  `Model.Bounded.osc`, `Model.Local.osc`: what follows for states; `StepsFit.of`: `StepsFit` from them and the coins. -/

namespace KagomeFront

open Win

/-- the two end points of a step -/
def stepEnds (s : Win.Step) : List (ℤ × ℤ) := [s.1, go s.1 s.2 1]

/-- the premise of Lemma 3.3 (iii): a cut step ends at an end of `e_0`, and the triangles at both are not lost -/
def Cell.Held (e₀ : Win.Step) (z : Cell) : Prop := ∃ s ∈ z.M, s ≠ e₀ ∧ (∃ v ∈ stepEnds s, v ∈ stepEnds e₀) ∧ (∃ T, s ∈ sides T) ∧ ∀ T, s ∈ sides T ∨ e₀ ∈ sides T → T ∉ z.U

/-- the triangles that can be reached from `e_0` across steps that are not cut -/
inductive Cell.Inside (e₀ : Win.Step) (z : Cell) : Tri → Prop
  | seed (T : Tri) : e₀ ∈ sides T → Cell.Inside e₀ z T
  | pass (T T' : Tri) (s : Win.Step) : Cell.Inside e₀ z T → s ∈ sides T → s ∉ z.M → s ∈ sides T' → Cell.Inside e₀ z T'

/-- **closed**: nothing lost can be reached from `e_0` (the outside of the region counts as lost, so the inside lies in the region) -/
def Cell.Closed (e₀ : Win.Step) (z : Cell) : Prop := ∀ T, Cell.Inside e₀ z T → T ∉ z.U

/-- **Lemma 3.3 (iii)** with Lemma 3.3 (ii) (the ratios are positive) -/
def Model.Bounded (m : Model) (h₁ : ℝ) : Prop := ∀ z, Cell.Held m.e₀ z → ∀ x ∈ m.R z, 0 ≤ x ∧ x ≤ h₁
/-- **Section 5.2**: in a closed state all functionals give the same ratio -/
def Model.Local (m : Model) : Prop := ∀ z, Cell.Closed m.e₀ z → ∀ x ∈ m.R z, ∀ y ∈ m.R z, x = y

theorem Model.Bounded.osc {m : Model} {h₁ : ℝ} (b : m.Bounded h₁) {z : Cell} (h : Cell.Held m.e₀ z) : m.ens.Osc z h₁ := fun x hx y hy => by
  obtain ⟨a1, a2⟩ := b z h x hx; obtain ⟨b1, b2⟩ := b z h y hy
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem Model.Local.osc {m : Model} (l : m.Local) {z : Cell} (h : Cell.Closed m.e₀ z) : m.ens.Osc z 0 := fun x hx y hy => by rw [l z h x hx y hy]; simp

/-- the triangles `X` do not touch the ends of `e_0` -/
def FarFrom (e₀ : Win.Step) (X : Set Tri) : Prop := ∀ s, (∃ v ∈ stepEnds s, v ∈ stepEnds e₀) → ∀ T, s ∈ sides T → T ∉ X

theorem ends_self (e₀ : Win.Step) : ∃ v ∈ stepEnds e₀, v ∈ stepEnds e₀ := ⟨e₀.1, by simp [stepEnds], by simp [stepEnds]⟩

theorem Cell.Held.mono {e₀ : Win.Step} {z z' : Cell} (h : Cell.Held e₀ z) (hU : z'.U = z.U) (hM : ∀ s ∈ z.M, s ∈ z'.M) : Cell.Held e₀ z' := by
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := h
  exact ⟨s, hM s h1, h2, h3, h4, fun T hT => by rw [hU]; exact h5 T hT⟩

/-- a loss away from `e_0` changes nothing there -/
theorem Cell.Held.lose {e₀ : Win.Step} {z : Cell} {w : Try} (h : Cell.Held e₀ z) (a : FarFrom e₀ (z.win w)) : Cell.Held e₀ (z.lose w) := by
  obtain ⟨s, h1, h2, h3, ⟨T, hT⟩, h5⟩ := h
  refine ⟨s, ⟨h1, T, hT, a s h3 T hT⟩, h2, h3, ⟨T, hT⟩, fun T' h' hU => ?_⟩
  rcases hU with hU | hU
  · exact h5 T' h' hU
  · rcases h' with h' | h'
    · exact a s h3 T' h' hU
    · exact a e₀ (ends_self e₀) T' h' hU

/-- cutting more steps keeps a state closed -/
theorem Cell.Closed.mono {e₀ : Win.Step} {z z' : Cell} (h : Cell.Closed e₀ z) (hU : z'.U = z.U) (hM : ∀ s ∈ z.M, s ∈ z'.M) : Cell.Closed e₀ z' := fun T i => by
  rw [hU]
  refine h T ?_
  induction i with
  | seed T a => exact .seed T a
  | pass T T' s _ a b c ih => exact .pass T T' s ih a (fun k => b (hM s k)) c

/-- **Lemma 3.3 (ii)**: `a₀ = r / 2` -/
def Model.Lower (m : Model) (a₀ : ℝ) : Prop := ∀ z, ∀ x ∈ m.R z, a₀ ≤ x

/-- `StepsFit` from the two statements about the model, two about the states, and the coins -/
theorem StepsFit.of {c : Params} {K Kf : ℝ} {Λ : Law} {ι : Type*} [Fintype ι] {m : Model} {h₁ : ℝ} (b : m.Bounded h₁) (l : m.Local) {z : State c K Kf Λ → Set Cell}
    (held : ∀ s : State c K Kf Λ, ∀ u ∈ z s, Cell.Held m.e₀ u) (closed : ∀ s : State c K Kf Λ, s.ph = 7 → ∀ u ∈ z s, Cell.Closed m.e₀ u)
    (coins : ∀ s : State c K Kf Λ, (s.start → s.ph = 0) → ∃ D : Coins (State c K Kf Λ) ι, At D s ∧ (∀ i, (D.next s i).start → (D.next s i).ph = 0) ∧ (s.ph ≠ 7 → ¬ s.Low → m.ens.RealAt D z s)) :
    StepsFit c K Kf Λ ι m.ens z h₁ := fun s hs => ⟨fun u hu => b.osc (held s u hu), fun p u hu => l.osc (closed s p u hu), coins s hs⟩

end KagomeFront

#print axioms KagomeFront.Model.Bounded.osc
#print axioms KagomeFront.Cell.Held.lose
#print axioms KagomeFront.StepsFit.of
