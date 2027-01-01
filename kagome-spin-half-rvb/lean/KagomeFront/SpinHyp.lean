/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Ears

/-! # The hypotheses about the spin model that come from programs or paper, with their names

`SpinHyp`: four named hypotheses; `SpinHyp.model`: they give the `Model` with the coins of the table (`seven`, line A) and ONE coin `f₁ < 1` for the windows outside the seven.  Nothing else about numbers of the model is assumed in the Lean text. -/

namespace KagomeFront

open Win

/-- **What Lean takes over**, for a place `e₀` and the ratios `R` of the states -/
structure SpinHyp (e₀ : Win.Step) (R : Cell → Set ℝ) : Prop where
  /-- **The seven numbers** (Table 1).  Proved by: the two chains of programs of Section 10 of the text; complete for `W_0, W_1, W_2, T_0, T_1, T_2`; for `S` only the second program is complete.
  Not checked by Lean: any of the matrix inequalities, the rounding bounds of the programs, and that the matrices of the programs are the `form` of Certificate.lean. -/
  certificate : Certificate
  /-- **`f < 1` for the windows outside the seven** (Lemma 9.2).  Proved by: Not checked by Lean: the ranks, and the step from "full rank of the ears" to "positive form". -/
  ears : Ears
  /-- **Lemma 3.1 with the symmetries of the lattice**, for the seven windows.  Paper only; no program and no number. -/
  locality : LocalModel e₀ R
  /-- **Lemma 3.1 for the windows of Lemma 9.2.**  Paper only; no program and no number. -/
  locality_wide : LocalWide e₀ R

/-- **Lemma 5.1 for all windows of the walk**, from the four hypotheses -/
theorem SpinHyp.model {e₀ : Win.Step} {R : Cell → Set ℝ} (h : SpinHyp e₀ R) : ∃ f₁ : ℝ, 0 < f₁ ∧ f₁ < 1 ∧ (∀ k, seven k ≤ f₁) ∧ ∃ m : Model, m.e₀ = e₀ ∧ m.R = R ∧
    (∀ k z w, Looks k z w → m.Num z w (seven k)) ∧ ∀ A B j z w, LooksWide A B j z w → m.Num z w f₁ := by
  obtain ⟨f₁, p, b, c, E, -⟩ := start_close h.ears
  exact ⟨f₁, p, b, c, model_two h.locality h.certificate h.locality_wide p b E, rfl, rfl, fun k z w l => Or.inl ⟨k, l, rfl⟩, fun A B j z w l => Or.inr ⟨⟨A, B, j, l⟩, rfl⟩⟩

end KagomeFront

#print axioms KagomeFront.SpinHyp.model
