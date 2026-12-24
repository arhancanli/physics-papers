import GDTrotterSys
import GDTorus

/-! # Continuous time, part 7: the model on the torus, and Theorem 4.1 for its slicing -/

open Filter Topology MeasureTheory Finset

noncomputable section

namespace GD

variable {d : ℕ} {n : Fin d → ℕ} [hn : ∀ μ, NeZero (n μ)]

/-- The model (5.1) on the torus: letter types `i = (a, type)`, hopping weights `J i = λ τ_a`. -/
def model (n : Fin d → ℕ) [∀ μ, NeZero (n μ)] {A : Type} (e : A → ℝ) (e_sq : ∀ a, e a * e a = 1) (J : A ×ₗ Bool → ℝ)
    (hJ : ∀ i, 0 ≤ J i) : Sys (Blk n) (Bnd n) A (A ×ₗ Bool) :=
  torus n e e_sq (fun i => (ofLex i).1) (fun i => (ofLex i).2) J hJ fun _ => 1

/-- The slicing of the model is a system of Theorem 4.1. -/
theorem sliced_model {A : Type} [Fintype A] [LinearOrder A] (e : A → ℝ) (e_sq : ∀ a, e a * e a = 1) (J : A ×ₗ Bool → ℝ) (hJ : ∀ i, 0 ≤ J i)
    (k : A ×ₗ Bool → Bil A) {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    torus n e e_sq ((model n e e_sq J hJ).sliced k hβ N).a ((model n e e_sq J hJ).sliced k hβ N).ty
      ((model n e e_sq J hJ).sliced k hβ N).g ((model n e e_sq J hJ).sliced k hβ N).g_nonneg
      ((model n e e_sq J hJ).sliced k hβ N).G = (model n e e_sq J hJ).sliced k hβ N := rfl

/-- Theorem 4.1 for the slicing. -/
theorem sliced_F [NeZero d] {A : Type} [Fintype A] [LinearOrder A] (e : A → ℝ) (e_sq : ∀ a, e a * e a = 1)
    (J : A ×ₗ Bool → ℝ) (hJ : ∀ i, 0 ≤ J i) (k : A ×ₗ Bool → Bil A) {β : ℝ} (hβ : 0 < β)
    (w : A ×ₗ Bool → A ×ₗ Bool → ℝ → ℝ → ℝ) (hw : ∀ i j t t', w i j t t' = - w j i t' t) (h : Bnd n → ℝ) (N : ℕ) :
    0 ≤ ((model n e e_sq J hJ).sliced k hβ N).Z ∧ TKh ((model n e e_sq J hJ).sliced k hβ N) (Sys.wN β w N) h
      ≤ (1 / 2 : ℝ) * ((model n e e_sq J hJ).sliced k hβ N).wn (Sys.wN β w N) * (∑ b, h b ^ 2)
        * ((model n e e_sq J hJ).sliced k hβ N).Z := by
  have h0 := theorem_F (n := n) e e_sq ((model n e e_sq J hJ).sliced k hβ N).a ((model n e e_sq J hJ).sliced k hβ N).ty
    ((model n e e_sq J hJ).sliced k hβ N).g ((model n e e_sq J hJ).sliced k hβ N).g_nonneg
    ((model n e e_sq J hJ).sliced k hβ N).G (Sys.wN β w N) (fun x y => hw _ _ _ _) h
  rw [sliced_model] at h0
  exact h0

end GD
