import GDTorus

/-!
# Passage to a limit with convergence as a hypothesis

`theorem_F` for every time slicing passes to any limit.  To obtain the bound for `e^{-β H}` one has to show that the three
quantities converge for the slicing `g = δ λ τ_i`, `G = e^{-δ k}` (Lie-Trotter and Riemann sums); this is a hypothesis here.
-/

open Finset Filter Topology

namespace GD
variable {d : ℕ} {n : Fin d → ℕ} [hn : ∀ μ, NeZero (n μ)]

/-- **Theorem 4.1 in the limit of infinitely many time steps.** -/
theorem theorem_F_limit [NeZero d] {A : Type} [Fintype A] [LinearOrder A] (e : A → ℝ) (e_sq : ∀ a, e a * e a = 1)
    (K : ℕ → Type) [∀ N, Fintype (K N)] [∀ N, LinearOrder (K N)] (a : ∀ N, K N → A) (ty : ∀ N, K N → Bool)
    (g : ∀ N, K N → ℝ) (g_nonneg : ∀ N k, 0 ≤ g N k) (G : ∀ N, K N → Bil A) (w : ∀ N, K N → K N → ℝ)
    (hw : ∀ N k l, w N k l = - w N l k) (h : Bnd n → ℝ) {Z T W : ℝ}
    (hZ : Tendsto (fun N => (torus n e e_sq (a N) (ty N) (g N) (g_nonneg N) (G N)).Z) atTop (𝓝 Z))
    (hT : Tendsto (fun N => TKh (torus n e e_sq (a N) (ty N) (g N) (g_nonneg N) (G N)) (w N) h) atTop (𝓝 T))
    (hW : Tendsto (fun N => (torus n e e_sq (a N) (ty N) (g N) (g_nonneg N) (G N)).wn (w N)) atTop (𝓝 W)) :
    0 ≤ Z ∧ T ≤ (1 / 2 : ℝ) * W * (∑ b, h b ^ 2) * Z := by
  have key := fun N => theorem_F (n := n) e e_sq (a N) (ty N) (g N) (g_nonneg N) (G N) (w N) (hw N) h
  exact ⟨ge_of_tendsto' hZ fun N => (key N).1,
    le_of_tendsto_of_tendsto' hT (((hW.const_mul _).mul_const _).mul hZ) fun N => (key N).2⟩

end GD
