import PGNumber
import PGPos

/-! # Sanity: without constraint and without projection the statement is the known one, and `Z_* > 0` there -/

open GD Matrix Finset

noncomputable section

namespace PG

variable {d : ℕ} {n : Fin d → ℕ} [hn : ∀ μ, NeZero (n μ)] {A σ : Type} [Fintype A] [LinearOrder A] [Fintype σ] [LinearOrder σ]

theorem constraint_one (e : A → ℝ) : constraint n e (1 : Bil A) = 1 := by
  unfold constraint
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨B, _, rfl⟩ := List.mem_map.1 hx
  exact map_one _

theorem PStar_one (e : A → ℝ) : PStar n e (1 : Bil A) false = 1 := constraint_one e

/-- `Z_* > 0` whenever `P_*` is a symmetric projection, not zero, and `H` is symmetric. -/
theorem Zc_pos (S : Sys (Blk n) (Bnd n) A (σ ×ₗ Bool)) (κ : Bil A) (β : ℝ) (hP : (Sys.op S.top).IsSymm)
    (hP2 : Sys.op S.top * Sys.op S.top = Sys.op S.top) (h0 : Sys.op S.top ≠ 0) (hH : (Sys.op (S.Ham κ)).IsSymm) :
    0 < S.Zc κ β := trace_proj_exp_pos hP hP2 h0 (hH.smul (-β))

/-- For `P_* = 1` the partition function is positive: the inequality is not the trivial statement `0 ≤ 0`. -/
theorem Zc_pos_full (e : A → ℝ) (e_sq : ∀ a, e a * e a = 1) (κ : Bil A) (ω : σ → A → ℝ) (J : σ → ℝ) (hJ : ∀ s, 0 ≤ J s) (β : ℝ)
    (hH : (Sys.op ((model n e e_sq ω J hJ (PStar n e 1 false)).Ham κ)).IsSymm) :
    0 < (model n e e_sq ω J hJ (PStar n e 1 false)).Zc κ β := by
  have h1 : Sys.op (model n e e_sq ω J hJ (PStar n e 1 false)).top = 1 := by
    show Sys.op (PStar n e 1 false) = 1
    rw [PStar_one, map_one]
  exact Zc_pos _ κ β (by rw [h1]; exact Matrix.isSymm_one) (by rw [h1, mul_one]) (by rw [h1]; exact one_ne_zero) hH

end PG
