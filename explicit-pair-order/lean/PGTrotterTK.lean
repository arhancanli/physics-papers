import PGTrotterSys
import PGTorus

/-! # Continuous time, part 8: the quadratic form in `h` -/

open GD Filter Topology MeasureTheory Finset

noncomputable section

namespace PG

variable {d : ℕ} {n : Fin d → ℕ} [hn : ∀ μ, NeZero (n μ)]

/-- `𝒯[K_h²]` in continuous time, `K_h = ∑_b h_b (X_B - X_{B'})`, for bonds `b = (B, μ)`, `B' = B + e_μ`. -/
def TKc {A I : Type} [Fintype A] [LinearOrder A] [Fintype I] [LinearOrder I] (S : Sys (Blk n) (Bnd n) A I) (κ : Bil A)
    (β : ℝ) (w : I → I → ℝ → ℝ → ℝ) (h : Bnd n → ℝ) : ℝ :=
  ∑ b : Bnd n, ∑ b' : Bnd n, h b * h b' * (S.XXc κ β w b.1 b'.1 - S.XXc κ β w b.1 (shift b'.1 b'.2)
    - S.XXc κ β w (shift b.1 b.2) b'.1 + S.XXc κ β w (shift b.1 b.2) (shift b'.1 b'.2))

/-- `𝒯[K_h²]` of the slicing converges. -/
theorem TK_limit {A I : Type} [Fintype A] [LinearOrder A] [Fintype I] [LinearOrder I] (S : Sys (Blk n) (Bnd n) A I)
    (κ : Bil A) (k : I → Bil A) {β : ℝ} (hβ : 0 < β) (w : I → I → ℝ → ℝ → ℝ) (h : Bnd n → ℝ)
    (X : ∀ B B', Tendsto (fun N => (S.sliced k hβ N).XX (Sys.wN β w N) B B') atTop (𝓝 (S.XXc κ β w B B'))) :
    Tendsto (fun N => TKh (S.sliced k hβ N) (Sys.wN β w N) h) atTop (𝓝 (TKc S κ β w h)) := by
  unfold TKh TKc
  exact tendsto_finset_sum _ fun b _ => tendsto_finset_sum _ fun b' _ =>
    ((((X b.1 b'.1).sub (X b.1 (shift b'.1 b'.2))).sub (X (shift b.1 b.2) b'.1)).add
      (X (shift b.1 b.2) (shift b'.1 b'.2))).const_mul _

end PG
