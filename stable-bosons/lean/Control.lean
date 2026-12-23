import BoseConvex.Heat

/-! Red control: a check that accepts everything shows nothing. Statements are repeated word for word and must be accepted (`accepted_...`), and with one
sign or one number changed and must be refused (`refused_...`). `build.sh` looks for exactly this. -/

open BoseHubbard

namespace accepted_convex
theorem t {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (t : V → V → ℝ) (μ U : V → ℝ) (hs : ∀ x y, t x y = t y x) (h0 : ∀ x y, 0 ≤ t x y)
    (hU : ∀ x, 0 ≤ U x) (N : ℕ) (hN : 1 ≤ N) : 2 * energy t μ U N ≤ energy t μ U (N + 1) + energy t μ U (N - 1) :=
  energy_convex t μ U hs h0 hU N hN
end accepted_convex

namespace refused_attraction
theorem t {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (t : V → V → ℝ) (μ U : V → ℝ) (hs : ∀ x y, t x y = t y x) (h0 : ∀ x y, 0 ≤ t x y)
    (hU : ∀ x, U x ≤ 0) (N : ℕ) (hN : 1 ≤ N) : 2 * energy t μ U N ≤ energy t μ U (N + 1) + energy t μ U (N - 1) :=
  energy_convex t μ U hs h0 hU N hN
end refused_attraction

namespace accepted_time
theorem t {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (t : V → V → ℝ) (μ U : V → ℝ) (h0 : ∀ x y, 0 ≤ t x y) (hU : ∀ x, 0 ≤ U x) (N : ℕ)
    (hN : 1 ≤ N) (b : ℝ) (hb : 0 ≤ b) : ((N : ℝ) + 1) * (heat t μ U (N - 1) b * heat t μ U (N + 1) b) ≤ N * heat t μ U N b ^ 2 :=
  finite_time t μ U h0 hU N hN b hb
end accepted_time

namespace refused_constant
theorem t {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (t : V → V → ℝ) (μ U : V → ℝ) (h0 : ∀ x y, 0 ≤ t x y) (hU : ∀ x, 0 ≤ U x) (N : ℕ)
    (hN : 1 ≤ N) (b : ℝ) (hb : 0 ≤ b) : ((N : ℝ) + 2) * (heat t μ U (N - 1) b * heat t μ U (N + 1) b) ≤ N * heat t μ U N b ^ 2 :=
  finite_time t μ U h0 hU N hN b hb
end refused_constant

