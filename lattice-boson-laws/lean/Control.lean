import Occupation.Levels

/-! Red control: a check that accepts everything shows nothing. Statements are repeated word for word and must be accepted (`accepted_...`), and with one
sign or one number changed and must be refused (`refused_...`). `build.sh` looks for exactly this. -/

open Occupation
open BoseHubbard (Conf energy)

namespace accepted_density
theorem t {V : Type*} [Fintype V] [DecidableEq V] (t : V → V → ℝ) (v U : V → ℝ) (h : Hyp t U) (N : ℕ) (E : ℝ) (ψ : Wave V) (hψ : IsGround t v U N E ψ)
    (x y : V) (hxy : x ≠ y) : |rho2 N ψ x y - rho N ψ x * rho N ψ y| ≤ (gma N ψ x y).re ^ 2 :=
  (density t v U h N E ψ hψ x y hxy).2.2
end accepted_density

namespace refused_cube
theorem t {V : Type*} [Fintype V] [DecidableEq V] (t : V → V → ℝ) (v U : V → ℝ) (h : Hyp t U) (N : ℕ) (E : ℝ) (ψ : Wave V) (hψ : IsGround t v U N E ψ)
    (x y : V) (hxy : x ≠ y) : |rho2 N ψ x y - rho N ψ x * rho N ψ y| ≤ (gma N ψ x y).re ^ 3 :=
  (density t v U h N E ψ hψ x y hxy).2.2
end refused_cube

namespace accepted_gaps
theorem t {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (t : V → V → ℝ) (v U : V → ℝ) (h : Hyp t U) (N : ℕ) (hN : 1 ≤ N) (i j : Conf V N) (hij : i ≠ j) :
    energy t v U (N + 1) + energy t v U (N - 1) < (ham_herm t v U h.symm N).eigenvalues i + (ham_herm t v U h.symm N).eigenvalues j :=
  gaps_mult t v U h N hN i j hij
end accepted_gaps

namespace refused_same_level
theorem t {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (t : V → V → ℝ) (v U : V → ℝ) (h : Hyp t U) (N : ℕ) (hN : 1 ≤ N) (i j : Conf V N) (hij : i = j) :
    energy t v U (N + 1) + energy t v U (N - 1) < (ham_herm t v U h.symm N).eigenvalues i + (ham_herm t v U h.symm N).eigenvalues j :=
  gaps_mult t v U h N hN i j hij
end refused_same_level

