/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Flux.Dual
import XYTwist.Torus

/-!
# Three dimensions: cutting the torus into planes

Sites, bonds and `tip` are those of the spin model (`XYTwist/Torus.lean`): `Site 3 L = Fin 3 → ZMod L`, the bond `(x, μ)` goes from
`x` to `x + e_μ`.  A plaquette `(x, ρ)` has corner `x` and is orthogonal to the direction `ρ`; its sides are `ρ + 1`, `ρ + 2` (mod 3).
The third direction is `ρ = 2`.
-/

open scoped Real

namespace QFlux
open XYT (Bond tip)

/-- Plaquettes of the three-dimensional torus: (corner, normal direction). -/
abbrev Plaq (L : ℕ) := XYT.Site 3 L × Fin 3

variable {L : ℕ}

/-- The lattice curl of a gauge field on the plaquette `(x, ρ)`. -/
def curl3 (A : Bond 3 L → ℝ) (p : Plaq L) : ℝ :=
  A (p.1, p.2 + 1) + A (tip (p.1, p.2 + 1), p.2 + 2) - A (tip (p.1, p.2 + 2), p.2 + 1) - A (p.1, p.2 + 2)

/-- `B` is a magnetic field of `A`: `B = curl A` modulo `2π` on every plaquette, and `B` has no
monopoles: the flux out of every unit cube is zero. -/
def IsField3 (A : Bond 3 L → ℝ) (B : Plaq L → ℝ) : Prop :=
  (∀ p, ∃ n : ℤ, B p = curl3 A p + 2 * π * n) ∧ ∀ x, ∑ ρ : Fin 3, (B (tip (x, ρ), ρ) - B (x, ρ)) = 0

/-- `W` is a multiplication operator with `0 ≤ W ≤ Δ_A` on the three-dimensional torus
(`⟨f, Δ_A f⟩ = ∑_b |f_x - e^{iA_b} f_y|²`, the form of `XYT.Lap_quad`). -/
def IsWeight3 [NeZero L] (A : Bond 3 L → ℝ) (W : XYT.Site 3 L → ℝ) : Prop :=
  (∀ x, 0 ≤ W x) ∧ ∀ f : XYT.Site 3 L → ℂ,
    ∑ x, W x * ‖f x‖ ^ 2 ≤ ∑ b : Bond 3 L, ‖f b.1 - Complex.exp (Complex.I * A b) * f (tip b)‖ ^ 2

/-- The site with coordinates `x` in the plane of height `z`. -/
def pt (x : Site L) (z : ZMod L) : XYT.Site 3 L := ![x.1, x.2, z]

/-- The sites of the three-dimensional torus are the sites of its planes. -/
def ptEquiv (L : ℕ) : ZMod L × Site L ≃ XYT.Site 3 L where
  toFun p := pt p.2 p.1
  invFun y := (y 2, (y 0, y 1))
  left_inv p := by simp [pt]
  right_inv y := by funext i; fin_cases i <;> rfl

lemma sum_planes [NeZero L] (f : XYT.Site 3 L → ℝ) : ∑ y, f y = ∑ z, ∑ x, f (pt x z) := by
  rw [← Fintype.sum_prod_type' (fun z x => f (pt x z))]
  exact (Fintype.sum_equiv (ptEquiv L) _ _ fun p => rfl).symm

lemma tip0 (x : Site L) (z : ZMod L) : tip (pt x z, (0 : Fin 3)) = pt (right x) z := by
  funext i; fin_cases i <;> simp [tip, pt, right]
lemma tip1 (x : Site L) (z : ZMod L) : tip (pt x z, (1 : Fin 3)) = pt (up x) z := by
  funext i; fin_cases i <;> simp [tip, pt, up]
lemma tip2 (x : Site L) (z : ZMod L) : tip (pt x z, (2 : Fin 3)) = pt x (z + 1) := by
  funext i; fin_cases i <;> simp [tip, pt]

/-- The gauge field in the plane of height `z`. -/
def slice (A : Bond 3 L → ℝ) (z : ZMod L) : Gauge L := ⟨fun x => A (pt x z, 0), fun x => A (pt x z, 1)⟩

lemma curl_slice (A : Bond 3 L → ℝ) (x : Site L) (z : ZMod L) : curl (slice A z) x = curl3 A (pt x z, 2) := by
  have e1 : (2 : Fin 3) + 1 = 0 := rfl
  have e2 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [curl, curl3, slice, e1, e2, tip0, tip1]

variable [NeZero L]

/-- The flux through the plane of height `z`. -/
def flux (B : Plaq L → ℝ) (z : ZMod L) : ℝ := ∑ x, B (pt x z, 2)

lemma flux_step {A : Bond 3 L → ℝ} {B : Plaq L → ℝ} (h : IsField3 A B) (z : ZMod L) : flux B (z + 1) = flux B z := by
  have h1 : ∑ x : Site L, ∑ ρ : Fin 3, (B (tip (pt x z, ρ), ρ) - B (pt x z, ρ)) = 0 :=
    Finset.sum_eq_zero fun x _ => h.2 _
  simp only [Fin.sum_univ_three, tip0, tip1, tip2, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1
  rw [sum_right fun x => B (pt x z, 0), sum_up fun x => B (pt x z, 1)] at h1
  unfold flux; linarith

/-- Without monopoles the flux is the same through all parallel planes. -/
lemma flux_const {A : Bond 3 L → ℝ} {B : Plaq L → ℝ} (h : IsField3 A B) (z : ZMod L) : flux B z = flux B 0 := by
  have h1 : ∀ n : ℕ, flux B (n : ZMod L) = flux B 0 := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih => rw [Nat.cast_succ, flux_step h, ih]
  rw [← h1 z.val, ZMod.natCast_zmod_val]

/-- The common flux through the planes orthogonal to direction 3 is `2πk` with an integer `k`. -/
theorem flux_three {A : Bond 3 L → ℝ} {B : Plaq L → ℝ} (h : IsField3 A B) : ∃ k : ℤ, ∀ z, flux B z = 2 * π * k := by
  obtain ⟨k, hk⟩ := flux_quantised (slice A 0) (fun x => B (pt x 0, 2)) fun x => by
    rw [curl_slice]; exact h.1 _
  exact ⟨k, fun z => (flux_const h z).trans hk⟩

/-- Weights of the planes together form a weight in three dimensions:
`Δ_A` is at least the direct sum of the plane operators. -/
lemma weight_of_planes (A : Bond 3 L → ℝ) (W : ZMod L → Site L → ℝ) (hW : ∀ z, IsLocalWeight (slice A z) (W z)) :
    IsWeight3 A fun y => W (y 2) (y 0, y 1) := by
  refine ⟨fun y => (hW _).1 _, fun f => ?_⟩
  rw [sum_planes, Fintype.sum_prod_type, sum_planes]
  refine Finset.sum_le_sum fun z _ => ?_
  refine ((hW z).2 fun x => f (pt x z)).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [Fin.sum_univ_three, tip0, tip1]
  simp only [slice, smul_eq_mul, mul_comm Complex.I]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Flux in three dimensions, operator form.**  If the flux through the planes orthogonal to direction 3 is `2πk`,
there is a multiplication operator `0 ≤ W ≤ Δ_A` with
`a ∑ W + κ ∑ B₃² ≥ L |k| / (1/(2a) + 1/(4π²κ))`. -/
theorem flux_weight_three {A : Bond 3 L → ℝ} {B : Plaq L → ℝ} (h : IsField3 A B) {k : ℤ}
    (hk : ∀ z, flux B z = 2 * π * k) {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ) :
    ∃ W, IsWeight3 A W ∧
      L * (|(k : ℝ)| / (1 / (2 * a) + 1 / (4 * π ^ 2 * κ))) ≤ a * ∑ x, W x + κ * ∑ x, B (x, 2) ^ 2 := by
  have h1 : ∀ z : ZMod L, ∃ W, IsLocalWeight (slice A z) W ∧
      |(k : ℝ)| / (1 / (2 * a) + 1 / (4 * π ^ 2 * κ)) ≤ a * ∑ x, W x + κ * ∑ x, B (pt x z, 2) ^ 2 := fun z =>
    flux_weight_energy (slice A z) (fun x => B (pt x z, 2)) (fun x => by rw [curl_slice]; exact h.1 _) k (hk z) ha hκ
  choose W hW hs using h1
  refine ⟨_, weight_of_planes A W hW, ?_⟩
  have h2 := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hs z
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at h2
  rw [sum_planes, sum_planes]
  exact h2

end QFlux
