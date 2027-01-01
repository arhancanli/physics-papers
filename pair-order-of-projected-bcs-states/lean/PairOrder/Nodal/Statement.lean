import PairOrder.Projected
import Mathlib.Data.Real.Sign

/-!
# The statement: pair order of the projected d-wave state with node lines, at every doping

All definitions used, in plain words.

* `Site L`: the square lattice with `L × L` sites `x = (x₁, x₂)`, `0 ≤ x₁, x₂ < L`. The same pairs of numbers label the
  allowed momenta `p = (2π q₁ / L, 2π (q₂ + 1/2) / L)`: periodic in direction 1, antiperiodic in direction 2. So no
  allowed momentum lies on a diagonal `p₁ = ± p₂`.
* `wave q x = exp (i p · x) / L`: the plane wave. `mode c (q, true)` annihilates an electron with momentum `p` and spin up,
  `mode c (q, false)` one with momentum `-p` and spin down; `c` are the annihilation operators of the sites.
* `gap D q = D (cos p₁ - cos p₂)`: the d-wave gap with its two node lines. `energy D ξ q = √(ξ_p² + Δ_p²)`, where the band
  energy `ξ` (chemical potential included) is any real function of the allowed momenta. (For the singlet state of the
  textbooks `ξ` is even; the theorem does not need it.)
* `bcsU = √((1 + ξ/E)/2)`, `bcsV = sign Δ √((1 - ξ/E)/2)`: the numbers `u_p`, `v_p` of Bardeen, Cooper, Schrieffer.
* `bcs c vac D ξ z = ∏_p (u_p + z v_p c⁺_{p↑} c⁺_{-p↓}) vac`. The factors commute, so the order of the product is irrelevant.
  The real number `z > 0` (fugacity) sets the mean number of electrons.
* `projected c vac D ξ z = gutz c (bcs c vac D ξ z)`: all parts with a doubly occupied site are removed. Not normalised.
* `number c`: the number of electrons. `mean A ψ = Re ⟨ψ, A ψ⟩ / ⟨ψ, ψ⟩`. Mean doping `δ`: the mean number is `(1 - δ) L²`.
* `pairOp c D ξ ε = ∑ (v_p / u_p) c⁺_{p↑} c⁺_{-p↓}` over the momenta with `u_p ≥ ε`: a pair creator with the signs of the
  d-wave gap; its coefficients are at most `1/ε` in absolute value (`pairOp_coeff_le`).
* `lam` is a lower bound of `D / max E`.

Order of the quantifiers: `ε`, `m`, `L₀` depend only on `δ` and `lam`, not on the band `ξ`, not on `D`, not on `L`.
The statement is about a state, not about ground states of a Hamiltonian, and not about one fixed distance.
-/

open Finset Complex

namespace PairOrder.Nodal

/-- The sites of the lattice; also the labels of the allowed momenta. -/
abbrev Site (L : ℕ) := Fin L × Fin L

/-- First component of the momentum, periodic direction. -/
noncomputable def mom₁ {L : ℕ} (q : Site L) : ℝ := 2 * Real.pi * (q.1 : ℕ) / L

/-- Second component of the momentum, antiperiodic direction. -/
noncomputable def mom₂ {L : ℕ} (q : Site L) : ℝ := 2 * Real.pi * ((q.2 : ℕ) + 1 / 2) / L

/-- The plane wave with momentum label `q` at the site `x`. -/
noncomputable def wave {L : ℕ} (q x : Site L) : ℂ :=
  (L : ℂ)⁻¹ * exp (((mom₁ q * (x.1 : ℕ) + mom₂ q * (x.2 : ℕ) : ℝ) : ℂ) * I)

/-- The d-wave gap. -/
noncomputable def gap {L : ℕ} (D : ℝ) (q : Site L) : ℝ := D * (Real.cos (mom₁ q) - Real.cos (mom₂ q))

/-- The quasiparticle energy. -/
noncomputable def energy {L : ℕ} (D : ℝ) (ξ : Site L → ℝ) (q : Site L) : ℝ := √(ξ q ^ 2 + gap D q ^ 2)

/-- The amplitude `u_p`. -/
noncomputable def bcsU {L : ℕ} (D : ℝ) (ξ : Site L → ℝ) (q : Site L) : ℝ := √((1 + ξ q / energy D ξ q) / 2)

/-- The amplitude `v_p`, with the sign of the gap. -/
noncomputable def bcsV {L : ℕ} (D : ℝ) (ξ : Site L → ℝ) (q : Site L) : ℝ :=
  Real.sign (gap D q) * √((1 - ξ q / energy D ξ q) / 2)

section Operators

variable {L : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Annihilators in momentum space: `(q, true)` is `p` up, `(q, false)` is `-p` down. -/
noncomputable def mode (c : Site L × Bool → H →L[ℂ] H) (i : Site L × Bool) : H →L[ℂ] H :=
  ∑ x, (if i.2 then starRingEnd ℂ (wave i.1 x) else wave i.1 x) • c (x, i.2)

/-- The creator of the pair `p` up, `-p` down. -/
noncomputable def modePair (c : Site L × Bool → H →L[ℂ] H) (q : Site L) : H →L[ℂ] H :=
  star (mode c (q, true)) * star (mode c (q, false))

/-- The state of Bardeen, Cooper and Schrieffer with fugacity `z`, before the projection. -/
noncomputable def bcs (c : Site L × Bool → H →L[ℂ] H) (vac : H) (D : ℝ) (ξ : Site L → ℝ) (z : ℝ) : H :=
  ((univ : Finset (Site L)).toList.map fun q =>
    ((bcsU D ξ q : ℝ) : ℂ) • (1 : H →L[ℂ] H) + ((z * bcsV D ξ q : ℝ) : ℂ) • modePair c q).prod vac

/-- The projected state. -/
noncomputable def projected [FiniteDimensional ℂ H] (c : Site L × Bool → H →L[ℂ] H) (vac : H) (D : ℝ)
    (ξ : Site L → ℝ) (z : ℝ) : H := gutz c (bcs c vac D ξ z)

/-- The number of electrons. -/
noncomputable def number (c : Site L × Bool → H →L[ℂ] H) : H →L[ℂ] H := ∑ i, occ c i

/-- The pair creator with the signs of the d-wave gap, momenta with `u_p ≥ ε` only. -/
noncomputable def pairOp (c : Site L × Bool → H →L[ℂ] H) (D : ℝ) (ξ : Site L → ℝ) (ε : ℝ) : H →L[ℂ] H :=
  ∑ q with ε ≤ bcsU D ξ q, ((bcsV D ξ q / bcsU D ξ q : ℝ) : ℂ) • modePair c q

end Operators

/-- **Pair order of the projected d-wave state with node lines at every mean doping `0 < δ < 1`.** -/
def NodalOrder.{u} : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ lam : ℝ, 0 < lam →
    ∃ ε > 0, ∃ m > 0, ∃ L₀ : ℕ, ∀ L ≥ L₀, Even L → ∀ (D : ℝ) (ξ : Site L → ℝ), 0 < D → (∀ q, lam * energy D ξ q ≤ D) →
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
        (c : Site L × Bool → H →L[ℂ] H) (vac : H), Electrons c vac →
        (∃ z > 0, mean (number c) (projected c vac D ξ z) = (1 - δ) * L ^ 2) ∧
        ∀ z > 0, mean (number c) (projected c vac D ξ z) = (1 - δ) * L ^ 2 →
          let ψ := projected c vac D ξ z
          let A := pairOp c D ξ ε
          ψ ≠ 0 ∧ m * L ^ 2 ≤ mean A ψ ∧ (m * L ^ 2) ^ 2 ≤ mean (A * star A) ψ

/-- The coefficients of the pair creator are bounded by `1/ε`. -/
theorem pairOp_coeff_le {L : ℕ} (D : ℝ) (ξ : Site L → ℝ) {ε : ℝ} (hε : 0 < ε) {q : Site L}
    (h : ε ≤ bcsU D ξ q) : |bcsV D ξ q / bcsU D ξ q| ≤ 1 / ε := by
  have hu : 0 < bcsU D ξ q := hε.trans_le h
  have hE : |ξ q / energy D ξ q| ≤ 1 := by
    have h0 : 0 ≤ energy D ξ q := Real.sqrt_nonneg _
    rw [abs_div, abs_of_nonneg h0]
    refine div_le_one_of_le₀ ?_ h0
    rw [energy, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (gap D q)])
  have hv : |bcsV D ξ q| ≤ 1 := by
    rw [bcsV, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : |Real.sign (gap D q)| ≤ 1 := by
      rcases Real.sign_apply_eq (gap D q) with g | g | g <;> rw [g] <;> norm_num
    have h2 : √((1 - ξ q / energy D ξ q) / 2) ≤ 1 :=
      Real.sqrt_le_one.mpr (by linarith [(abs_le.mp hE).1])
    exact mul_le_one₀ h1 (Real.sqrt_nonneg _) h2
  rw [abs_div, abs_of_pos hu]
  exact div_le_div₀ zero_le_one hv hε h

end PairOrder.Nodal
