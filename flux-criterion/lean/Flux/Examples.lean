/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Flux.Dual

/-!
# Examples: no field, one Dirac flux, the uniform field
-/

open scoped Real

namespace QFlux

variable {L : ℕ} [NeZero L]

/-- The gauge field zero. -/
def Gauge.zero (L : ℕ) : Gauge L := ⟨fun _ => 0, fun _ => 0⟩

lemma energy_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (e : E) :
    energy (Gauge.zero L) (fun _ => e) = 0 := by simp [energy, Gauge.zero]

/-- No field: the zero field belongs to the zero gauge field, `k = 0`, and both sides vanish. -/
theorem example_zero : IsField (Gauge.zero L) (fun _ => 0) ∧
    √|((0 : ℤ) : ℝ)| = √(energy (Gauge.zero L) (fun _ => (1 : ℂ)) / 2)
      + 1 / (2 * π) * √(∑ _x : Site L, (0 : ℝ) ^ 2) := by
  refine ⟨fun x => ⟨0, by simp [curl, Gauge.zero]⟩, ?_⟩
  rw [energy_const]; simp

/-- Dirac flux `2π` on one plaquette, no gauge field: `k = 1` and equality holds, so the constant
`1/2π` cannot be improved. -/
theorem example_dirac (x₀ : Site L) :
    IsField (Gauge.zero L) (Pi.single x₀ (2 * π)) ∧
    ∑ x, (Pi.single x₀ (2 * π) : Site L → ℝ) x = 2 * π * (1 : ℤ) ∧
    √|((1 : ℤ) : ℝ)| = √(energy (Gauge.zero L) (fun _ => (1 : ℂ)) / 2)
      + 1 / (2 * π) * √(∑ x, (Pi.single x₀ (2 * π) : Site L → ℝ) x ^ 2) := by
  have hπ := Real.pi_pos
  refine ⟨fun x => ?_, by simp, ?_⟩
  · rcases eq_or_ne x x₀ with rfl | h
    · exact ⟨1, by simp [curl, Gauge.zero]⟩
    · exact ⟨0, by simp [curl, Gauge.zero, h]⟩
  · have e : ∑ x, (Pi.single x₀ (2 * π) : Site L → ℝ) x ^ 2 = (2 * π) ^ 2 := by
      rw [Finset.sum_eq_single x₀ (fun b _ hb => by simp [hb]) (by simp)]; simp
    rw [energy_const, e, Real.sqrt_sq (by positivity)]
    simp; field_simp

lemma val_step (t : ZMod L) :
    ((t + 1).val : ℝ) - (t.val : ℝ) = 1 - if t = -1 then (L : ℝ) else 0 := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have ht : ((t.val : ℕ) : ZMod L) = t := ZMod.natCast_zmod_val t
  have hlt := ZMod.val_lt t
  have e : ((t.val + 1 : ℕ) : ZMod L) = t + 1 := by push_cast; rw [ht]
  rcases Nat.lt_or_ge (t.val + 1) L with h | h
  · have h1 : (t + 1).val = t.val + 1 := by rw [← e]; exact ZMod.val_natCast_of_lt h
    have h2 : t ≠ -1 := by
      intro h3
      rw [h3, neg_add_cancel, ZMod.val_zero] at h1; omega
    rw [h1, ite_eq_right h2]; push_cast; ring
  · have h0 : t.val + 1 = L := by omega
    have h1 : t + 1 = 0 := by rw [← e, h0, ZMod.natCast_self]
    have h2 : t = -1 := eq_neg_of_add_eq_zero_left h1
    have h3 : (t.val : ℝ) + 1 = L := by exact_mod_cast h0
    rw [h1, ite_eq_left h2, ZMod.val_zero]; push_cast; linarith

/-- A gauge field for the uniform magnetic field `2πk/L²`. -/
noncomputable def uniform (L : ℕ) (k : ℤ) : Gauge L where
  h x := if x.1 = -1 then -(2 * π * k / L) * (x.2.val : ℝ) else 0
  v x := 2 * π * k / L ^ 2 * (x.1.val : ℝ)

/-- For every integer `k` the uniform field with `k` flux quanta exists. -/
theorem uniform_isField (k : ℤ) : IsField (uniform L k) (fun _ => 2 * π * k / L ^ 2) := by
  intro x
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have s1 := val_step x.1
  have s2 := val_step x.2
  have c : curl (uniform L k) x = (if x.1 = -1 then -(2 * π * k / L)
      * ((x.2.val : ℝ) - ((x.2 + 1).val : ℝ)) else 0)
      + 2 * π * k / L ^ 2 * (((x.1 + 1).val : ℝ) - (x.1.val : ℝ)) := by
    simp only [curl, uniform, right, up, Prod.fst_add, Prod.snd_add, add_zero]
    split_ifs <;> ring
  rw [c, s1, show (x.2.val : ℝ) - ((x.2 + 1).val : ℝ) = -(1 - if x.2 = -1 then (L : ℝ) else 0) by
    linarith]
  by_cases h1 : x.1 = -1
  · by_cases h2 : x.2 = -1
    · refine ⟨k, ?_⟩
      simp only [h1, h2, ite_true]; field_simp; ring
    · refine ⟨0, ?_⟩
      simp only [h1, h2, ite_true, ite_false]; push_cast; field_simp; ring
  · refine ⟨0, ?_⟩
    simp only [h1, ite_false]; push_cast; ring

/-- Every gauge field of the uniform magnetic field with `k` flux quanta costs an energy of order
`|k|`: `|k|^{1/2} - |k|/L ≤ (energy/2)^{1/2}`. -/
theorem example_uniform {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : Gauge L) (k : ℤ) (hA : IsField A (fun _ => 2 * π * k / L ^ 2)) (ψ : Site L → E)
    (hψ : ∀ x, ‖ψ x‖ = 1) : √|(k : ℝ)| - |(k : ℝ)| / L ≤ √(energy A ψ / 2) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hπ := Real.pi_pos
  have hcard : (Fintype.card (Site L) : ℝ) = L ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]; push_cast; ring
  have h := flux_inequality A _ hA k (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; field_simp) ψ hψ
  have e : √(∑ _x : Site L, (2 * π * k / L ^ 2 : ℝ) ^ 2) = 2 * π * (|(k : ℝ)| / L) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have := sq_abs (k : ℝ)
    field_simp
    nlinarith
  rw [e] at h
  have e2 : 1 / (2 * π) * (2 * π * (|(k : ℝ)| / L)) = |(k : ℝ)| / L := by field_simp
  linarith

end QFlux
