/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoFlux
import Flux.Examples

/-!
# Examples for the criterion: the hypotheses can be satisfied, and four changed statements are false

`E = a M` has the two properties, for every `a > 0`.  Without matter (`E = 0`) flux enters as soon as `|h| > π/L²`; so the local inequality is needed.
The four definitions `Below`, `AboveWith`, `EverySize`, `NoConstant` are the theorems of `NoFluxStatement.lean` with one change; `Control.lean` uses them.
-/

open scoped Real

namespace NoFlux
namespace Examples

section
variable {L : ℕ} [NeZero L]

/-- `E = a M` satisfies the hypotheses with `C = 0`, for every `a > 0` and every size. -/
theorem aM_local {a : ℝ} (ha : 0 < a) : LocalMatter (fun A : Bond L → ℝ => a * M A) a 0 := by
  refine ⟨fun A => ?_, fun A => ?_⟩
  · show a * M 0 ≤ a * M A
    rw [M_zero, mul_zero]; exact mul_nonneg ha.le (M_nonneg A)
  · show a * M A - 0 ≤ a * M A - a * M 0
    rw [M_zero, mul_zero]
/-- The constant `C` is never negative. -/
theorem C_nonneg {E : (Bond L → ℝ) → ℝ} {a C : ℝ} (h : LocalMatter E a C) : 0 ≤ C := by
  have h1 := h.2 0
  rw [M_zero, mul_zero, sub_self] at h1; linarith
/-- `M(A) ≤ 12 L³`: for ONE size the local inequality holds for every `E` that is bounded below by `E(0)`, with a constant that grows with the size. -/
theorem M_le_volume (A : Bond L → ℝ) : M A ≤ 12 * (L : ℝ) ^ 3 := by
  refine (M_le A).trans ?_
  have h1 : ∀ b ∈ (Finset.univ : Finset (Bond L)), ‖1 - Complex.exp (Complex.I * A b)‖ ^ 2 ≤ (4 : ℝ) := by
    intro b _
    have h2 : ‖Complex.exp (Complex.I * A b)‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (A b)
    have h3 : ‖1 - Complex.exp (Complex.I * A b)‖ ≤ 2 := by
      calc _ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (Complex.I * A b)‖ := norm_sub_le _ _
        _ = 2 := by rw [h2, norm_one]; norm_num
    nlinarith [norm_nonneg (1 - Complex.exp (Complex.I * A b))]
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
  have h4 : Fintype.card (Bond L) = L ^ 3 * 3 := by
    show Fintype.card ((Fin 3 → ZMod L) × Fin 3) = _
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [Finset.card_univ, h4, nsmul_eq_mul]; push_cast; ring

/-- The uniform field with the flux `2πk` through every plane orthogonal to direction 3 is a magnetic field. -/
theorem uniform_field (L : ℕ) [NeZero L] (k : ℤ) : ∃ A : Bond L → ℝ, IsField 1 A (fun p => if p.2 = 2 then 2 * π * k / L ^ 2 else 0) := by
  let A : Bond L → ℝ := fun b => if b.2 = 0 then (QFlux.uniform L k).h (b.1 0, b.1 1)
    else if b.2 = 1 then (QFlux.uniform L k).v (b.1 0, b.1 1) else 0
  have a0 : ∀ y : Site L, A (y, 0) = (QFlux.uniform L k).h (y 0, y 1) := fun y => rfl
  have a1 : ∀ y : Site L, A (y, 1) = (QFlux.uniform L k).v (y 0, y 1) := fun y => rfl
  have a2 : ∀ y : Site L, A (y, 2) = 0 := fun y => rfl
  refine ⟨A, ?_, fun x => by simp⟩
  rintro ⟨y, ρ⟩
  have t0 : tip (y, (2 : Fin 3)) 0 = y 0 := by simp [tip]
  have t1 : tip (y, (2 : Fin 3)) 1 = y 1 := by simp [tip]
  fin_cases ρ
  · refine ⟨0, ?_⟩
    have c : curl A (y, 0) = A (y, 1) + A (tip (y, 1), 2) - A (tip (y, 2), 1) - A (y, 2) := rfl
    show (if (0 : Fin 3) = 2 then _ else (0 : ℝ)) = curl A (y, 0) + _
    rw [c, a1, a2, a1, a2, t0, t1]; simp
  · refine ⟨0, ?_⟩
    have c : curl A (y, 1) = A (y, 2) + A (tip (y, 2), 0) - A (tip (y, 0), 2) - A (y, 0) := rfl
    show (if (1 : Fin 3) = 2 then _ else (0 : ℝ)) = curl A (y, 1) + _
    rw [c, a0, a2, a0, a2, t0, t1]; simp
  · obtain ⟨n, hn⟩ := QFlux.uniform_isField (L := L) k (y 0, y 1)
    refine ⟨n, ?_⟩
    have c : curl A (y, 2) = QFlux.curl (QFlux.uniform L k) (y 0, y 1) := by
      have c' : curl A (y, 2) = A (y, 0) + A (tip (y, 0), 1) - A (tip (y, 1), 0) - A (y, 1) := rfl
      have u0 : tip (y, (0 : Fin 3)) 0 = y 0 + 1 := by simp [tip]
      have u1 : tip (y, (0 : Fin 3)) 1 = y 1 := by simp [tip]
      have w0 : tip (y, (1 : Fin 3)) 0 = y 0 := by simp [tip]
      have w1 : tip (y, (1 : Fin 3)) 1 = y 1 + 1 := by simp [tip]
      rw [c', a0, a1, a0, a1, u0, u1, w0, w1]
      simp only [QFlux.curl, QFlux.right, QFlux.up, Prod.mk_add_mk, add_zero]
    show (if (2 : Fin 3) = 2 then _ else (0 : ℝ)) = curl A (y, 2) + _
    rw [c, Nat.cast_one, mul_one]
    first
      | exact (ite_eq_left (rfl : (2 : Fin 3) = 2)).trans hn
      | simpa using hn

/-- **No matter.**  The energy of the uniform field with flux `2πk`, for `E = 0`. -/
lemma uniform_energy (L : ℕ) [NeZero L] (g h : ℝ) (k : ℤ) (A : Bond L → ℝ) {B : Plaq L → ℝ} (b0 : ∀ y : Site L, B (y, 0) = 0)
    (b1 : ∀ y : Site L, B (y, 1) = 0) (b2 : ∀ y : Site L, B (y, 2) = 2 * π * k / L ^ 2) :
    G (fun _ : Bond L → ℝ => 0) g h A B - G (fun _ : Bond L → ℝ => 0) g h 0 0 = 2 * π / g ^ 2 * (π * k ^ 2 / L - h * k * L) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have c3 : Fintype.card (Site L) = L ^ 3 := by
    show Fintype.card (Fin 3 → ZMod L) = _
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have s1 : ∑ x, B (x, 2) = L * (2 * π * k) := by
    rw [Finset.sum_congr rfl fun x _ => b2 x, Finset.sum_const, Finset.card_univ, c3, nsmul_eq_mul]
    push_cast; field_simp <;> ring
  have s2 : ∑ p, B p ^ 2 = (2 * π * k) ^ 2 / L := by
    have t0 : ∑ x, B (x, 0) ^ 2 = 0 := Finset.sum_eq_zero fun x _ => by rw [b0]; ring
    have t1 : ∑ x, B (x, 1) ^ 2 = 0 := Finset.sum_eq_zero fun x _ => by rw [b1]; ring
    have t2 : ∑ x, B (x, 2) ^ 2 = (2 * π * k) ^ 2 / L := by
      have e : ∀ x : Site L, B (x, 2) ^ 2 = (2 * π * k / (L : ℝ) ^ 2) ^ 2 := fun x => by rw [b2]
      rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_const, Finset.card_univ, c3, nsmul_eq_mul]
      push_cast; field_simp <;> ring
    rw [sum_plaq fun p => B p ^ 2]
    show ∑ x, B (x, 0) ^ 2 + ∑ x, B (x, 1) ^ 2 + ∑ x, B (x, 2) ^ 2 = _
    rw [t0, t1, t2]; ring
  rw [G_sub, s1, s2]; ring
end

/-- **Without matter flux enters above `π/L²`.**  `E = 0` has the first property, not the second one with constants that do not depend on the size. -/
theorem no_matter (L : ℕ) [NeZero L] {g h : ℝ} (hg : 0 < g) (hh : π / (L : ℝ) ^ 2 < |h|) (A : Bond L → ℝ) (B : Plaq L → ℝ)
    (hm : IsMinimiser 1 (fun _ : Bond L → ℝ => 0) g h A B) : ∃ p, B p ≠ 0 := by
  by_contra hc
  have hB0 : B = 0 := funext fun p => by_contra fun hp => hc ⟨p, hp⟩
  subst hB0
  have hπ := Real.pi_pos
  have hLp : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  obtain ⟨s, hs, hsh⟩ : ∃ s : ℤ, s ^ 2 = 1 ∧ (s : ℝ) * h = |h| := by
    rcases abs_choice h with e | e
    · exact ⟨1, by norm_num, by rw [e]; simp⟩
    · exact ⟨-1, by norm_num, by rw [e]; simp⟩
  have hs' : (s : ℝ) ^ 2 = 1 := by exact_mod_cast hs
  obtain ⟨A', hF⟩ := uniform_field L s
  have h1 := uniform_energy L g h s A' (B := fun p => if p.2 = 2 then 2 * π * s / L ^ 2 else 0) (fun _ => ite_eq_right (show ¬(0 : Fin 3) = 2 by decide))
    (fun _ => ite_eq_right (show ¬(1 : Fin 3) = 2 by decide)) (fun _ => ite_eq_left (show (2 : Fin 3) = 2 from rfl))
  have h2 := hm.2 A' _ hF
  have h3 : G (fun _ : Bond L → ℝ => 0) g h A 0 = G (fun _ : Bond L → ℝ => 0) g h 0 0 := rfl
  have h4 : π * (s : ℝ) ^ 2 / L - h * s * L < 0 := by
    rw [hs', show h * s * L = |h| * L by rw [← hsh]; ring, mul_one, sub_neg, div_lt_iff₀ hLp]
    rw [div_lt_iff₀ (by positivity)] at hh
    linarith [show |h| * (L : ℝ) ^ 2 = |h| * L * L by ring]
  have h5 : 2 * π / g ^ 2 * (π * (s : ℝ) ^ 2 / L - h * s * L) < 0 := mul_neg_of_pos_of_neg (by positivity) h4
  linarith

/-! ### Four changed statements that are false, and one that is true -/
/-- `NoFluxBelow` with another field in the place of `H₁`. -/
def Below (H : ℝ → ℝ → ℝ) : Prop := ∀ (q L : ℕ) [NeZero L] (E : (Bond L → ℝ) → ℝ) (a C g h : ℝ), 0 < a → 0 < g → LocalMatter E a C → |h| < H g a →
  C * g ^ 2 / (2 * π * (H g a - |h|)) < L →
  IsMinimiser q E g h 0 0 ∧ ∀ (A : Bond L → ℝ) (B : Plaq L → ℝ), IsMinimiser q E g h A B → (∀ p, B p = 0) ∧ E A = E 0
theorem below_is : Below H₁ = NoFluxBelow := rfl
/-- `1/π → 1/(2π)` in `1/H₁`. -/
noncomputable def Hbig (g a : ℝ) : ℝ := 1 / (1 / (2 * π) + π / (g ^ 2 * a))
/-- `1/π → 2/π` in `1/H₁`: a smaller field. -/
noncomputable def Hsmall (g a : ℝ) : ℝ := 1 / (1 / (π / 2) + π / (g ^ 2 * a))
/-- `π/(g² a) → π/(2 g² a)` in `1/H₁`: a larger field.  Nothing is claimed about `Below Hopen`. -/
noncomputable def Hopen (g a : ℝ) : ℝ := 1 / (1 / π + π / 2 / (g ^ 2 * a))
/-- `FluxAbove` with `c q` in the place of `π q`. -/
def AboveWith (c : ℝ) : Prop := ∀ (q L : ℕ) [NeZero L] (E : (Bond L → ℝ) → ℝ) (g h : ℝ), 1 ≤ q → 0 < g → (∀ A, E 0 ≤ E A) → c * q < |h| →
  ∀ (A : Bond L → ℝ) (B : Plaq L → ℝ), IsMinimiser q E g h A B → ∃ p, B p ≠ 0
theorem above_is : AboveWith π = FluxAbove := rfl
/-- `NoFluxBelow` without the condition on the size. -/
def EverySize : Prop := ∀ (q L : ℕ) [NeZero L] (E : (Bond L → ℝ) → ℝ) (a C g h : ℝ), 0 < a → 0 < g → LocalMatter E a C → |h| < H₁ g a →
  IsMinimiser q E g h 0 0 ∧ ∀ (A : Bond L → ℝ) (B : Plaq L → ℝ), IsMinimiser q E g h A B → (∀ p, B p = 0) ∧ E A = E 0
/-- `FluxCosts` without the constant `C`. -/
def NoConstant : Prop := ∀ (q L : ℕ) [NeZero L] (E : (Bond L → ℝ) → ℝ) (a C g h : ℝ), 0 < a → 0 < g → LocalMatter E a C →
  ∀ (A : Bond L → ℝ) (B : Plaq L → ℝ), IsField q A B → ∃ m : ℤ, (∀ z, flux B z = 2 * π * (q * m)) ∧
    2 * π / g ^ 2 * (H₁ g a - |h|) * |(q * m : ℝ)| * L ≤ G E g h A B - G E g h 0 0

lemma H₁_value : H₁ (2 * π) 1 = 4 * π / 5 := by
  have := Real.pi_pos; unfold H₁
  first
    | (field_simp; norm_num)
    | (field_simp; ring)
    | field_simp
/-- On the torus of side 2 the energy `E = 0` satisfies the local inequality with `a = 1`, `C = 96`. -/
lemma zero_local : LocalMatter (fun _ : Bond 2 → ℝ => 0) 1 96 :=
  ⟨fun _ => le_rfl, fun A => by
    have h := M_le_volume A
    have e : (12 : ℝ) * ((2 : ℕ) : ℝ) ^ 3 = 96 := by norm_num
    rw [e] at h
    show 1 * M A - 96 ≤ (0 : ℝ) - 0
    linarith⟩

/-- The version with `1/(2π)` is false. -/
theorem big_false : ¬ Below Hbig := by
  intro H
  have hπ := Real.pi_pos
  have e : Hbig (2 * π) 1 = 4 * π / 3 := by unfold Hbig; field_simp; norm_num
  have ab : |7 * π / 6| = 7 * π / 6 := abs_of_pos (by positivity)
  have h1 := H 1 1 (fun A => 1 * M A) 1 0 (2 * π) (7 * π / 6) one_pos (by positivity) (aM_local one_pos) (by rw [e, ab]; linarith) (by rw [zero_mul, zero_div]; norm_num)
  obtain ⟨p, hp⟩ := fluxAbove 1 1 _ (2 * π) (7 * π / 6) le_rfl (by positivity) (aM_local one_pos).1 (by rw [ab]; push_cast; linarith) 0 0 h1.1
  exact hp rfl
/-- The version with `2/π` is true: it is weaker. -/
theorem small_true : Below Hsmall := by
  intro q L _ E a C g h ha hg hl hh hL
  have hπ := Real.pi_pos
  have h1 : Hsmall g a ≤ H₁ g a := by
    unfold Hsmall H₁
    refine one_div_le_one_div_of_le (by positivity) (add_le_add ?_ le_rfl)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  refine noFluxBelow q L E a C g h ha hg hl (hh.trans_le h1) (lt_of_le_of_lt ?_ hL)
  have h2 : 0 < Hsmall g a - |h| := by linarith
  exact div_le_div_of_nonneg_left (mul_nonneg (C_nonneg hl) (sq_nonneg g)) (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
/-- Flux need not enter above `πq/2`. -/
theorem half_false : ¬ AboveWith (π / 2) := by
  intro H
  have hπ := Real.pi_pos
  have ab : |3 * π / 4| = 3 * π / 4 := abs_of_pos (by positivity)
  have h1 := noFluxBelow 1 1 (fun A => 1 * M A) 1 0 (2 * π) (3 * π / 4) one_pos (by positivity) (aM_local one_pos) (by rw [H₁_value, ab]; linarith)
    (by rw [zero_mul, zero_div]; norm_num)
  obtain ⟨p, hp⟩ := H 1 1 _ (2 * π) (3 * π / 4) le_rfl (by positivity) (aM_local one_pos).1 (by rw [ab]; push_cast; linarith) 0 0 h1.1
  exact hp rfl
/-- Without the condition on the size the theorem is false: no matter, `L = 2`, `C = 96`. -/
theorem everySize_false : ¬ EverySize := by
  intro H
  have hπ := Real.pi_pos
  have ab : |π / 2| = π / 2 := abs_of_pos (by positivity)
  have h1 := H 1 2 (fun _ => 0) 1 96 (2 * π) (π / 2) one_pos (by positivity) zero_local (by rw [H₁_value, ab]; linarith)
  have h2 : π / ((2 : ℕ) : ℝ) ^ 2 < |π / 2| := by
    have e : π / ((2 : ℕ) : ℝ) ^ 2 = π / 4 := by norm_num
    rw [ab, e]; linarith
  obtain ⟨p, hp⟩ := no_matter 2 (by positivity : (0 : ℝ) < 2 * π) h2 0 0 h1.1
  exact hp rfl
/-- The constant `C` cannot be left out of the price of flux: no matter, `L = 2`, one flux quantum. -/
theorem noConstant_false : ¬ NoConstant := by
  intro H
  have hπ := Real.pi_pos
  obtain ⟨A, hF⟩ := uniform_field 2 1
  obtain ⟨m, hm, h1⟩ := H 1 2 (fun _ => 0) 1 96 (2 * π) 0 one_pos (by positivity) zero_local A _ hF
  have h2 := uniform_energy 2 (2 * π) 0 1 A (B := fun p => if p.2 = 2 then 2 * π * ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) ^ 2 else 0)
    (fun _ => ite_eq_right (show ¬(0 : Fin 3) = 2 by decide)) (fun _ => ite_eq_right (show ¬(1 : Fin 3) = 2 by decide))
    (fun _ => ite_eq_left (show (2 : Fin 3) = 2 from rfl))
  have h3 : (m : ℝ) = 1 := by
    have h4 := hm 0
    unfold flux at h4
    simp only [ite_true, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h4
    push_cast at h4
    have h5 : 2 * π * (m : ℝ) = 2 * π * 1 := by linarith [h4]
    exact mul_left_cancel₀ (show (2 * π : ℝ) ≠ 0 by positivity) h5
  have key := le_of_le_of_eq h1 h2
  have e1 : |((1 : ℕ) : ℝ) * (m : ℝ)| = 1 := by rw [h3]; norm_num
  have h6 : (0 : ℝ) < 2 * π / (2 * π) ^ 2 := by positivity
  rw [H₁_value, e1, abs_zero] at key
  generalize 2 * π / (2 * π) ^ 2 = c at key h6
  push_cast at key
  have h7 := mul_pos h6 hπ
  first
    | linarith [h7]
    | nlinarith [h7]

end Examples
end NoFlux

#print axioms NoFlux.Examples.no_matter
#print axioms NoFlux.Examples.everySize_false
#print axioms NoFlux.Examples.noConstant_false
