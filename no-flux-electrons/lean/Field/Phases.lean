/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Field.Weak

/-!
# The other minimisers: only phases around the torus, and they tend to zero

`hol A μ x` = sum of `A` along the closed line through `x` in direction `μ`.  For EVERY gauge field the function `|1 - e^{i hol A μ x}|²/L²` is admissible (`0 ≤ W ≤ Δ_A`), so
`∑_x |1 - e^{i hol A μ x}|² ≤ L² M(A)`.  If `B = 0` is a magnetic field of `A`, the phase `e^{i hol A μ x}` is the same for all `x`, and `L |1 - e^{i hol A μ x}|² ≤ M(A)`.
A minimiser with `a M(A) ≤ C` therefore has `|1 - e^{i hol}|² ≤ C/(a L)`: this is part (iii) of the paper's Theorem main, with a rate.
-/

open scoped Real

namespace NoFlux
variable {L : ℕ} [NeZero L]

/-- The sum of the phases along the closed line through `x` in the direction `μ`. -/
noncomputable def hol (A : Bond L → ℝ) (μ : Fin 3) (x : Site L) : ℝ := ∑ j : ZMod L, A (x + Pi.single μ j, μ)
/-- The bond term of `Δ_A`. -/
noncomputable def dif (A : Bond L → ℝ) (f : Site L → ℂ) (b : Bond L) : ℂ := f b.1 - Complex.exp (Complex.I * A b) * f (tip b)

theorem sum_zmod {β : Type} [AddCommMonoid β] (F : ZMod L → β) : ∑ j, F j = ∑ n ∈ Finset.range L, F (n : ZMod L) :=
  Finset.sum_nbij' (fun j => j.val) (fun n => (n : ZMod L)) (fun j _ => Finset.mem_range.2 (ZMod.val_lt j)) (fun _ _ => Finset.mem_univ _) (fun j _ => ZMod.natCast_zmod_val j)
    (fun n hn => ZMod.val_natCast_of_lt (Finset.mem_range.1 hn)) (fun j _ => by rw [ZMod.natCast_zmod_val])
/-- One closed line: the phase around it costs. -/
theorem line (θ : ZMod L → ℝ) (f : ZMod L → ℂ) :
    ‖1 - Complex.exp (Complex.I * (∑ j, θ j : ℝ))‖ ^ 2 * ‖f 0‖ ^ 2 ≤ L * ∑ j, ‖f j - Complex.exp (Complex.I * θ j) * f (j + 1)‖ ^ 2 := by
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℕ → ℝ, Θ = fun n => ∑ m ∈ Finset.range n, θ (m : ZMod L) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℂ, g = fun n => Complex.exp (Complex.I * Θ n) * f (n : ZMod L) := ⟨_, rfl⟩
  have e1 : ∀ n, g n - g (n + 1) = Complex.exp (Complex.I * Θ n) * (f (n : ZMod L) - Complex.exp (Complex.I * θ (n : ZMod L)) * f ((n : ZMod L) + 1)) := fun n => by
    have h1 : Θ (n + 1) = Θ n + θ (n : ZMod L) := by rw [hΘ]; exact Finset.sum_range_succ _ _
    rw [hg]; simp only
    rw [h1, Complex.ofReal_add, mul_add, Complex.exp_add, Nat.cast_succ]; ring
  have e2 : ∑ n ∈ Finset.range L, (g n - g (n + 1)) = (1 - Complex.exp (Complex.I * (∑ j, θ j : ℝ))) * f 0 := by
    rw [Finset.sum_range_sub', hg, hΘ]; simp only
    rw [Finset.sum_range_zero, ← sum_zmod θ, ZMod.natCast_self, Nat.cast_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]; ring
  have e3 : ∀ n, ‖g n - g (n + 1)‖ = ‖f (n : ZMod L) - Complex.exp (Complex.I * θ (n : ZMod L)) * f ((n : ZMod L) + 1)‖ := fun n => by
    rw [e1, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← mul_pow, ← norm_mul, ← e2, sum_zmod fun j => ‖f j - Complex.exp (Complex.I * θ j) * f (j + 1)‖ ^ 2]
  calc ‖∑ n ∈ Finset.range L, (g n - g (n + 1))‖ ^ 2 ≤ (∑ n ∈ Finset.range L, ‖g n - g (n + 1)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (Finset.range L).card * ∑ n ∈ Finset.range L, ‖g n - g (n + 1)‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = _ := by rw [Finset.card_range]; congr 1; exact Finset.sum_congr rfl fun n _ => by rw [e3]

/-- **The phase around the torus as an admissible weight**, for every gauge field. -/
theorem hol_adm (A : Bond L → ℝ) (μ : Fin 3) : Admissible A fun x => ‖1 - Complex.exp (Complex.I * hol A μ x)‖ ^ 2 / (L : ℝ) ^ 2 := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  refine ⟨fun x => by positivity, fun f => ?_⟩
  have h1 : ∀ x : Site L, ‖1 - Complex.exp (Complex.I * hol A μ x)‖ ^ 2 * ‖f x‖ ^ 2 ≤ L * ∑ j : ZMod L, ‖dif A f (x + Pi.single μ j, μ)‖ ^ 2 := fun x => by
    have h := line (fun j => A (x + Pi.single μ j, μ)) (fun j => f (x + Pi.single μ j))
    have e : ∀ j : ZMod L, f (x + Pi.single μ j) - Complex.exp (Complex.I * A (x + Pi.single μ j, μ)) * f (x + Pi.single μ (j + 1)) = dif A f (x + Pi.single μ j, μ) := fun j => by
      have : tip ((x + Pi.single μ j, μ) : Bond L) = x + Pi.single μ (j + 1) := by unfold tip; rw [Pi.single_add, add_assoc]
      unfold dif; rw [this]
    simp only [e, Pi.single_zero, add_zero] at h
    exact h
  have h2 : ∑ x : Site L, ∑ j : ZMod L, ‖dif A f (x + Pi.single μ j, μ)‖ ^ 2 = L * ∑ x : Site L, ‖dif A f (x, μ)‖ ^ 2 := by
    have h : ∀ j : ZMod L, ∑ x : Site L, ‖dif A f (x + Pi.single μ j, μ)‖ ^ 2 = ∑ x : Site L, ‖dif A f (x, μ)‖ ^ 2 := fun j =>
      Equiv.sum_comp (Equiv.addRight (Pi.single μ j : Site L)) fun x => ‖dif A f (x, μ)‖ ^ 2
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => h j, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have h3 : ∑ x : Site L, ‖dif A f (x, μ)‖ ^ 2 ≤ ∑ b : Bond L, ‖dif A f b‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun x _ => Finset.single_le_sum (f := fun ν => ‖dif A f (x, ν)‖ ^ 2) (fun ν _ => sq_nonneg _) (Finset.mem_univ μ)
  have h4 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h1 x
  rw [← Finset.mul_sum, h2] at h4
  have e5 : ∑ x : Site L, ‖1 - Complex.exp (Complex.I * hol A μ x)‖ ^ 2 / (L : ℝ) ^ 2 * ‖f x‖ ^ 2 = (∑ x : Site L, ‖1 - Complex.exp (Complex.I * hol A μ x)‖ ^ 2 * ‖f x‖ ^ 2) / (L : ℝ) ^ 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [e5, div_le_iff₀ (by positivity)]
  calc _ ≤ (L : ℝ) * (L * ∑ x : Site L, ‖dif A f (x, μ)‖ ^ 2) := h4
    _ = (∑ x : Site L, ‖dif A f (x, μ)‖ ^ 2) * (L : ℝ) ^ 2 := by ring
    _ ≤ (∑ b : Bond L, ‖dif A f b‖ ^ 2) * (L : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h3 (by positivity)
/-- `∑_x |1 - e^{i hol A μ x}|² ≤ L² M(A)`. -/
theorem hol_le_M (A : Bond L → ℝ) (μ : Fin 3) : ∑ x : Site L, ‖1 - Complex.exp (Complex.I * hol A μ x)‖ ^ 2 ≤ (L : ℝ) ^ 2 * M A := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have h := le_M (hol_adm A μ)
  rw [← Finset.sum_div, div_le_iff₀ (by positivity)] at h
  linarith

/-! ### Without a magnetic field the phase does not depend on the line -/
theorem hol_self (A : Bond L → ℝ) (μ : Fin 3) (x : Site L) (c : ZMod L) : hol A μ (x + Pi.single μ c) = hol A μ x := by
  unfold hol
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (Equiv.sum_comp (Equiv.addLeft c) fun j => A (x + Pi.single μ j, μ))
  show _ = A (x + Pi.single μ (c + j), μ)
  rw [Pi.single_add, add_assoc]
/-- The difference between two neighbouring lines is the sum of the curl over the strip between them. -/
theorem hol_strip (A : Bond L → ℝ) (ρ : Fin 3) (x : Site L) :
    ∑ j : ZMod L, curl A (x + Pi.single (ρ + 1) j, ρ) = hol A (ρ + 1) x - hol A (ρ + 1) (x + Pi.single (ρ + 2) 1) ∧
    ∑ j : ZMod L, curl A (x + Pi.single (ρ + 2) j, ρ) = hol A (ρ + 2) (x + Pi.single (ρ + 1) 1) - hol A (ρ + 2) x := by
  have sh : ∀ (ν : Fin 3) (F : Site L → ℝ), ∑ j : ZMod L, F (x + Pi.single ν j + Pi.single ν 1) = ∑ j : ZMod L, F (x + Pi.single ν j) := fun ν F => by
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) fun j => F (x + Pi.single ν j))
    show _ = F (x + Pi.single ν (j + 1))
    rw [Pi.single_add, add_assoc]
  constructor
  · unfold hol curl tip
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 := sh (ρ + 1) fun y => A (y, ρ + 2)
    have h2 : ∑ j : ZMod L, A (x + Pi.single (ρ + 1) j + Pi.single (ρ + 2) 1, ρ + 1) = ∑ j : ZMod L, A (x + Pi.single (ρ + 2) 1 + Pi.single (ρ + 1) j, ρ + 1) :=
      Finset.sum_congr rfl fun j _ => by rw [add_right_comm]
    rw [h1, h2]; ring
  · unfold hol curl tip
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 := sh (ρ + 2) fun y => A (y, ρ + 1)
    have h2 : ∑ j : ZMod L, A (x + Pi.single (ρ + 2) j + Pi.single (ρ + 1) 1, ρ + 2) = ∑ j : ZMod L, A (x + Pi.single (ρ + 1) 1 + Pi.single (ρ + 2) j, ρ + 2) :=
      Finset.sum_congr rfl fun j _ => by rw [add_right_comm]
    rw [h1, h2]; ring
theorem exp_same {s t : ℝ} {n : ℤ} (h : s - t = 2 * π * n) : Complex.exp (Complex.I * s) = Complex.exp (Complex.I * t) := by
  have e : Complex.I * s = Complex.I * t + n * (2 * π * Complex.I) := by
    have h1 : (s : ℂ) = t + 2 * π * n := by have h2 := congrArg (fun r : ℝ => (r : ℂ)) h; push_cast at h2; linear_combination h2
    rw [h1]; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
theorem hol_step {q : ℕ} {A : Bond L → ℝ} (h : IsField q A (0 : Plaq L → ℝ)) (μ ν : Fin 3) (x : Site L) :
    Complex.exp (Complex.I * hol A μ (x + Pi.single ν 1)) = Complex.exp (Complex.I * hol A μ x) := by
  choose n hn using h.1
  have hc : ∀ p, curl A p = 2 * π * ((-(q * n p) : ℤ) : ℝ) := fun p => by have := hn p; rw [Pi.zero_apply] at this; push_cast; linarith
  have h3 : ∀ μ ν : Fin 3, ν = μ ∨ (∃ ρ, μ = ρ + 1 ∧ ν = ρ + 2) ∨ ∃ ρ, μ = ρ + 2 ∧ ν = ρ + 1 := by decide
  rcases h3 μ ν with rfl | ⟨ρ, rfl, rfl⟩ | ⟨ρ, rfl, rfl⟩
  · rw [hol_self]
  · have h1 := (hol_strip A ρ x).1
    simp only [hc, ← Finset.mul_sum, ← Int.cast_sum] at h1
    exact (exp_same h1.symm).symm
  · have h1 := (hol_strip A ρ x).2
    simp only [hc, ← Finset.mul_sum, ← Int.cast_sum] at h1
    exact exp_same h1.symm
/-- **`B = 0`: one phase per direction.** -/
theorem hol_const {q : ℕ} {A : Bond L → ℝ} (h : IsField q A (0 : Plaq L → ℝ)) (μ : Fin 3) (x : Site L) : Complex.exp (Complex.I * hol A μ x) = Complex.exp (Complex.I * hol A μ 0) := by
  have s1 : ∀ (ν : Fin 3) (n : ℕ) (y : Site L), Complex.exp (Complex.I * hol A μ (y + Pi.single ν (n : ZMod L))) = Complex.exp (Complex.I * hol A μ y) := fun ν n y => by
    induction n with
    | zero => rw [Nat.cast_zero, Pi.single_zero, add_zero]
    | succ n ih => rw [Nat.cast_succ, Pi.single_add, ← add_assoc, hol_step h, ih]
  have s2 : ∀ (ν : Fin 3) (c : ZMod L) (y : Site L), Complex.exp (Complex.I * hol A μ (y + Pi.single ν c)) = Complex.exp (Complex.I * hol A μ y) := fun ν c y => by
    have := s1 ν c.val y; rwa [ZMod.natCast_zmod_val] at this
  have e : x = 0 + Pi.single 0 (x 0) + Pi.single 1 (x 1) + Pi.single 2 (x 2) := by
    funext i; fin_cases i <;> simp
  rw [e, s2, s2, s2]
/-- **`B = 0`: `L |1 - e^{i hol}|² ≤ M(A)`**, for every line in every direction. -/
theorem hol_small {q : ℕ} {A : Bond L → ℝ} (h : IsField q A (0 : Plaq L → ℝ)) (μ : Fin 3) (x : Site L) : L * ‖1 - Complex.exp (Complex.I * hol A μ x)‖ ^ 2 ≤ M A := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have h1 := hol_le_M A μ
  rw [Finset.sum_congr rfl fun y _ => by rw [hol_const h μ y, ← hol_const h μ x], Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul] at h1
  push_cast at h1
  have h2 : (L : ℝ) ^ 2 * (L * ‖1 - Complex.exp (Complex.I * hol A μ x)‖ ^ 2) ≤ (L : ℝ) ^ 2 * M A := le_trans (le_of_eq (by ring)) h1
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- **The other minimisers.**  If the matter has the local inequality and a gauge field `A` has the magnetic field `B = 0` and the matter energy `E(0)` (every minimiser below `H₁` is of this kind), then the
phase of a pair around the torus is close to a multiple of `2π`: `|1 - e^{i hol}|² ≤ C/(a L)`. -/
theorem phases_small {q : ℕ} {E : (Bond L → ℝ) → ℝ} {a C : ℝ} (ha : 0 < a) (hloc : LocalMatter E a C) {A : Bond L → ℝ} {B : Plaq L → ℝ} (hB : IsField q A B) (h0 : ∀ p, B p = 0) (hE : E A = E 0)
    (μ : Fin 3) (x : Site L) : ‖1 - Complex.exp (Complex.I * hol A μ x)‖ ^ 2 ≤ C / (a * L) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have e : B = 0 := funext h0
  subst e
  have h1 := hloc.2 A
  have h2 := mul_le_mul_of_nonneg_left (hol_small hB μ x) ha.le
  rw [le_div_iff₀ (by positivity)]
  rw [hE, sub_self] at h1
  linarith
end NoFlux

#print axioms NoFlux.hol_adm
#print axioms NoFlux.phases_small
