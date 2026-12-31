import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic
open Polynomial Finset
namespace PrandtlBound

/-- the bracket of the lemma in d dimensions, harmonic l, Hermite degree n -/
theorem bracket_nonneg (d n l : ℕ) (hd : 2 ≤ d) (hl : 2 ≤ l) (hn : l ≤ n) :
    0 ≤ ((d:ℝ) - 1) * n ^ 2 - (3 * d - 2) * n + l * (l + d - 2) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hn
  push_cast
  have h : ((2 + a : ℝ) - 1) * (2 + b + c) ^ 2 - (3 * (2 + a) - 2) * (2 + b + c) + (2 + b) * (2 + b + (2 + a) - 2)
      = 4 * b + 2 * b ^ 2 + c ^ 2 + 2 * b * c + 2 * a * b + a * c + a * b ^ 2 + a * c ^ 2 + 2 * a * b * c := by ring
  rw [h]; positivity

/-- it vanishes only for l = n = 2 -/
theorem bracket_eq_zero (d n l : ℕ) (hd : 2 ≤ d) (hl : 2 ≤ l) (hn : l ≤ n)
    (h0 : ((d:ℝ) - 1) * n ^ 2 - (3 * d - 2) * n + l * (l + d - 2) = 0) : l = 2 ∧ n = 2 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hn
  push_cast at h0
  have h : (4 * b : ℝ) + c ^ 2 + (2 * b ^ 2 + 2 * b * c + 2 * a * b + a * c + a * b ^ 2 + a * c ^ 2 + 2 * a * b * c) = 0 := by
    linear_combination h0
  have r : (0:ℝ) ≤ 2 * b ^ 2 + 2 * b * c + 2 * a * b + a * c + a * b ^ 2 + a * c ^ 2 + 2 * a * b * c := by positivity
  have hb0 : (0:ℝ) ≤ b := by positivity
  have hb : (b:ℝ) = 0 := by nlinarith [sq_nonneg (c:ℝ)]
  have hc : (c:ℝ) = 0 := by
    have : (c:ℝ) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (c:ℝ)]
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
  have hb' : b = 0 := by exact_mod_cast hb
  have hc' : c = 0 := by exact_mod_cast hc
  subst hb'; subst hc'; simp

/-- norm of the Laplacian on a Laguerre polynomial, from integration by parts alone.
E = integral against t^alpha exp(-t); p solves t p'' + (alpha+1-t) p' + k p = 0; the Laplacian of G^l Y_l p(G^2) is G^l Y_l 4 (t p' - k p) -/
theorem laplacian_norm (α k : ℝ) (E : ℝ[X] →ₗ[ℝ] ℝ)
    (hE : ∀ q : ℝ[X], E (X * derivative q + C (α + 1) * q - X * q) = 0) (p : ℝ[X])
    (hp : X * derivative (derivative p) = -(C (α + 1) * derivative p) + X * derivative p - C k * p) :
    E ((X * derivative p - C k * p) ^ 2) = k * (k + α) * E (p ^ 2) := by
  have key : (X * derivative p - C k * p) ^ 2
      = (X * derivative (X * (derivative p * derivative p)) + C (α + 1) * (X * (derivative p * derivative p)) - X * (X * (derivative p * derivative p)))
        + C α * (X * derivative (p * derivative p) + C (α + 1) * (p * derivative p) - X * (p * derivative p)) + C (k * (k + α)) * p ^ 2 := by
    simp only [derivative_mul, derivative_X, C_add, C_mul, C_1] at hp ⊢
    linear_combination (-(2 * X * derivative p + C α * p)) * hp
  have hs : ∀ (a : ℝ) (q : ℝ[X]), E (C a * q) = a * E q := fun a q => by rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  rw [key, map_add, map_add, hE, hs, hE, hs]; ring

/-- such an E exists (Gamma function), so the theorem is not empty -/
theorem weight_exists (α : ℝ) (hα : -1 < α) : ∃ E : ℝ[X] →ₗ[ℝ] ℝ,
    (∀ q : ℝ[X], E (X * derivative q + C (α + 1) * q - X * q) = 0) ∧ 0 < E 1 := by
  refine ⟨Polynomial.lsum fun m => (Real.Gamma (m + α + 1)) • LinearMap.id, ?_, ?_⟩
  · intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      have : X * derivative (p + q) + C (α + 1) * (p + q) - X * (p + q)
        = (X * derivative p + C (α + 1) * p - X * p) + (X * derivative q + C (α + 1) * q - X * q) := by
        rw [derivative_add]; ring
      rw [this, map_add, hp, hq, add_zero]
    | monomial m a =>
      have e1 : X * derivative (monomial m a) + C (α + 1) * monomial m a - X * monomial m a
          = monomial m ((m + α + 1) * a) - monomial (m + 1) a := by
        have : X * derivative (monomial m a) = monomial m ((m:ℝ) * a) := by
          cases m with
          | zero => simp
          | succ j => rw [derivative_monomial, X_mul_monomial]; simp [mul_comm]
        have h2 : (m:ℝ) * a + (α + 1) * a = (m + α + 1) * a := by ring
        rw [this, C_mul_monomial, X_mul_monomial, ← map_add, h2]
      have hg : Real.Gamma (((m + 1 : ℕ):ℝ) + α + 1) = (m + α + 1) * Real.Gamma (m + α + 1) := by
        have hm : (m:ℝ) + α + 1 ≠ 0 := by have : (0:ℝ) ≤ m := by positivity
                                          linarith
        rw [← Real.Gamma_add_one hm]; congr 1; push_cast; ring
      rw [e1, map_sub, Polynomial.lsum_apply, Polynomial.lsum_apply, sum_monomial_index _ _ (by simp), sum_monomial_index _ _ (by simp)]
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, hg]; ring
  · rw [Polynomial.lsum_apply, ← C_1, sum_C_index (by simp)]
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]
    apply Real.Gamma_pos_of_pos; push_cast; linarith

/-- heat dissipation 2 n, stress dissipation 4n(n-1) - (4/d)(n(n+d-2) - l(l+d-2)): twice heat <= stress for every collision law w >= 0 -/
theorem heat_le_stress {ι : Type*} (s : Finset ι) (d : ℕ) (hd : 2 ≤ d) (l n : ι → ℕ) (hl : ∀ i, 2 ≤ l i) (hn : ∀ i, l i ≤ n i)
    (w F : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hF : ∀ i, 0 ≤ F i) :
    2 * ∑ i ∈ s, w i * (2 * n i) * F i
      ≤ ∑ i ∈ s, w i * (4 * n i * (n i - 1) - 4 / d * (n i * (n i + d - 2) - l i * (l i + d - 2))) * F i := by
  rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i _
  have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h := bracket_nonneg d (n i) (l i) hd (hl i) (hn i)
  have e : (4 * (n i:ℝ) * (n i - 1) - 4 / d * (n i * (n i + d - 2) - l i * (l i + d - 2))) - 4 * n i
      = 4 / d * (((d:ℝ) - 1) * n i ^ 2 - (3 * d - 2) * n i + l i * (l i + d - 2)) := by field_simp; ring
  have h2 : 0 ≤ (4 * (n i:ℝ) * (n i - 1) - 4 / d * (n i * (n i + d - 2) - l i * (l i + d - 2))) - 4 * n i := by rw [e]; positivity
  nlinarith [mul_nonneg (mul_nonneg (hw i) (hF i)) h2]

/-- the direction of the variational principle: every upper bound M of the heat supremum gives (4/9) M for the stress supremum (d = 3) -/
theorem sup_transfer {V W : Type*} (DA fA : V → ℝ) (DB fB : W → ℝ) (T : W → V)
    (h1 : ∀ b, DA (T b) ≤ 9 / 4 * DB b) (h2 : ∀ b, fA (T b) = 9 / 4 * fB b) (M : ℝ)
    (hM : ∀ v, 2 * fA v - DA v ≤ M) (b : W) : 2 * fB b - DB b ≤ 4 / 9 * M := by
  have := hM (T b); rw [h2] at this; linarith [h1 b]

/-- hypothesis matters: without l >= 2 (unlike atoms, odd harmonics) the bracket is negative -/
theorem control_l_one : (2 * (3:ℝ) ^ 2 - 7 * 3 + 1 * (1 + 1)) < 0 := by norm_num
end PrandtlBound
#print axioms PrandtlBound.bracket_eq_zero
#print axioms PrandtlBound.laplacian_norm
#print axioms PrandtlBound.weight_exists
#print axioms PrandtlBound.heat_le_stress
#print axioms PrandtlBound.sup_transfer
