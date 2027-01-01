import PairOrder.Nodal.Modes
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# The product of `|cos p₁ - cos p₂|` over all momenta, and the number of momenta near the node lines
-/

open Finset Complex

namespace PairOrder.Nodal

/-- Products of nonnegative numbers are monotone. -/
theorem prod_mono_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ} (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have a0 := h0 a (mem_insert_self a s)
    have a1 := h1 a (mem_insert_self a s)
    exact mul_le_mul a1 (ih (fun i hi => h0 i (mem_insert_of_mem hi)) fun i hi => h1 i (mem_insert_of_mem hi))
      (prod_nonneg fun i hi => h0 i (mem_insert_of_mem hi)) (a0.trans a1)

/-- `∏ (x - ζ ^ j) = x ^ L - 1`. -/
theorem prod_roots {L : ℕ} (hL : 0 < L) (x : ℂ) :
    ∏ j : Fin L, (x - exp (2 * Real.pi * I / L) ^ (j : ℕ)) = x ^ L - 1 := by
  have h := Complex.isPrimitiveRoot_exp L hL.ne'
  set ζ := exp (2 * Real.pi * I / L) with hζ
  have h1 : (range L).image (fun j => ζ ^ j) = Polynomial.nthRootsFinset L (1 : ℂ) := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Polynomial.mem_nthRootsFinset hL, ← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
    · rw [h.card_nthRootsFinset, Finset.card_image_of_injOn, card_range]
      intro i hi j hj hij
      exact h.pow_inj (by simpa using hi) (by simpa using hj) hij
  have h2 := congrArg (Polynomial.eval x) (Polynomial.X_pow_sub_one_eq_prod hL h)
  rw [Polynomial.eval_prod, ← h1, Finset.prod_image] at h2
  · simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C] at h2
    rw [Fin.prod_univ_eq_prod_range (fun j => x - ζ ^ j), ← h2]
  · intro i hi j hj hij
    exact h.pow_inj (by simpa using hi) (by simpa using hj) hij

variable {L : ℕ}

theorem exp_mom₁ (hL : 0 < L) (q : Site L) : exp ((mom₁ q : ℝ) * I) = exp (2 * Real.pi * I / L) ^ (q.1 : ℕ) := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [← exp_nat_mul]; congr 1; simp only [mom₁]; push_cast; field_simp

/-- For a fixed second component the product of the phases over the first one is two. -/
theorem prod_ph (hL : 0 < L) (q₂ : Fin L) :
    ∏ q₁ : Fin L, ‖phA (q₁, q₂) - 1‖ = 2 ∧ ∏ q₁ : Fin L, ‖phB (q₁, q₂) - 1‖ = 2 := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have key : ∀ x : ℂ, x ^ L = -1 → ∏ j : Fin L, ‖x - exp (2 * Real.pi * I / L) ^ (j : ℕ)‖ = 2 := by
    intro x hx
    rw [← norm_prod, prod_roots hL, hx]; norm_num
  have p1 : exp (-(mom₂ ((q₂, q₂) : Site L) : ℝ) * I) ^ L = -1 := by
    rw [← exp_nat_mul, ← exp_pi_mul_I, exp_eq_exp_iff_exists_int]
    refine ⟨-(q₂ : ℕ) - 1, ?_⟩
    simp only [mom₂]; push_cast; field_simp; ring
  have p2 : exp ((mom₂ ((q₂, q₂) : Site L) : ℝ) * I) ^ L = -1 := by
    rw [← exp_nat_mul, ← exp_pi_mul_I, exp_eq_exp_iff_exists_int]
    refine ⟨(q₂ : ℕ), ?_⟩
    simp only [mom₂]; push_cast; field_simp; ring
  constructor
  · rw [← key _ p1]
    refine prod_congr rfl fun q₁ _ => ?_
    have e : phA (q₁, q₂) - 1 = -exp ((mom₂ ((q₂, q₂) : Site L) : ℝ) * I)
        * (exp (-(mom₂ ((q₂, q₂) : Site L) : ℝ) * I) - exp (2 * Real.pi * I / L) ^ (q₁ : ℕ)) := by
      have a : exp ((mom₂ ((q₂, q₂) : Site L) : ℝ) * I) * exp (-(mom₂ ((q₂, q₂) : Site L) : ℝ) * I) = 1 := by
        rw [← exp_add]; simp
      have b : phA (q₁, q₂) = exp ((mom₁ ((q₁, q₂) : Site L) : ℝ) * I) * exp ((mom₂ ((q₂, q₂) : Site L) : ℝ) * I) := by
        rw [phA, ← exp_add]; congr 1; push_cast; simp only [mom₂]; ring
      rw [b, exp_mom₁ hL]; linear_combination a
    rw [e, norm_mul, norm_neg, norm_exp_ofReal_mul_I, one_mul]
  · rw [← key _ p2]
    refine prod_congr rfl fun q₁ _ => ?_
    have e : phB (q₁, q₂) - 1 = -exp ((-mom₂ ((q₂, q₂) : Site L) : ℝ) * I)
        * (exp ((mom₂ ((q₂, q₂) : Site L) : ℝ) * I) - exp (2 * Real.pi * I / L) ^ (q₁ : ℕ)) := by
      have a : exp ((-mom₂ ((q₂, q₂) : Site L) : ℝ) * I) * exp ((mom₂ ((q₂, q₂) : Site L) : ℝ) * I) = 1 := by
        rw [← exp_add]; simp
      have b : phB (q₁, q₂) = exp ((mom₁ ((q₁, q₂) : Site L) : ℝ) * I) * exp ((-mom₂ ((q₂, q₂) : Site L) : ℝ) * I) := by
        rw [phB, ← exp_add]; congr 1; push_cast; simp only [mom₂]; ring
      rw [b, exp_mom₁ hL]; linear_combination a
    rw [e, norm_mul, norm_neg, norm_exp_ofReal_mul_I, one_mul]

/-- The distance from the node lines. -/
noncomputable def dist (q : Site L) : ℝ := |Real.cos (mom₁ q) - Real.cos (mom₂ q)|

theorem dist_le (q : Site L) : dist q ≤ 2 := by
  rw [dist, abs_le]
  constructor <;> linarith [Real.neg_one_le_cos (mom₁ q), Real.cos_le_one (mom₁ q), Real.neg_one_le_cos (mom₂ q),
    Real.cos_le_one (mom₂ q)]

/-- **The product formula.** -/
theorem prod_dist (hL : 0 < L) : 1 ≤ ∏ q : Site L, (2 * dist q) := by
  have e : ∏ q : Site L, (2 * dist q) = 2 ^ L * 2 ^ L := by
    have : ∀ q : Site L, 2 * dist q = ‖phA q - 1‖ * ‖phB q - 1‖ := fun q => (norm_ph_mul q).symm
    simp only [this]
    rw [prod_mul_distrib, Fintype.prod_prod_type_right, Fintype.prod_prod_type_right]
    simp only [(prod_ph hL _).1, (prod_ph hL _).2, prod_const, card_univ, Fintype.card_fin]
  rw [e]
  have : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
  nlinarith

/-- **Few momenta are close to the node lines**, for every size of the lattice. -/
theorem count_le (hL : 0 < L) {t : ℝ} (h0 : 0 < t) (h2 : t < 2) (S : Finset (Site L)) (hS : ∀ q ∈ S, dist q ≤ t) :
    (S.card : ℝ) ≤ Real.log 4 / Real.log (2 / t) * L ^ 2 := by
  have l0 : 0 < Real.log (2 / t) := Real.log_pos (by rw [lt_div_iff₀ h0]; linarith)
  have a : ∏ q : Site L, (2 * dist q) ≤ ∏ q : Site L, if q ∈ S then 4 * (t / 2) else 4 := by
    refine prod_mono_nonneg _ (fun q _ => by unfold dist; positivity) fun q _ => ?_
    split_ifs with h
    · linarith [hS q h]
    · linarith [dist_le q]
  have b : ∏ q : Site L, (if q ∈ S then 4 * (t / 2) else 4) = 4 ^ (L * L) * (t / 2) ^ S.card := by
    have : ∀ q : Site L, (if q ∈ S then 4 * (t / 2) else 4) = 4 * if q ∈ S then t / 2 else 1 := fun q => by split_ifs <;> ring
    simp only [this]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_prod, Fintype.card_fin, prod_ite_mem, univ_inter, prod_const]
  have d := (prod_dist hL).trans (a.trans_eq b)
  have f := Real.log_le_log one_pos d
  rw [Real.log_one, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    show t / 2 = (2 / t)⁻¹ by rw [inv_div], Real.log_inv] at f
  rw [div_mul_eq_mul_div, le_div_iff₀ l0]
  push_cast at f; nlinarith

end PairOrder.Nodal
