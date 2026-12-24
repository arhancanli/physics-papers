/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.LocalOperators

/-!
# Conjugation of local operators with the exponential of an extensive sum

`conj_bound`: `Y = ∑ y_i` local at `Z_i`, every point is reached by a sum `≤ ν` with `4 e ν ≤ 1`; `F = ∑ t_j` with `∑ ‖t_j‖ exp |Z_j| ≤ c`.
Then `‖e^Y F e^{-Y}‖ ≤ 2 c`, whatever the volume (paper, Section 5, proof of Lemma 5.2 (e)).
-/

open Matrix Finset
open scoped ComplexConjugate Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section series
variable {m : Type} [Fintype m] [DecidableEq m]
def ad (Y F : Matrix m m ℂ) : Matrix m m ℂ := Y * F - F * Y

abbrev EndM (m : Type) [Fintype m] [DecidableEq m] : Type := Matrix m m ℂ →L[ℂ] Matrix m m ℂ

def Lm (Y : Matrix m m ℂ) : EndM m := ContinuousLinearMap.mul ℂ (Matrix m m ℂ) Y
def Rm (Y : Matrix m m ℂ) : EndM m := (ContinuousLinearMap.mul ℂ (Matrix m m ℂ)).flip Y
theorem Lm_ap (Y G : Matrix m m ℂ) : Lm Y G = Y * G := rfl
theorem Rm_ap (Y G : Matrix m m ℂ) : Rm Y G = G * Y := rfl

theorem evM (T : EndM m) (G : Matrix m m ℂ) : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (T ^ n) G) (NormedSpace.exp T G) :=
  (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T).mapL (ContinuousLinearMap.apply ℂ (Matrix m m ℂ) G)

theorem expL (Y G : Matrix m m ℂ) : NormedSpace.exp (Lm Y) G = NormedSpace.exp Y * G := by
  refine (evM (Lm Y) G).unique ?_
  have h := (hasSum_exp Y).mul_right G
  refine h.congr_fun fun n => ?_
  have : ∀ n : ℕ, (Lm Y ^ n) G = Y ^ n * G := fun n => by
    induction n with
    | zero => rw [pow_zero, pow_zero, one_mul]; rfl
    | succ n ih => rw [pow_succ', pow_succ', mul_assoc, ← ih]; rfl
  rw [this, smul_mul_assoc]

theorem expR (Y G : Matrix m m ℂ) : NormedSpace.exp (Rm Y) G = G * NormedSpace.exp Y := by
  refine (evM (Rm Y) G).unique ?_
  have h := (hasSum_exp Y).mul_left G
  refine h.congr_fun fun n => ?_
  have : ∀ n : ℕ, (Rm Y ^ n) G = G * Y ^ n := fun n => by
    induction n with
    | zero => rw [pow_zero, pow_zero, mul_one]; rfl
    | succ n ih => rw [pow_succ', pow_succ, ← mul_assoc, ← ih]; rfl
  rw [this, mul_smul_comm]

theorem exp_addC {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] {x y : 𝔸} (h : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y := by
  letI : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  exact NormedSpace.exp_add_of_commute h

theorem comm_LR (Y Y' : Matrix m m ℂ) : Commute (Lm Y) (Rm Y') := ContinuousLinearMap.ext fun G => by
  show Y * (G * Y') = Y * G * Y'
  exact (mul_assoc _ _ _).symm

theorem exp_addM (Y Y' : Matrix m m ℂ) : NormedSpace.exp (Lm Y + Rm Y') = NormedSpace.exp (Lm Y) * NormedSpace.exp (Rm Y') := by
  first
    | exact exp_addC (𝔸 := EndM m) (comm_LR Y Y')
    | convert exp_addC (𝔸 := EndM m) (comm_LR Y Y')
    | simpa using exp_addC (𝔸 := EndM m) (comm_LR Y Y')

theorem ad_pow (Y F : Matrix m m ℂ) (n : ℕ) : ((Lm Y + Rm (-Y)) ^ n) F = (ad Y)^[n] F := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, pow_succ']
    show Y * ((Lm Y + Rm (-Y)) ^ n) F + ((Lm Y + Rm (-Y)) ^ n) F * -Y = ad Y (((Lm Y + Rm (-Y)) ^ n) F)
    unfold ad; rw [mul_neg, sub_eq_add_neg]

theorem conj_series (Y F : Matrix m m ℂ) : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (ad Y)^[n] F) (NormedSpace.exp Y * F * NormedSpace.exp (-Y)) := by
  have h := evM (Lm Y + Rm (-Y)) F
  have e1 : NormedSpace.exp (Lm Y + Rm (-Y)) F = NormedSpace.exp Y * F * NormedSpace.exp (-Y) := by
    rw [exp_addM]
    show NormedSpace.exp (Lm Y) (NormedSpace.exp (Rm (-Y)) F) = _
    rw [expR, expL, mul_assoc]
  rw [e1] at h
  refine h.congr_fun fun n => ?_
  rw [ad_pow]
end series

variable {Λ A : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A] [LinearOrder A]

/-- `F` is a sum of local terms with the weights `exp (θ |Z|)`. -/
def QF (θ : ℝ) (F : Mat (Λ ×ₗ A)) (c : ℝ) : Prop := ∃ (κ : Type) (_ : Fintype κ) (Z : κ → Finset Λ) (t : κ → Mat (Λ ×ₗ A)), (∀ j, Loc (Z j) (t j)) ∧ F = ∑ j, t j ∧
  ∑ j, ‖t j‖ * Real.exp (θ * (Z j).card) ≤ c

theorem QF_norm {θ : ℝ} (hθ : 0 ≤ θ) {F : Mat (Λ ×ₗ A)} {c : ℝ} (h : QF θ F c) : ‖F‖ ≤ c := by
  obtain ⟨κ, i1, Z, t, h1, h2, h3⟩ := h
  rw [h2]
  exact ((norm_sum_le _ _).trans (sum_le_sum fun j _ => le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity)))).trans h3

variable {ι : Type} [Fintype ι] {Z : ι → Finset Λ} {y : ι → Mat (Λ ×ₗ A)} (hy : ∀ i, Loc (Z i) (y i)) {ν : ℝ}
  (hν : ∀ z, ∑ i, (if z ∈ Z i then ‖y i‖ * ex (Z i) else 0) ≤ ν)
include hy hν

theorem QF_ad (hν0 : 0 ≤ ν) {θ θ' : ℝ} (h0 : 0 ≤ θ') (h1 : θ' < θ) (h2 : θ ≤ 1) {F : Mat (Λ ×ₗ A)} {c : ℝ} (h : QF θ F c) : QF θ' (ad (∑ i, y i) F) (2 * ν / (θ - θ') * c) := by
  classical
  obtain ⟨κ, i1, Y, t, k1, k2, k3⟩ := h
  have hθ : 0 < θ - θ' := sub_pos.2 h1
  let T : κ × ι → Mat (Λ ×ₗ A) := fun p => if Disjoint (Y p.1) (Z p.2) then 0 else y p.2 * t p.1 - t p.1 * y p.2
  refine ⟨κ × ι, inferInstance, fun p => Y p.1 ∪ Z p.2, T, fun p => ?_, ?_, ?_⟩
  · show Loc _ (if _ then _ else _)
    split_ifs
    · have := (Loc.one (A := A) (Y p.1 ∪ Z p.2)).sub (Loc.one _); rwa [sub_self] at this
    · exact (((hy p.2).mono subset_union_right).mul ((k1 p.1).mono subset_union_left)).sub (((k1 p.1).mono subset_union_left).mul ((hy p.2).mono subset_union_right))
  · unfold ad
    rw [Fintype.sum_prod_type, k2, sum_mul_sum, sum_mul_sum, sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    show _ = if _ then _ else _
    split_ifs with hd
    · rw [(Loc_comm hd (k1 j) (hy i)).eq, sub_self]
    · rfl
  · rw [Fintype.sum_prod_type]
    have key : ∀ j, ∑ i, ‖T (j, i)‖ * Real.exp (θ' * ((Y j ∪ Z i).card : ℝ)) ≤ 2 * ν / (θ - θ') * (‖t j‖ * Real.exp (θ * (Y j).card)) := fun j => by
      have s1 : ∀ i, ‖T (j, i)‖ * Real.exp (θ' * ((Y j ∪ Z i).card : ℝ)) ≤ 2 * ‖t j‖ * Real.exp (θ' * (Y j).card) * ∑ z ∈ Y j, if z ∈ Z i then ‖y i‖ * ex (Z i) else 0 := fun i => by
        have nn : ∀ z ∈ Y j, 0 ≤ if z ∈ Z i then ‖y i‖ * ex (Z i) else 0 := fun z _ => by
          split_ifs; exacts [mul_nonneg (norm_nonneg _) (Real.exp_pos _).le, le_refl _]
        by_cases hd : Disjoint (Y j) (Z i)
        · have : T (j, i) = 0 := if_pos hd
          rw [this, norm_zero, zero_mul]
          exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (Real.exp_pos _).le) (sum_nonneg nn)
        · have e1 : T (j, i) = y i * t j - t j * y i := if_neg hd
          obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 hd
          have e2 : ‖y i‖ * ex (Z i) ≤ ∑ z ∈ Y j, if z ∈ Z i then ‖y i‖ * ex (Z i) else 0 := by
            have := single_le_sum nn hz
            rwa [if_pos hz'] at this
          have e3 : ‖T (j, i)‖ ≤ 2 * ‖t j‖ * ‖y i‖ := by
            rw [e1]
            calc _ ≤ ‖y i * t j‖ + ‖t j * y i‖ := norm_sub_le _ _
              _ ≤ ‖y i‖ * ‖t j‖ + ‖t j‖ * ‖y i‖ := add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
              _ = _ := by ring
          have e4 : Real.exp (θ' * ((Y j ∪ Z i).card : ℝ)) ≤ Real.exp (θ' * (Y j).card) * ex (Z i) := by
            unfold ex; rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
            have h3 : ((Y j ∪ Z i).card : ℝ) ≤ (Y j).card + (Z i).card := by exact_mod_cast card_union_le _ _
            have h4 := mul_le_mul_of_nonneg_left h3 h0
            have h5 : θ' * ((Z i).card : ℝ) ≤ 1 * (Z i).card := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
            linarith
          calc _ ≤ (2 * ‖t j‖ * ‖y i‖) * (Real.exp (θ' * (Y j).card) * ex (Z i)) :=
                mul_le_mul e3 e4 (Real.exp_pos _).le (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (norm_nonneg _))
            _ = 2 * ‖t j‖ * Real.exp (θ' * (Y j).card) * (‖y i‖ * ex (Z i)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left e2 (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (Real.exp_pos _).le)
      have s2 : ∑ i, ∑ z ∈ Y j, (if z ∈ Z i then ‖y i‖ * ex (Z i) else 0) ≤ (Y j).card * ν := by
        rw [sum_comm]
        calc _ ≤ ∑ _z ∈ Y j, ν := sum_le_sum fun z _ => hν z
          _ = _ := by rw [sum_const, nsmul_eq_mul]
      have s3 : ((Y j).card : ℝ) * Real.exp (θ' * (Y j).card) ≤ Real.exp (θ * (Y j).card) / (θ - θ') := by
        rw [le_div_iff₀ hθ]
        have h3 : (θ - θ') * (Y j).card ≤ Real.exp ((θ - θ') * (Y j).card) := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
        calc _ = ((θ - θ') * (Y j).card) * Real.exp (θ' * (Y j).card) := by ring
          _ ≤ Real.exp ((θ - θ') * (Y j).card) * Real.exp (θ' * (Y j).card) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
      calc _ ≤ ∑ i, 2 * ‖t j‖ * Real.exp (θ' * (Y j).card) * ∑ z ∈ Y j, (if z ∈ Z i then ‖y i‖ * ex (Z i) else 0) := sum_le_sum fun i _ => s1 i
        _ ≤ 2 * ‖t j‖ * Real.exp (θ' * (Y j).card) * ((Y j).card * ν) := by
            rw [← mul_sum]; exact mul_le_mul_of_nonneg_left s2 (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (Real.exp_pos _).le)
        _ = 2 * ‖t j‖ * ν * (((Y j).card : ℝ) * Real.exp (θ' * (Y j).card)) := by ring
        _ ≤ 2 * ‖t j‖ * ν * (Real.exp (θ * (Y j).card) / (θ - θ')) := mul_le_mul_of_nonneg_left s3 (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) hν0)
        _ = _ := by ring
    calc _ ≤ ∑ j, 2 * ν / (θ - θ') * (‖t j‖ * Real.exp (θ * (Y j).card)) := sum_le_sum fun j _ => key j
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left k3 (div_nonneg (mul_nonneg zero_le_two hν0) hθ.le)

/-- **Conjugation costs a factor 2, whatever the volume.** -/
theorem conj_bound (hν0 : 0 ≤ ν) (hν1 : 4 * Real.exp 1 * ν ≤ 1) {F : Mat (Λ ×ₗ A)} {c : ℝ} (h : QF 1 F c) :
    ‖NormedSpace.exp (∑ i, y i) * F * NormedSpace.exp (-∑ i, y i)‖ ≤ 2 * c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (QF_norm zero_le_one h)
  have key : ∀ n : ℕ, 0 < n → ∀ k : ℕ, k ≤ n → QF (1 - k / n) ((ad (∑ i, y i))^[k] F) ((2 * ν * n) ^ k * c) := fun n hn k => by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    induction k with
    | zero => intro _; simpa using h
    | succ k ih =>
      intro hk
      have hk' : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
      have h1 := QF_ad hy hν hν0 (θ' := 1 - ((k + 1 : ℕ) : ℝ) / n) (sub_nonneg.2 ((div_le_one hn').2 hk'))
        (sub_lt_sub_left (div_lt_div_of_pos_right (by push_cast; linarith) hn') _) (sub_le_self _ (by positivity)) (ih (Nat.le_of_succ_le hk))
      rw [Function.iterate_succ_apply']
      have e1 : 2 * ν / (1 - (k : ℝ) / n - (1 - ((k + 1 : ℕ) : ℝ) / n)) * ((2 * ν * n) ^ k * c) = (2 * ν * n) ^ (k + 1) * c := by
        have : 1 - (k : ℝ) / n - (1 - ((k + 1 : ℕ) : ℝ) / n) = 1 / n := by push_cast; field_simp; ring
        rw [this, pow_succ, div_div_eq_mul_div, div_one]; ring
      rwa [e1] at h1
  have bound : ∀ n : ℕ, ‖((n.factorial : ℂ)⁻¹) • (ad (∑ i, y i))^[n] F‖ ≤ (1 / 2 : ℝ) ^ n * c := fun n => by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simpa using QF_norm zero_le_one h
    · have hn' : (0 : ℝ) < n := by exact_mod_cast h0
      have h1 := QF_norm (sub_nonneg.2 (div_self_le_one _)) (key n h0 n (le_refl _))
      have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
      have h2 : ((n : ℝ)) ^ n / n.factorial ≤ Real.exp 1 ^ n := by
        rw [← Real.exp_nat_mul, mul_one]; exact Real.pow_div_factorial_le_exp _ hn'.le n
      rw [norm_smul, norm_inv, Complex.norm_natCast]
      calc _ ≤ (n.factorial : ℝ)⁻¹ * ((2 * ν * n) ^ n * c) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hf.le)
        _ = (2 * ν) ^ n * ((n : ℝ) ^ n / n.factorial) * c := by rw [mul_pow]; field_simp
        _ ≤ (2 * ν) ^ n * Real.exp 1 ^ n * c := by gcongr
        _ = (2 * ν * Real.exp 1) ^ n * c := by rw [mul_pow (2 * ν)]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ n) hc
            linarith
  have hs := conj_series (∑ i, y i) F
  rw [← hs.tsum_eq]
  exact tsum_of_norm_bounded (hasSum_geometric_two.mul_right c) bound
end EF
