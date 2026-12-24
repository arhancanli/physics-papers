/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.TimeIntegral

/-!
# Operators at imaginary times: bounds that do not depend on the volume

`QO θ F c`: `F = ∑ t_j`, `t_j` belongs to the points `Z_j` (even or odd), `∑ ‖t_j‖ e^{θ |Z_j|} ≤ c`.
`euler`: the step `F ↦ F + ε [H, F]` maps `QO (θ + 2νε) F c` to `QO θ · c` with the SAME `c`: the factor `1 + 2νε|Z|` of the step is paid by the weight.
`time_bound`: `‖e^{tH} F e^{-tH}‖ ≤ c` if `QO (2νt) F c`, `ν` the size of the terms of `H` at one point.  This replaces the commutator series in Lemma `local`
of the paper.
-/

open Matrix Finset Filter Topology
open scoped ComplexConjugate Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

/-- `(1 + tX/N)^N → e^{tX}`. -/
theorem euler_lim {𝔸 : Type} [NormedRing 𝔸] [NormOneClass 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (X : 𝔸) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun N : ℕ => (1 + ((t / ((N : ℝ) + 1) : ℝ) : ℂ) • X) ^ (N + 1)) atTop (𝓝 (NormedSpace.exp ((t : ℂ) • X))) := by
  have h1 : HasDerivAt (fun δ : ℝ => 1 + (δ : ℂ) • X) X 0 := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).smul_const X).const_add 1
    simpa using h
  have h := GD.chernoff (𝔸 := 𝔸) (f := fun δ : ℝ => 1 + (δ : ℂ) • X) (by simp) h1 (dl_pos ht) (dl_lim (ℓ := t)) (a := fun N => N + 1) (s := t)
    (tendsto_const_nhds.congr fun N => by push_cast; exact (dl_mul ht N).symm)
  rwa [show t • X = (t : ℂ) • X from (Complex.coe_smul t X).symm] at h

section euconj
variable {m : Type} [Fintype m] [DecidableEq m] [Nonempty m]
theorem euler_conj (Y F : Matrix m m ℂ) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun N : ℕ => (fun G : Matrix m m ℂ => G + ((t / ((N : ℝ) + 1) : ℝ) : ℂ) • ad Y G)^[N + 1] F) atTop (𝓝 (At Y t F)) := by
  have h1 := euler_lim (𝔸 := EndM m) (Lm Y + Rm (-Y)) t ht
  have h2 := ((ContinuousLinearMap.apply ℂ (Matrix m m ℂ) F).continuous.tendsto _).comp h1
  have e1 : (ContinuousLinearMap.apply ℂ (Matrix m m ℂ) F) (NormedSpace.exp ((t : ℂ) • (Lm Y + Rm (-Y)))) = At Y t F := by
    have h3 : (t : ℂ) • (Lm Y + Rm (-Y)) = Lm ((t : ℂ) • Y) + Rm (-((t : ℂ) • Y)) := ContinuousLinearMap.ext fun G => by
      show (t : ℂ) • (Y * G + G * -Y) = (t : ℂ) • Y * G + G * -((t : ℂ) • Y)
      rw [smul_add, smul_mul_assoc, mul_neg, mul_neg, mul_smul_comm, smul_neg]
    show NormedSpace.exp ((t : ℂ) • (Lm Y + Rm (-Y))) F = _
    rw [h3, exp_addM]
    show NormedSpace.exp (Lm _) (NormedSpace.exp (Rm _) F) = _
    rw [expR, expL, ← mul_assoc]; unfold At ee; rw [Complex.ofReal_neg, neg_smul]
  rw [e1] at h2
  refine h2.congr fun N => ?_
  show ((1 + ((t / ((N : ℝ) + 1) : ℝ) : ℂ) • (Lm Y + Rm (-Y))) ^ (N + 1)) F = _
  have h4 : ∀ (c : ℂ) (k : ℕ), ((1 + c • (Lm Y + Rm (-Y))) ^ k) F = (fun G : Matrix m m ℂ => G + c • ad Y G)^[k] F := fun c k => by
    induction k with
    | zero => rw [pow_zero]; rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih, pow_succ']
      set G := ((1 + c • (Lm Y + Rm (-Y))) ^ k) F
      show G + c • (Y * G + G * -Y) = G + c • ad Y G
      unfold ad; rw [mul_neg, sub_eq_add_neg]
  exact h4 _ _
end euconj

section offpts
variable {Λ A : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A] [LinearOrder A]

/-- `F` belongs to the points `Z`, even or odd: it commutes with every EVEN operator of other points. -/
def LocO (Z : Finset Λ) (F : Mat (Λ ×ₗ A)) : Prop := ∀ (Z' : Finset Λ) (G : Mat (Λ ×ₗ A)), Disjoint Z Z' → Loc Z' G → Commute F G

theorem Loc.toO {Z : Finset Λ} {F : Mat (Λ ×ₗ A)} (h : Loc Z F) : LocO Z F := fun _ _ hd hG => Loc_comm hd h hG
theorem LocO.mono {Z Z' : Finset Λ} {F : Mat (Λ ×ₗ A)} (h : LocO Z F) (hZ : Z ⊆ Z') : LocO Z' F := fun W G hd hG => h W G (disjoint_of_subset_left hZ hd) hG
theorem LocO.mul {Z : Finset Λ} {F F' : Mat (Λ ×ₗ A)} (h : LocO Z F) (h' : LocO Z F') : LocO Z (F * F') := fun W G hd hG => (h W G hd hG).mul_left (h' W G hd hG)
theorem LocO.sub {Z : Finset Λ} {F F' : Mat (Λ ×ₗ A)} (h : LocO Z F) (h' : LocO Z F') : LocO Z (F - F') := fun W G hd hG => (h W G hd hG).sub_left (h' W G hd hG)
theorem LocO.smul {Z : Finset Λ} {F : Mat (Λ ×ₗ A)} (c : ℂ) (h : LocO Z F) : LocO Z (c • F) := fun W G hd hG => (h W G hd hG).smul_left c
theorem LocO.sum {ι : Type} (s : Finset ι) {Z : Finset Λ} {F : ι → Mat (Λ ×ₗ A)} (h : ∀ i, LocO Z (F i)) : LocO Z (∑ i ∈ s, F i) := fun W G hd hG =>
  Commute.sum_left _ _ _ fun i _ => h i W G hd hG
theorem LocO_zero (Z : Finset Λ) : LocO Z (0 : Mat (Λ ×ₗ A)) := fun _ G _ _ => Commute.zero_left G
theorem LocO_a (x : Λ) (α : A) : LocO {x} (a (toLex (x, α)) : Mat (Λ ×ₗ A)) := fun _ _ hd hG => (Loc_letter hG (disjoint_singleton_left.1 hd) α).1.symm

/-- See the header. -/
def QO (θ : ℝ) (F : Mat (Λ ×ₗ A)) (c : ℝ) : Prop := ∃ (κ : Type) (_ : Fintype κ) (Z : κ → Finset Λ) (t : κ → Mat (Λ ×ₗ A)), (∀ j, LocO (Z j) (t j)) ∧ F = ∑ j, t j ∧
  ∑ j, ‖t j‖ * Real.exp (θ * (Z j).card) ≤ c

theorem QO_norm {F : Mat (Λ ×ₗ A)} {c θ : ℝ} (hθ : 0 ≤ θ) (h : QO θ F c) : ‖F‖ ≤ c := by
  obtain ⟨κ, i1, Z, t, h1, h2, h3⟩ := h
  rw [h2]
  exact ((norm_sum_le _ _).trans (sum_le_sum fun j _ => le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity)))).trans h3
theorem QO_one {F : Mat (Λ ×ₗ A)} {Z : Finset Λ} (h : LocO Z F) (θ : ℝ) : QO θ F (‖F‖ * Real.exp (θ * Z.card)) :=
  ⟨Unit, inferInstance, fun _ => Z, fun _ => F, fun _ => h, by simp, by simp⟩

variable {ι : Type} [Fintype ι] {Y : ι → Finset Λ} {y : ι → Mat (Λ ×ₗ A)} (hy : ∀ i, Loc (Y i) (y i)) {ν Θ : ℝ} (hν0 : 0 ≤ ν)
  (hν : ∀ z, ∑ i, (if z ∈ Y i then ‖y i‖ * Real.exp (Θ * (((Y i).card : ℝ) - 1)) else 0) ≤ ν)
include hy hν0 hν

/-- **One Euler step.** -/
theorem euler {θ ε : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Θ) (hε : 0 ≤ ε) {F : Mat (Λ ×ₗ A)} {c : ℝ} (h : QO (θ + 2 * ν * ε) F c) : QO θ (F + (ε : ℂ) • ad (∑ i, y i) F) c := by
  classical
  obtain ⟨κ, i1, Z, t, k1, k2, k3⟩ := h
  let T : κ × ι → Mat (Λ ×ₗ A) := fun p => if Disjoint (Z p.1) (Y p.2) then 0 else (ε : ℂ) • (y p.2 * t p.1 - t p.1 * y p.2)
  refine ⟨κ ⊕ κ × ι, inferInstance, Sum.elim Z fun p => Z p.1 ∪ Y p.2, Sum.elim t T, ?_, ?_, ?_⟩
  · rintro (j | p)
    · exact k1 j
    · show LocO (Z p.1 ∪ Y p.2) (if _ then _ else _)
      split_ifs
      · exact LocO_zero _
      · exact ((((hy p.2).toO.mono subset_union_right).mul ((k1 p.1).mono subset_union_left)).sub (((k1 p.1).mono subset_union_left).mul ((hy p.2).toO.mono subset_union_right))).smul _
  · rw [Fintype.sum_sum_type]
    show F + _ = ∑ j, t j + ∑ p, T p
    rw [← k2, Fintype.sum_prod_type]; congr 1
    unfold ad
    rw [k2, sum_mul_sum, sum_mul_sum, sum_comm, ← sum_sub_distrib, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_sub_distrib, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    show _ = if _ then _ else _
    split_ifs with hd
    · rw [(k1 j _ _ hd (hy i)).eq, sub_self, smul_zero]
    · rfl
  · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    show ∑ j, ‖t j‖ * Real.exp (θ * (Z j).card) + ∑ j, ∑ i, ‖T (j, i)‖ * Real.exp (θ * ((Z j ∪ Y i).card : ℝ)) ≤ c
    rw [← sum_add_distrib]
    refine (sum_le_sum fun j _ => ?_).trans k3
    have nn : ∀ i, ∀ z ∈ Z j, 0 ≤ if z ∈ Y i then ‖y i‖ * Real.exp (Θ * (((Y i).card : ℝ) - 1)) else 0 := fun i z _ => by
      split_ifs; exacts [mul_nonneg (norm_nonneg _) (Real.exp_pos _).le, le_refl _]
    have s1 : ∀ i, ‖T (j, i)‖ * Real.exp (θ * ((Z j ∪ Y i).card : ℝ))
        ≤ 2 * ε * ‖t j‖ * Real.exp (θ * (Z j).card) * ∑ z ∈ Z j, if z ∈ Y i then ‖y i‖ * Real.exp (Θ * (((Y i).card : ℝ) - 1)) else 0 := fun i => by
      by_cases hd : Disjoint (Z j) (Y i)
      · have : T (j, i) = 0 := if_pos hd
        rw [this, norm_zero, zero_mul]
        exact mul_nonneg (by positivity) (sum_nonneg (nn i))
      · have e1 : T (j, i) = (ε : ℂ) • (y i * t j - t j * y i) := if_neg hd
        obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 hd
        have e2 : ‖y i‖ * Real.exp (Θ * (((Y i).card : ℝ) - 1)) ≤ ∑ z ∈ Z j, if z ∈ Y i then ‖y i‖ * Real.exp (Θ * (((Y i).card : ℝ) - 1)) else 0 := by
          have := single_le_sum (nn i) hz
          rwa [if_pos hz'] at this
        have e3 : ‖T (j, i)‖ ≤ 2 * ε * ‖t j‖ * ‖y i‖ := by
          rw [e1, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
          have : ‖y i * t j - t j * y i‖ ≤ 2 * (‖t j‖ * ‖y i‖) := by
            calc _ ≤ ‖y i * t j‖ + ‖t j * y i‖ := norm_sub_le _ _
              _ ≤ ‖y i‖ * ‖t j‖ + ‖t j‖ * ‖y i‖ := add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
              _ = _ := by ring
          calc _ ≤ ε * (2 * (‖t j‖ * ‖y i‖)) := mul_le_mul_of_nonneg_left this hε
            _ = _ := by ring
        have c1 : ((Z j ∪ Y i).card : ℝ) ≤ (Z j).card + ((Y i).card - 1) := by
          have a1 := card_union_add_card_inter (Z j) (Y i)
          have a2 : 1 ≤ (Z j ∩ Y i).card := card_pos.2 ⟨z, mem_inter.2 ⟨hz, hz'⟩⟩
          have a3 : ((Z j ∪ Y i).card : ℝ) + (Z j ∩ Y i).card = (Z j).card + (Y i).card := by exact_mod_cast a1
          have a4 : (1 : ℝ) ≤ (Z j ∩ Y i).card := by exact_mod_cast a2
          linarith
        have c2 : (0 : ℝ) ≤ (Y i).card - 1 := by
          have : 1 ≤ (Y i).card := card_pos.2 ⟨z, hz'⟩
          have : (1 : ℝ) ≤ (Y i).card := by exact_mod_cast this
          linarith
        have e4 : Real.exp (θ * ((Z j ∪ Y i).card : ℝ)) ≤ Real.exp (θ * (Z j).card) * Real.exp (Θ * (((Y i).card : ℝ) - 1)) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
          have h4 := mul_le_mul_of_nonneg_left c1 h0
          have h5 := mul_le_mul_of_nonneg_right h1 c2
          linarith
        calc _ ≤ (2 * ε * ‖t j‖ * ‖y i‖) * (Real.exp (θ * (Z j).card) * Real.exp (Θ * (((Y i).card : ℝ) - 1))) := mul_le_mul e3 e4 (Real.exp_pos _).le (by positivity)
          _ = 2 * ε * ‖t j‖ * Real.exp (θ * (Z j).card) * (‖y i‖ * Real.exp (Θ * (((Y i).card : ℝ) - 1))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left e2 (by positivity)
    have s2 : ∑ i, ∑ z ∈ Z j, (if z ∈ Y i then ‖y i‖ * Real.exp (Θ * (((Y i).card : ℝ) - 1)) else 0) ≤ (Z j).card * ν := by
      rw [sum_comm]
      calc _ ≤ ∑ _z ∈ Z j, ν := sum_le_sum fun z _ => hν z
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    calc _ ≤ ‖t j‖ * Real.exp (θ * (Z j).card) + 2 * ε * ‖t j‖ * Real.exp (θ * (Z j).card) * ((Z j).card * ν) := by
          refine add_le_add (le_refl _) ((sum_le_sum fun i _ => s1 i).trans ?_)
          rw [← mul_sum]; exact mul_le_mul_of_nonneg_left s2 (by positivity)
      _ = ‖t j‖ * (Real.exp (θ * (Z j).card) * (2 * ν * ε * (Z j).card + 1)) := by ring
      _ ≤ ‖t j‖ * (Real.exp (θ * (Z j).card) * Real.exp (2 * ν * ε * (Z j).card)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le) (norm_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- **Norms at imaginary times, uniform in the volume.** -/
theorem time_bound {t : ℝ} (ht : 0 < t) (h2 : 2 * ν * t ≤ Θ) {F : Mat (Λ ×ₗ A)} {c : ℝ} (h : QO (2 * ν * t) F c) : ‖At (∑ i, y i) t F‖ ≤ c := by
  refine le_of_tendsto (euler_conj (∑ i, y i) F t ht).norm (Eventually.of_forall fun N => ?_)
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set ε := t / ((N : ℝ) + 1) with hε
  have hε0 : 0 < ε := div_pos ht hN
  have hεN : ((N : ℝ) + 1) * ε = t := dl_mul ht N
  have key : ∀ k : ℕ, k ≤ N + 1 → QO (2 * ν * (((N : ℝ) + 1 - k) * ε)) ((fun G : Mat (Λ ×ₗ A) => G + (ε : ℂ) • ad (∑ i, y i) G)^[k] F) c := fun k => by
    induction k with
    | zero => intro _; rw [Nat.cast_zero, sub_zero, hεN]; exact h
    | succ k ih =>
      intro hk
      have hk' : (k : ℝ) + 1 ≤ N + 1 := by exact_mod_cast hk
      rw [Function.iterate_succ_apply']
      have h3 : 0 ≤ ((N : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) * ε := mul_nonneg (by push_cast; linarith) hε0.le
      refine euler hy hν0 hν (mul_nonneg (by linarith) h3) ?_ hε0.le ?_
      · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) h2
        calc ((N : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) * ε ≤ ((N : ℝ) + 1) * ε := mul_le_mul_of_nonneg_right (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hε0.le
          _ = t := hεN
      · have h4 := ih (by omega)
        have e : 2 * ν * (((N : ℝ) + 1 - ((k + 1 : ℕ) : ℝ)) * ε) + 2 * ν * ε = 2 * ν * (((N : ℝ) + 1 - k) * ε) := by push_cast; ring
        rw [e]; exact h4
  have h5 := key (N + 1) (le_refl _)
  have e : 2 * ν * (((N : ℝ) + 1 - ((N + 1 : ℕ) : ℝ)) * ε) = 0 := by push_cast; ring
  rw [e] at h5
  exact QO_norm (le_refl _) h5
end offpts
end EF
