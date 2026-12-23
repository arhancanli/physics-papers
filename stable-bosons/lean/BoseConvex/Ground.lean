import Mathlib

/-! Real symmetric matrices with nonpositive off-diagonal entries: the lowest value of the quadratic form, a nonnegative ground state, and a
positive vector `φ` with `A φ ≥ l φ` for every `l` below the lowest value. -/

open Finset

namespace BoseConvex

variable {I : Type*} [Fintype I]

/-- The infimum of the quadratic form of `A` over the unit vectors. -/
noncomputable def low (A : Matrix I I ℝ) : ℝ :=
  ⨅ ψ : {ψ : I → ℝ // ∑ i, ψ i ^ 2 = 1}, ∑ i, ∑ j, ψ.1 i * A i j * ψ.1 j

lemma low_min [Nonempty I] (A : Matrix I I ℝ) :
    (∃ ψ : I → ℝ, ∑ i, ψ i ^ 2 = 1 ∧ ∑ i, ∑ j, ψ i * A i j * ψ j = low A) ∧
      ∀ φ : I → ℝ, low A * ∑ i, φ i ^ 2 ≤ ∑ i, ∑ j, φ i * A i j * φ j := by
  classical
  let K : Set (I → ℝ) := {ψ | ∑ i, ψ i ^ 2 = 1}
  have hKc : IsCompact K := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := fun _ : I => (-1 : ℝ)) (b := fun _ => 1)) ?_ ?_
    · exact isClosed_eq (by fun_prop) continuous_const
    · intro ψ hψ
      have h : ∀ i, ψ i ^ 2 ≤ 1 := by
        intro i
        have := single_le_sum (f := fun i => ψ i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
        exact this.trans (le_of_eq hψ)
      exact ⟨fun i => (abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (h i))).1,
        fun i => (abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (h i))).2⟩
  have hKn : K.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty I›
    refine ⟨Pi.single i 1, ?_⟩
    change ∑ j, (Pi.single i 1 : I → ℝ) j ^ 2 = 1
    rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  obtain ⟨ψ, hψK, hψ⟩ := hKc.exists_isMinOn hKn
    (f := fun ψ : I → ℝ => ∑ i, ∑ j, ψ i * A i j * ψ j) (by fun_prop)
  have hmin : ∀ φ ∈ K, ∑ i, ∑ j, ψ i * A i j * ψ j ≤ ∑ i, ∑ j, φ i * A i j * φ j := fun φ hφ => hψ hφ
  have hlow : ∑ i, ∑ j, ψ i * A i j * ψ j = low A := by
    haveI : Nonempty {ψ : I → ℝ // ∑ i, ψ i ^ 2 = 1} := ⟨⟨ψ, hψK⟩⟩
    refine le_antisymm (le_ciInf fun φ => hmin φ.1 φ.2) ?_
    exact ciInf_le ⟨_, by rintro _ ⟨φ, rfl⟩; exact hmin φ.1 φ.2⟩ (⟨ψ, hψK⟩ : {ψ : I → ℝ // ∑ i, ψ i ^ 2 = 1})
  refine ⟨⟨ψ, hψK, hlow⟩, fun φ => ?_⟩
  rcases (sum_nonneg fun i _ => sq_nonneg (φ i) : 0 ≤ ∑ i, φ i ^ 2).eq_or_lt with h0 | h0
  · have hφ : ∀ i, φ i = 0 := by
      intro i
      have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (φ i)).mp h0.symm i (mem_univ i)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    simp [hφ]
  · set S := ∑ i, φ i ^ 2 with hS
    have hs : √S * √S = S := Real.mul_self_sqrt h0.le
    have hs0 : √S ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
    have hK : (fun i => φ i / √S) ∈ K := by
      change ∑ i, (φ i / √S) ^ 2 = 1
      simp only [div_pow, ← sum_div]
      rw [sq, hs, ← hS, div_self h0.ne']
    have := hmin _ hK
    rw [hlow] at this
    have h2 : ∑ i, ∑ j, φ i / √S * A i j * (φ j / √S) = (∑ i, ∑ j, φ i * A i j * φ j) / S := by
      rw [sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_div]
      refine sum_congr rfl fun j _ => ?_
      have h3 : φ i / √S * A i j * (φ j / √S) = φ i * A i j * φ j / (√S * √S) := by field_simp
      rw [h3, hs]
    rw [h2, le_div_iff₀ h0] at this
    exact this

variable [Nonempty I] (A : Matrix I I ℝ) (hs : ∀ i j, A i j = A j i) (ho : ∀ i j, i ≠ j → A i j ≤ 0)

include hs ho

/-- A nonnegative ground state. -/
lemma ground_exists : ∃ ψ : I → ℝ, (∀ i, 0 ≤ ψ i) ∧ (∃ i, 0 < ψ i) ∧ ∀ i, ∑ j, A i j * ψ j = low A * ψ i := by
  classical
  obtain ⟨⟨ψ, hψ1, hψ⟩, hm⟩ := low_min A
  have habs : ∑ i, ∑ j, |ψ i| * A i j * |ψ j| ≤ low A := by
    rw [← hψ]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      have := abs_mul_abs_self (ψ i)
      exact le_of_eq (by linear_combination A i i * this)
    · have h1 : ψ i * ψ j ≤ |ψ i| * |ψ j| := by rw [← abs_mul]; exact le_abs_self _
      nlinarith [mul_le_mul_of_nonpos_left h1 (ho i j hij)]
  have hsum : ∑ i, |ψ i| ^ 2 = 1 := by simpa [sq_abs] using hψ1
  have hB : (A - low A • (1 : Matrix I I ℝ)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext i j
      simp [Matrix.conjTranspose_apply, hs j i, Matrix.one_apply, eq_comm]
    · have := hm x
      have h2 : star x ⬝ᵥ (A - low A • (1 : Matrix I I ℝ)).mulVec x
          = ∑ i, ∑ j, x i * A i j * x j - low A * ∑ i, x i ^ 2 := by
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        simp only [dotProduct, Matrix.mulVec, star_trivial, mul_sum, mul_assoc, sq]
      rw [h2]
      linarith
  have hz : star (fun i => |ψ i|) ⬝ᵥ (A - low A • (1 : Matrix I I ℝ)).mulVec (fun i => |ψ i|) = 0 := by
    refine le_antisymm ?_ (hB.dotProduct_mulVec_nonneg _)
    have h2 : star (fun i => |ψ i|) ⬝ᵥ (A - low A • (1 : Matrix I I ℝ)).mulVec (fun i => |ψ i|)
        = ∑ i, ∑ j, |ψ i| * A i j * |ψ j| - low A * ∑ i, |ψ i| ^ 2 := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, Matrix.mulVec, star_trivial, mul_sum, mul_assoc, sq]
    rw [h2, hsum]
    linarith
  have hker := hB.dotProduct_mulVec_zero_iff.mp hz
  refine ⟨fun i => |ψ i|, fun i => abs_nonneg _, ?_, fun i => ?_⟩
  · by_contra hc
    push Not at hc
    have : ∀ i, |ψ i| = 0 := fun i => le_antisymm (hc i) (abs_nonneg _)
    simp [this] at hsum
  · have := congrFun hker i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct] at this
    linarith

/-- A positive vector with `A φ ≥ l φ`, for `l` below the lowest value. -/
lemma super_exists (l : ℝ) (hl : l < low A) :
    ∃ φ : I → ℝ, (∀ i, 0 < φ i) ∧ ∀ i, l * φ i ≤ ∑ j, A i j * φ j := by
  classical
  obtain ⟨-, hm⟩ := low_min A
  set B : Matrix I I ℝ := A - l • 1 with hBdef
  have hBapp : ∀ (x : I → ℝ) i, B.mulVec x i = ∑ j, A i j * x j - l * x i := by
    intro x i
    simp only [hBdef, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Matrix.mulVec, dotProduct]
  have hform : ∀ x : I → ℝ, ∑ i, x i * B.mulVec x i = ∑ i, ∑ j, x i * A i j * x j - l * ∑ i, x i ^ 2 := by
    intro x
    simp only [hBapp, mul_sub, sum_sub_distrib, mul_sum, mul_assoc, sq]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have hzero : ∀ x : I → ℝ, ∑ i, x i * B.mulVec x i ≤ 0 → ∀ i, x i = 0 := by
    intro x hx i
    rw [hform] at hx
    have h1 := hm x
    have h2 : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    have h3 : ∑ i, x i ^ 2 = 0 := by nlinarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp
      ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i)).mp h3 i (mem_univ i))
  have hinj : Function.Injective B.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : B.mulVec x = 0 := hx
    funext i
    exact hzero x (by simp [hx']) i
  obtain ⟨φ, hφ⟩ := (LinearMap.injective_iff_surjective.mp hinj) (fun _ => 1)
  have hφ1 : ∀ i, B.mulVec φ i = 1 := fun i => congrFun hφ i
  -- the negative part vanishes
  have hneg : ∀ i, max (-φ i) 0 = 0 := by
    apply hzero
    have h1 : ∀ i, max (-φ i) 0 * B.mulVec (fun i => max (-φ i) 0) i ≤ -(max (-φ i) 0 * B.mulVec φ i) := by
      intro i
      simp only [Matrix.mulVec, dotProduct, mul_sum, ← sum_neg_distrib]
      refine sum_le_sum fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        rcases le_total (φ i) 0 with h | h
        · rw [max_eq_left (by linarith)]
          linarith
        · rw [max_eq_right (by linarith)]
          simp
      · have hBij : B i j ≤ 0 := by
          simp only [hBdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, sub_zero]
          exact ho i j hij
        have k1 : 0 ≤ max (-φ i) 0 := le_max_right _ _
        have k2 : -φ j ≤ max (-φ j) 0 := le_max_left _ _
        nlinarith [mul_nonneg k1 (neg_nonneg.mpr hBij)]
    calc ∑ i, max (-φ i) 0 * B.mulVec (fun i => max (-φ i) 0) i
        ≤ ∑ i, -(max (-φ i) 0 * B.mulVec φ i) := sum_le_sum fun i _ => h1 i
      _ ≤ 0 := by
        refine sum_nonpos fun i _ => ?_
        rw [hφ1, mul_one]
        exact neg_nonpos.mpr (le_max_right _ _)
  have hnn : ∀ i, 0 ≤ φ i := by
    intro i
    have := le_max_left (-φ i) 0
    rw [hneg i] at this
    linarith
  refine ⟨φ, fun i => ?_, fun i => ?_⟩
  · refine lt_of_le_of_ne (hnn i) fun h0 => ?_
    have h1 := hφ1 i
    rw [hBapp, ← h0, mul_zero, sub_zero] at h1
    have h2 : ∑ j, A i j * φ j ≤ 0 := by
      refine sum_nonpos fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        simp [← h0]
      · exact mul_nonpos_of_nonpos_of_nonneg (ho i j hij) (hnn j)
    linarith
  · have := hφ1 i
    rw [hBapp] at this
    linarith

/-- A positive eigenvector belongs to the lowest value. -/
lemma low_eq_of_pos (φ : I → ℝ) (hφ : ∀ i, 0 < φ i) (l : ℝ) (h : ∀ i, ∑ j, A i j * φ j = l * φ i) : low A = l := by
  obtain ⟨ψ, hψ0, ⟨i0, hi0⟩, hψ⟩ := ground_exists A hs ho
  have h1 : ∑ i, φ i * ∑ j, A i j * ψ j = ∑ i, ψ i * ∑ j, A i j * φ j := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hs i j]
    ring
  simp only [hψ, h] at h1
  have h2 : 0 < ∑ i, φ i * ψ i :=
    sum_pos' (fun i _ => mul_nonneg (hφ i).le (hψ0 i)) ⟨i0, mem_univ _, mul_pos (hφ i0) hi0⟩
  have h3 : low A * ∑ i, φ i * ψ i = l * ∑ i, φ i * ψ i := by
    rw [mul_sum, mul_sum]
    calc ∑ i, low A * (φ i * ψ i) = ∑ i, φ i * (low A * ψ i) := sum_congr rfl fun i _ => by ring
      _ = ∑ i, ψ i * (l * φ i) := h1
      _ = _ := sum_congr rfl fun i _ => by ring
  exact mul_right_cancel₀ h2.ne' h3

end BoseConvex
