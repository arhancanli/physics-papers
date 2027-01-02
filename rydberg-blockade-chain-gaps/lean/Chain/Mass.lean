import Chain.Tools
import Mathlib.Algebra.Order.Chebyshev

/-! How much of `∑ e_i²` lies near `0` for a symmetric matrix that is close to one of small rank. -/

namespace Chain

open Matrix Finset

variable {P : Type*} [Fintype P] [DecidableEq P]

theorem parseval {W : Matrix P P ℝ} (h : W * Wᵀ = 1) (x : P → ℝ) : ∑ i, (∑ p, x p * W p i) ^ 2 = ∑ p, x p ^ 2 := by
  have e1 : ∑ i, (∑ p, x p * W p i) ^ 2 = (x ᵥ* W) ⬝ᵥ (Wᵀ *ᵥ x) := by
    rw [mulVec_transpose]
    simp only [dotProduct, vecMul, sq]
  rw [e1, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]
  simp only [dotProduct, sq]

theorem frobenius {W : Matrix P P ℝ} (h : W * Wᵀ = 1) (E : Matrix P P ℝ) :
    ∑ i, (Wᵀ * E * W) i i ^ 2 ≤ ∑ p, ∑ q, E p q ^ 2 := by
  have tr : ∀ M : Matrix P P ℝ, ∑ i, ∑ j, M i j ^ 2 = trace (M * Mᵀ) := fun M => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply, sq]
  calc ∑ i, (Wᵀ * E * W) i i ^ 2 ≤ ∑ i, ∑ j, (Wᵀ * E * W) i j ^ 2 :=
        sum_le_sum fun i _ => single_le_sum (f := fun j => (Wᵀ * E * W) i j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
    _ = trace (Wᵀ * E * W * (Wᵀ * E * W)ᵀ) := tr _
    _ = trace (E * Eᵀ) := by
        have : Wᵀ * E * W * (Wᵀ * E * W)ᵀ = Wᵀ * (E * (W * Wᵀ) * Eᵀ * W) := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
        rw [this, h, Matrix.mul_one, trace_mul_comm, Matrix.mul_assoc, h, Matrix.mul_one]
    _ = _ := (tr E).symm

/-- `K = √ν k √ν` with `k` close to a kernel that depends only on the classes `c p`, `c q`. -/
theorem small_mass {J : Type*} [Fintype J] [DecidableEq J] {ν : P → ℝ} (ν0 : ∀ p, 0 ≤ ν p) (k : P → P → ℝ)
    {K : Matrix P P ℝ} (hK : K.IsHermitian) (hKk : ∀ p q, K p q = √(ν p) * k p q * √(ν q)) (c : P → J)
    (f : J → J → ℝ) (hf : ∀ i j, |f i j| ≤ 1) {δ V ε : ℝ}
    (hE : ∑ p, ∑ q, ν p * ν q * (k p q - f (c p) (c q)) ^ 2 ≤ δ) (hV : ∑ p, ν p ≤ V) (hε : 0 ≤ ε) :
    ∑ i, (if |hK.eigenvalues i| ≤ ε then hK.eigenvalues i ^ 2 else 0) ≤ δ + 2 * ε * (Fintype.card J * V) := by
  obtain ⟨W, h1, h2, h3⟩ := exists_diag hK
  set E : Matrix P P ℝ := fun p q => √(ν p) * (k p q - f (c p) (c q)) * √(ν q) with hEdef
  set F : Matrix P P ℝ := fun p q => √(ν p) * f (c p) (c q) * √(ν q) with hFdef
  have hsum : K = E + F := by
    ext p q; rw [hKk, Matrix.add_apply, hEdef, hFdef]; ring
  have hdiag : Wᵀ * K * W = diagonal hK.eigenvalues := by
    conv_lhs => rw [h3]
    calc Wᵀ * (W * diagonal hK.eigenvalues * Wᵀ) * W = (Wᵀ * W) * diagonal hK.eigenvalues * (Wᵀ * W) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2, Matrix.one_mul, Matrix.mul_one]
  have hei : ∀ i, hK.eigenvalues i = (Wᵀ * E * W) i i + (Wᵀ * F * W) i i := fun i => by
    rw [← Matrix.add_apply, ← Matrix.add_mul, ← Matrix.mul_add, ← hsum, hdiag, diagonal_apply_eq]
  have hA : ∑ i, (Wᵀ * E * W) i i ^ 2 ≤ δ := by
    refine (frobenius h1 E).trans (le_trans (le_of_eq ?_) hE)
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [hEdef]; simp only [mul_pow]; rw [Real.sq_sqrt (ν0 p), Real.sq_sqrt (ν0 q)]; ring
  -- the part that depends on the classes only
  set g : P → J → ℝ := fun i j => ∑ p, (if c p = j then √(ν p) else 0) * W p i with hg
  have hB : ∀ i, |(Wᵀ * F * W) i i| ≤ Fintype.card J * ∑ j, g i j ^ 2 := fun i => by
    have e1 : (Wᵀ * F * W) i i = ∑ j, ∑ j', f j j' * (g i j * g i j') := by
      have e2 : ∀ j j', f j j' * (g i j * g i j') = ∑ p, ∑ q,
          (if c p = j then √(ν p) else 0) * W p i * (f j j' * ((if c q = j' then √(ν q) else 0) * W q i)) := fun j j' => by
        simp only [hg]; rw [Finset.sum_mul_sum, mul_sum]
        refine sum_congr rfl fun p _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
      have e3 : ∑ j, ∑ j', f j j' * (g i j * g i j') = ∑ p, ∑ q, ∑ j, ∑ j',
          (if c p = j then √(ν p) else 0) * W p i * (f j j' * ((if c q = j' then √(ν q) else 0) * W q i)) := by
        simp only [e2]
        calc _ = ∑ j, ∑ p, ∑ j', ∑ q, _ := sum_congr rfl fun j _ => sum_comm
          _ = ∑ p, ∑ j, ∑ j', ∑ q, _ := sum_comm
          _ = ∑ p, ∑ j, ∑ q, ∑ j', _ := sum_congr rfl fun p _ => sum_congr rfl fun j _ => sum_comm
          _ = _ := sum_congr rfl fun p _ => sum_comm
      rw [e3, Matrix.mul_apply]
      simp only [Matrix.mul_apply, sum_mul, transpose_apply]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
      rw [sum_eq_single (c p) (fun j _ hj => by simp [Ne.symm hj]) (fun h => absurd (mem_univ _) h),
        sum_eq_single (c q) (fun j _ hj => by simp [Ne.symm hj]) (fun h => absurd (mem_univ _) h)]
      rw [if_pos rfl, if_pos rfl, hFdef]; ring
    rw [e1]
    calc _ ≤ ∑ j, ∑ j', |g i j| * |g i j'| := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun j' _ => ?_))
          rw [abs_mul, abs_mul]
          exact mul_le_of_le_one_left (by positivity) (hf j j')
      _ = (∑ j, |g i j|) ^ 2 := by rw [sq, Finset.sum_mul_sum]
      _ ≤ (univ : Finset J).card * ∑ j, |g i j| ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = _ := by simp only [sq_abs, card_univ]
  have hG : ∑ i, ∑ j, g i j ^ 2 ≤ V := by
    rw [sum_comm]
    calc ∑ j, ∑ i, g i j ^ 2 = ∑ j, ∑ p, (if c p = j then √(ν p) else 0) ^ 2 :=
          sum_congr rfl fun j _ => parseval h1 _
      _ = ∑ p, ν p := by
          rw [sum_comm]; refine sum_congr rfl fun p _ => ?_
          rw [sum_eq_single (c p) (fun j _ hj => by simp [Ne.symm hj]) (fun h => absurd (mem_univ _) h), if_pos rfl,
            Real.sq_sqrt (ν0 p)]
      _ ≤ V := hV
  have hterm : ∀ i, (if |hK.eigenvalues i| ≤ ε then hK.eigenvalues i ^ 2 else 0) ≤
      1 / 2 * (if |hK.eigenvalues i| ≤ ε then hK.eigenvalues i ^ 2 else 0) + 1 / 2 * (Wᵀ * E * W) i i ^ 2 +
        ε * |(Wᵀ * F * W) i i| := fun i => by
    have hx := hei i
    generalize hK.eigenvalues i = x at *
    generalize (Wᵀ * E * W) i i = a at *
    generalize (Wᵀ * F * W) i i = b at *
    by_cases hc : |x| ≤ ε
    · rw [if_pos hc]
      have h5 : x * b ≤ ε * |b| := (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg b))
      have h6 : x ^ 2 = x * a + x * b := by rw [sq]; nth_rewrite 2 [hx]; ring
      linarith [sq_nonneg (x - a)]
    · rw [if_neg hc]; positivity
  have h7 := sum_le_sum fun i (_ : i ∈ (univ : Finset P)) => hterm i
  have h8 : ∑ i, |(Wᵀ * F * W) i i| ≤ Fintype.card J * V :=
    (sum_le_sum fun i _ => hB i).trans (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg _))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h7
  have h9 := mul_le_mul_of_nonneg_left h8 hε
  linarith

end Chain
