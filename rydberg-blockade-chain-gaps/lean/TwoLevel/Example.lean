import TwoLevel.Main

/-! The structures are not empty: two small systems that satisfy them, with data inside the boxes. -/

namespace TwoLevel

open Finset

theorem tsum_fin_val (k : ℕ) (F : ℕ → ℝ) : ∑' i : Fin k, F i.val = ∑ j ∈ range k, F j := by
  rw [tsum_fintype, sum_range]

/-- `κ = (1, -1, e^(-b), 0, ...)`; levels `0, 0, N` for even `N` and `N` for odd `N`. -/
noncomputable def exKappa (b : ℝ) (a : ℕ) : ℝ :=
  if a = 0 then 1 else if a = 1 then -1 else if a = 2 then Real.exp (-b) else 0

theorem exKappa_sum (b : ℝ) {N : ℕ} (hN : N ≠ 0) :
    HasSum (fun a => exKappa b a ^ N) (1 + (-1) ^ N + Real.exp (-b) ^ N) := by
  have h : HasSum (fun a => exKappa b a ^ N) (∑ a ∈ range 3, exKappa b a ^ N) :=
      hasSum_sum_of_ne_finset_zero fun a ha => by
    have h0 : a ≠ 0 := fun h => ha (by simp [h])
    have h1 : a ≠ 1 := fun h => ha (by simp [h])
    have h2 : a ≠ 2 := fun h => ha (by simp [h])
    simp [exKappa, h0, h1, h2, hN]
  simpa [sum_range_succ, exKappa] using h

noncomputable def exTwo : RingSystem where
  κ := exKappa
  Λ N := Fin (if Even N then 3 else 1)
  E N i := if Even N ∧ i.val < 2 then 0 else N
  top_pos b _ := by simp [exKappa]
  ordered b hb a := by
    have he : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hp := Real.exp_pos (-b)
    rcases a with _ | _ | _ | a <;> simp [exKappa, abs_of_pos hp, he, hp.le]
  summable_sq b _ := (exKappa_sum b two_ne_zero).summable
  summable_exp b _ N _ := (hasSum_fintype _).summable
  trace b _ N hN := by
    rw [(exKappa_sum b (by omega)).tsum_eq,
      tsum_fin_val _ (fun j => Real.exp (-b * if Even N ∧ j < 2 then 0 else (N : ℝ)))]
    have hq : Real.exp (-b) ^ N = Real.exp (-b * N) := by rw [← Real.exp_nat_mul]; congr 1; ring
    rcases Nat.even_or_odd N with h | h
    · rw [if_pos h, h.neg_one_pow, hq]; simp [sum_range_succ, h]
    · have h' : ¬ Even N := Nat.not_even_iff_odd.2 h
      rw [if_neg h', h.neg_one_pow, hq]; simp [h']

theorem exTwo_Z {b : ℝ} (hb : 0 < b) {N : ℕ} (hN : 2 ≤ N) (he : Even N) :
    exTwo.Z b N = 2 + Real.exp (-b) ^ N := by
  have := exTwo.trace b hb N hN
  unfold RingSystem.Z
  rw [this]
  refine (exKappa_sum b (by omega)).tsum_eq.trans ?_
  rw [he.neg_one_pow]; ring

theorem exp_neg_ten : Real.exp (-10) ≤ 1 / 1000 := by
  have h := Real.add_one_le_exp (5 / 2 : ℝ)
  have h2 : Real.exp (5 / 2) ^ 4 = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : Real.exp (-10) * Real.exp 10 = 1 := by rw [← Real.exp_add]; norm_num
  have h1 : (1000 : ℝ) ≤ Real.exp 10 := by
    have := Real.add_one_le_exp (1 : ℝ)
    have h4 : Real.exp 1 ^ 10 = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [← h4]
    exact (by norm_num : (1000 : ℝ) ≤ 2 ^ 10).trans (pow_le_pow_left₀ (by norm_num) (by linarith) 10)
  nlinarith [Real.exp_pos (-10)]

/-- The hypotheses of the rule for two levels hold for `exTwo` at `L = 2`, `b = 10`, far inside both boxes. -/
theorem exTwo_data : TwoData exTwo 2 10 (1 / 1000) 0 (1 / 1000) (1 / 1000) (1 / 1000) := by
  have hy := exp_neg_ten
  have hy0 := Real.exp_pos (-10)
  have e20 : Real.exp (-(2 * 10)) = Real.exp (-10) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have e40 : Real.exp (-(4 * 10)) = Real.exp (-10) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have hy2 : Real.exp (-10) ^ 2 ≤ 1 / 1000 * Real.exp (-10) := by nlinarith
  have hy2' : Real.exp (-10) ^ 2 ≤ 1 / 1000000 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show exKappa 10 1 < 0
    simp [exKappa]
  · show _ ≤ (|exKappa 10 1| / exKappa 10 0) ^ 2
    simp [exKappa]
  · show ∑' a, (|exKappa 10 (a + 2)| / exKappa 10 0) ^ 2 ≤ _
    rw [tsum_eq_single 0 fun a ha => by simp [exKappa, ha]]
    simp [exKappa]; linarith
  · rw [exTwo_Z (by norm_num) le_rfl even_two, exTwo_Z (by norm_num) le_rfl even_two, e20]
    generalize Real.exp (-10) = y at *
    have : (y ^ 2) ^ 2 ≤ y ^ 2 := by nlinarith
    nlinarith
  · rw [exTwo_Z (by norm_num) le_rfl even_two, exTwo_Z (by norm_num) le_rfl even_two, e20, e40]
    generalize Real.exp (-10) = y at *
    have h4 : (y ^ 4) ^ 2 ≤ y ^ 4 := by
      have : y ^ 4 ≤ 1 := pow_le_one₀ hy0.le (by linarith)
      nlinarith [pow_pos hy0 4]
    nlinarith [pow_pos hy0 4, pow_pos hy0 8]
  · have e4 : Even (2 * 2) := even_two_mul 2
    rw [exTwo_Z (by norm_num) (by norm_num) e4, exTwo_Z (by norm_num) (by norm_num) e4, e20]
    generalize Real.exp (-10) = y at *
    have h4 : y ^ (2 * 2) ≤ 1 / 1000000 := by
      have := pow_le_pow_left₀ hy0.le hy 4; norm_num at this ⊢; linarith
    have h5 : 0 ≤ y ^ (2 * 2) := by positivity
    have h6 : 0 ≤ (y ^ 2) ^ (2 * 2) := by positivity
    nlinarith

theorem exTwo_levels : ∀ N, Even N → 4 ≤ N →
    TwoLevels exTwo N (2 / 5 / 10) (Real.exp (-(2 / 5 * N / (4 * (2 : ℕ)))) / (8 * 10)) := fun N hN h =>
  twoLevelRule_small exTwo 2 10 _ _ _ _ _ even_two le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) exTwo_data N hN (by omega)

/-- `κ = (1, e^(-b), 0, ...)`; levels `0`, `N` for every `N`. -/
noncomputable def exKappa' (b : ℝ) (a : ℕ) : ℝ := if a = 0 then 1 else if a = 1 then Real.exp (-b) else 0

theorem exKappa'_sum (b : ℝ) {N : ℕ} (hN : N ≠ 0) :
    HasSum (fun a => exKappa' b a ^ N) (1 + Real.exp (-b) ^ N) := by
  have h : HasSum (fun a => exKappa' b a ^ N) (∑ a ∈ range 2, exKappa' b a ^ N) :=
      hasSum_sum_of_ne_finset_zero fun a ha => by
    have h0 : a ≠ 0 := fun h => ha (by simp [h])
    have h1 : a ≠ 1 := fun h => ha (by simp [h])
    simp [exKappa', h0, h1, hN]
  simpa [sum_range_succ, exKappa'] using h

noncomputable def exOne : RingSystem where
  κ := exKappa'
  Λ _ := Fin 2
  E N i := if i.val = 0 then 0 else N
  top_pos b _ := by simp [exKappa']
  ordered b hb a := by
    have he : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hp := Real.exp_pos (-b)
    rcases a with _ | _ | a <;> simp [exKappa', abs_of_pos hp, he, hp.le]
  summable_sq b _ := (exKappa'_sum b two_ne_zero).summable
  summable_exp b _ N _ := (hasSum_fintype _).summable
  trace b _ N hN := by
    rw [(exKappa'_sum b (by omega)).tsum_eq, tsum_fin_val _ (fun j => Real.exp (-b * if j = 0 then 0 else (N : ℝ)))]
    have hq : Real.exp (-b) ^ N = Real.exp (-b * N) := by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hq]; simp [sum_range_succ]

theorem exOne_Z {b : ℝ} (hb : 0 < b) {N : ℕ} (hN : 2 ≤ N) : exOne.Z b N = 1 + Real.exp (-b) ^ N := by
  have := exOne.trace b hb N hN
  unfold RingSystem.Z
  rw [this]; exact (exKappa'_sum b (by omega)).tsum_eq

/-- The hypotheses of the rule for one level hold for `exOne` at `L = 2`, `b = 10`. -/
theorem exOne_data : OneData exOne 2 10 (1 / 100) (1 / 100) := by
  have hy := exp_neg_ten
  have hy0 := Real.exp_pos (-10)
  have e20 : Real.exp (-(2 * 10)) = Real.exp (-10) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp (-10) ^ 2 ≤ 1 / 1000000 := by
    have := pow_le_pow_left₀ hy0.le hy 2; norm_num at this ⊢; linarith
  have h4 : Real.exp (-10) ^ (2 * 2) ≤ 1 / 1000000 := by
    have := pow_le_pow_left₀ hy0.le hy 4; norm_num at this ⊢; linarith
  constructor
  · rw [exOne_Z (by norm_num) le_rfl, exOne_Z (by norm_num) (by norm_num)]
    have h5 : 0 ≤ Real.exp (-10) ^ (2 * 2) := by positivity
    have h6 : 0 ≤ Real.exp (-10) ^ 2 := by positivity
    nlinarith
  · rw [exOne_Z (by norm_num) (by norm_num), exOne_Z (by norm_num) (by norm_num), e20]
    have h5 : 0 ≤ Real.exp (-10) ^ (2 * 2) := by positivity
    have h6 : 0 ≤ (Real.exp (-10) ^ 2) ^ (2 * 2) := by positivity
    nlinarith

theorem exOne_level : ∀ N, 4 ≤ N → OneLevel exOne N (3 / 5 / 10) := fun N h =>
  oneLevelRule exOne 2 10 _ _ even_two le_rfl (by norm_num) (by norm_num) (by norm_num) exOne_data N (by omega)

end TwoLevel
