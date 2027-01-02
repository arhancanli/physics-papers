import TwoLevel.Example
import TwoLevel.Physics

/-! Controls: the trace conditions are met by a real system, and a larger box for one level would be false. -/

namespace TwoLevel

/-- The trace conditions on the rings of 2, 4 and 5 sites hold for `exTwo` at `b = 10`, inside the box 3e-3. -/
theorem exTwo_traces : TwoTraces exTwo 4 10 (1 / 1000) (3 / 1000) 0 0 (1 / 1000)
    (1 / 1000) (1001 / 2000) (4999 / 10000) := by
  have hy := exp_neg_ten
  have hy0 := Real.exp_pos (-10)
  have e20 : Real.exp (-(2 * 10)) = Real.exp (-10) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have e40 : Real.exp (-(4 * 10)) = Real.exp (-10) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have ev2 : Even 2 := even_two
  have ev4 : Even 4 := by decide
  have Z5 : exTwo.Z 10 5 = Real.exp (-10) ^ 5 := by
    have h := exTwo.trace 10 (by norm_num) 5 (by norm_num)
    unfold RingSystem.Z; rw [h]
    refine (exKappa_sum 10 (by norm_num)).tsum_eq.trans ?_
    norm_num
  have q1 : 4 - 2 = 2 := rfl
  have q2 : 4 / 2 = 2 := rfl
  have y2 : Real.exp (-10) ^ 2 ≤ 1 / 1000000 := by
    have := pow_le_pow_left₀ hy0.le hy 2; norm_num at this ⊢; linarith
  have y4 : Real.exp (-10) ^ 4 ≤ 1 / 1000000000000 := by
    have := pow_le_pow_left₀ hy0.le hy 4; norm_num at this ⊢; linarith
  have y5 : Real.exp (-10) ^ 5 ≤ 1 / 1000000000000000 := by
    have := pow_le_pow_left₀ hy0.le hy 5; norm_num at this ⊢; linarith
  have p2 : 0 ≤ Real.exp (-10) ^ 2 := by positivity
  have p4 : 0 ≤ Real.exp (-10) ^ 4 := by positivity
  have p5 : 0 ≤ Real.exp (-10) ^ 5 := by positivity
  have Z2 : exTwo.Z 10 2 = 2 + Real.exp (-10) ^ 2 := exTwo_Z (by norm_num) le_rfl ev2
  have Z4 : exTwo.Z 10 4 = 2 + Real.exp (-10) ^ 4 := exTwo_Z (by norm_num) (by norm_num) ev4
  have Z2' : exTwo.Z (2 * 10) 2 = 2 + Real.exp (-10) ^ 4 := by
    rw [exTwo_Z (by norm_num) le_rfl ev2, e20, ← pow_mul]
  have Z4' : exTwo.Z (2 * 10) 4 = 2 + Real.exp (-10) ^ 8 := by
    rw [exTwo_Z (by norm_num) (by norm_num) ev4, e20, ← pow_mul]
  have Z4'' : exTwo.Z (4 * 10) 4 = 2 + Real.exp (-10) ^ 16 := by
    rw [exTwo_Z (by norm_num) (by norm_num) ev4, e40, ← pow_mul]
  have y8 : Real.exp (-10) ^ 8 = (Real.exp (-10) ^ 4) ^ 2 := by rw [← pow_mul]
  have y16 : Real.exp (-10) ^ 16 = (Real.exp (-10) ^ 4) ^ 4 := by rw [← pow_mul]
  generalize Real.exp (-10) ^ 5 = z5 at *
  generalize Real.exp (-10) ^ 4 = z4 at *
  generalize Real.exp (-10) ^ 2 = z2 at *
  have h8 : z4 ^ 2 ≤ z4 := by nlinarith
  have h8' : 0 ≤ z4 ^ 2 := by positivity
  have h16 : z4 ^ 4 ≤ z4 ^ 2 := by nlinarith
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_⟩
  · rw [Z5, q1, Z2, Z4]
    have a1 : z5 ^ 2 * (2 + z2) ≤ 1 / 1000000000000000 * 3 :=
      mul_le_mul (by nlinarith) (by linarith) (by linarith) (by norm_num)
    have a2 : (2 : ℝ) ^ 3 ≤ (2 + z4) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    linarith
  · rw [q1, q2, Z2, Z4]; norm_num; nlinarith
  · rw [Z4', Z4, y8]; nlinarith
  · rw [Z4'', Z4', y8, y16]; nlinarith
  · rw [q1, q2, Z4, Z2', Z4', y8]
    have a1 : (2 + z4) ^ 6 ≤ (2 + 1 / 1000000000000) ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
    have a2 : (2 : ℝ) ^ 3 ≤ (2 + z4 ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have a3 : (1 - 1 / 1000) * (1 + (1 / 1000) ^ 2) ^ 2 * (2 + z4) ^ 4 * (2 + z4) ^ 2 =
        (1 - 1 / 1000) * (1 + (1 / 1000) ^ 2) ^ 2 * (2 + z4) ^ 6 := by ring
    rw [a3]
    norm_num at a1 a2 ⊢
    linarith

/-- With `p, q ≤ 501/1000` the rule for one level would be false: `exTwo` has two lowest states on even rings. -/
theorem one_box_control {g : ℝ} (hg : 0 < g) : ¬ OneLevelRule (501 / 1000) g := by
  intro h
  have hy := exp_neg_ten
  have hy0 := Real.exp_pos (-10)
  have e20 : Real.exp (-(2 * 10)) = Real.exp (-10) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp (-10) ^ 2 ≤ 1 / 1000000 := by
    have := pow_le_pow_left₀ hy0.le hy 2; norm_num at this ⊢; linarith
  have h4 : Real.exp (-10) ^ (2 * 2) ≤ 1 / 1000000 := by
    have := pow_le_pow_left₀ hy0.le hy 4; norm_num at this ⊢; linarith
  have h5 : 0 ≤ Real.exp (-10) ^ (2 * 2) := by positivity
  have h6 : 0 ≤ Real.exp (-10) ^ 2 := by positivity
  have h7 : 0 ≤ (Real.exp (-10) ^ 2) ^ (2 * 2) := by positivity
  have e4 : Even (2 * 2) := even_two_mul 2
  have D : OneData exTwo 2 10 (501 / 1000) (501 / 1000) := by
    constructor
    · rw [exTwo_Z (by norm_num) le_rfl even_two, exTwo_Z (by norm_num) (by norm_num) e4]; nlinarith
    · rw [exTwo_Z (by norm_num) (by norm_num) e4, exTwo_Z (by norm_num) (by norm_num) e4, e20]; nlinarith
  obtain ⟨i₀, hi⟩ := h exTwo 2 10 _ _ even_two le_rfl (by norm_num) le_rfl le_rfl D 4 (by norm_num)
  have ev : Even 4 := by decide
  have hk : (if Even 4 then 3 else 1) = 3 := if_pos ev
  have hg' : 0 < g / 10 := by positivity
  have E0 : ∀ i : exTwo.Λ 4, 0 ≤ exTwo.E 4 i := fun i => by
    show (0 : ℝ) ≤ if Even 4 ∧ i.val < 2 then 0 else ((4 : ℕ) : ℝ)
    by_cases h : Even 4 ∧ i.val < 2
    · rw [if_pos h]
    · rw [if_neg h]; norm_num
  let j0 : exTwo.Λ 4 := (⟨0, by rw [hk]; norm_num⟩ : Fin (if Even 4 then 3 else 1))
  let j1 : exTwo.Λ 4 := (⟨1, by rw [hk]; norm_num⟩ : Fin (if Even 4 then 3 else 1))
  have hj0 : exTwo.E 4 j0 = 0 := by
    show (if Even 4 ∧ (0 : ℕ) < 2 then (0 : ℝ) else ((4 : ℕ) : ℝ)) = 0
    rw [if_pos ⟨ev, by norm_num⟩]
  have hj1 : exTwo.E 4 j1 = 0 := by
    show (if Even 4 ∧ (1 : ℕ) < 2 then (0 : ℝ) else ((4 : ℕ) : ℝ)) = 0
    rw [if_pos ⟨ev, by norm_num⟩]
  have hne : j0 ≠ j1 := fun h => by
    have := congrArg Fin.val (show (j0 : Fin (if Even 4 then 3 else 1)) = j1 from h)
    exact absurd this (by show ¬ (0 : ℕ) = 1; norm_num)
  have h0 := E0 i₀
  by_cases c : j0 = i₀
  · have := hi j1 (fun h => hne (c.trans h.symm)); rw [hj1] at this; linarith
  · have := hi j0 c; rw [hj0] at this; linarith

end TwoLevel
