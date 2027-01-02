import TwoLevel.BoxA
import TwoLevel.BoxB
import TwoLevel.OneBox
import TwoLevel.Traces

/-! The theorem of `Statement.lean`. -/

namespace TwoLevel

theorem exp_forty : Real.exp (1 / 40) ≤ 40 / 39 := by
  have h := Real.add_one_le_exp (-(1 / 40) : ℝ)
  have h2 : Real.exp (1 / 40) * Real.exp (-(1 / 40)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 := mul_le_mul_of_nonneg_left h (Real.exp_pos (1 / 40)).le
  linarith

theorem exp_nat_forty (k : ℕ) : Real.exp ((k : ℝ) / 40) ≤ (40 / 39) ^ k := by
  rw [show (k : ℝ) / 40 = k * (1 / 40) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_forty k

theorem rule_of_good {m g Γ : ℝ} (h : Good m m m m m Γ (1 / 8)) (g0 : 0 ≤ g) (hg : Real.exp g ≤ Γ) :
    TwoLevelRule m g := by
  intro S L b u d e₁ e₂ v he hL hb h1 h2 h3 h4 h5 D N hN hN1
  refine (h S L b g he hL hb g0 hg (D.mono h1 h2 h3 h4 h5) N hN hN1).mono (le_of_eq ?_)
  have := hb.ne'
  field_simp

/-- One level: `p, q ≤ 1/10` gives the gap `3/(5b)` on every ring from `2L` on, even or odd. -/
theorem oneLevelRule : OneLevelRule (1 / 10) (3 / 5) := by
  intro S L b p q he hL hb hp hq D N hN
  refine one_good_0 S L b (3 / 5) he hL hb ?_ (D.mono hp hq) N hN
  have h := exp_nat_forty 24
  rw [show ((24 : ℕ) : ℝ) / 40 = 3 / 5 by norm_num] at h
  exact h.trans (by norm_num)

/-- Two levels: the box of the paper, all five numbers `≤ 4.2e-3`. -/
theorem twoLevelRule : TwoLevelRule (21 / 5000) (1 / 40) := by
  refine rule_of_good good_a0 (by norm_num) ?_
  have h := exp_nat_forty 1
  rw [show ((1 : ℕ) : ℝ) / 40 = 1 / 40 by norm_num] at h
  exact h.trans (by norm_num)

/-- Two levels: all five numbers `≤ 3e-3`. -/
theorem twoLevelRule_small : TwoLevelRule (3 / 1000) (2 / 5) := by
  refine rule_of_good good_b0 (by norm_num) ?_
  have h := exp_nat_forty 16
  rw [show ((16 : ℕ) : ℝ) / 40 = 2 / 5 by norm_num] at h
  exact h.trans (by norm_num)

theorem oneTraceRule {m g : ℝ} (h : OneLevelRule m g) : OneTraceRule m g :=
  fun S L b p q _ he hL hb hp hq T N hN =>
    h S L b p q he (by omega) hb hp hq (T.data hb hL he) N hN

theorem twoTraceRule {m g : ℝ} (h : TwoLevelRule m g) : TwoTraceRule m g :=
  fun S L b u d e₁ e₂ v _ _ _ he hL hb hd h1 h2 h3 h4 h5 T N hN hN1 =>
    h S L b u d e₁ e₂ v he (by omega) hb h1 h2 h3 h4 h5 (T.data hb hL he hd) N hN hN1

theorem mainStatement : MainStatement :=
  ⟨⟨oneLevelRule, twoLevelRule, twoLevelRule_small⟩,
    ⟨oneTraceRule oneLevelRule, twoTraceRule twoLevelRule, twoTraceRule twoLevelRule_small⟩⟩

end TwoLevel
