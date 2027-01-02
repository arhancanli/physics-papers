import Heat.Trace
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Ordered products of many factors close to one

`insF k p X Y Z` is the family with `X` at the place `k`, `Y` at `p` and `Z` elsewhere. `unif`: if `U`, `E` have the same value `1` and the same derivative at
`0`, and `V₁`, `V₂` are continuous at `0` with the values `S₁`, `S₂`, then the ordered product of `n` factors at `δ = β/n` with `V₁`, `V₂` at `k`, `p` and `U`
elsewhere is close to the one with `S₁ E`, `S₂ E`, `E`, uniformly in `k`, `p`.
-/

open Finset Filter Topology

namespace Heat

section Norm
variable {A : Type} [NormedRing A] [NormOneClass A]

theorem ord_norm : ∀ {n : ℕ} (a : Fin n → A) (M : Fin n → ℝ) (_ : ∀ i, ‖a i‖ ≤ M i), ‖ord a‖ ≤ ∏ i, M i
  | 0, a, M, _ => by simp [ord]
  | n + 1, a, M, h => by
    rw [ord_succ, Fin.prod_univ_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul (h 0) (ord_norm _ _ fun i => h i.succ) (norm_nonneg _) ((norm_nonneg _).trans (h 0)))

theorem ord_sub : ∀ {n : ℕ} (a b : Fin n → A) (M : Fin n → ℝ) (_ : ∀ i, ‖a i‖ ≤ M i) (_ : ∀ i, ‖b i‖ ≤ M i) (_ : ∀ i, 1 ≤ M i),
    ‖ord a - ord b‖ ≤ (∑ i, ‖a i - b i‖) * ∏ i, M i
  | 0, a, b, M, _, _, _ => by simp [ord]
  | n + 1, a, b, M, ha, hb, h1 => by
    have ih := ord_sub (fun i => a i.succ) (fun i => b i.succ) (fun i => M i.succ) (fun i => ha i.succ) (fun i => hb i.succ) fun i => h1 i.succ
    have hN := ord_norm (fun i => b i.succ) (fun i => M i.succ) fun i => hb i.succ
    rw [ord_succ, ord_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    set P := ∏ i : Fin n, M i.succ
    have hP : 0 ≤ P := (norm_nonneg _).trans hN
    have e : a 0 * (ord fun k => a k.succ) - b 0 * (ord fun k => b k.succ)
        = a 0 * ((ord fun k => a k.succ) - ord fun k => b k.succ) + (a 0 - b 0) * ord fun k => b k.succ := by noncomm_ring
    rw [e]
    have t1 : ‖a 0 * ((ord fun k => a k.succ) - ord fun k => b k.succ)‖ ≤ M 0 * ((∑ i : Fin n, ‖a i.succ - b i.succ‖) * P) :=
      (norm_mul_le _ _).trans (mul_le_mul (ha 0) ih (norm_nonneg _) ((norm_nonneg _).trans (ha 0)))
    have t2 : ‖(a 0 - b 0) * ord fun k => b k.succ‖ ≤ ‖a 0 - b 0‖ * P := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hN (norm_nonneg _))
    have t3 : ‖a 0 - b 0‖ * P ≤ ‖a 0 - b 0‖ * (M 0 * P) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hP (h1 0)) (norm_nonneg _)
    refine (norm_add_le _ _).trans ((add_le_add t1 (t2.trans t3)).trans (le_of_eq (by ring)))

/-- `X` at `k`, `Y` at `p`, `Z` elsewhere. -/
def insF {B : Type} {n : ℕ} (k p : Fin n) (X Y Z : B) (i : Fin n) : B := if i = k then X else if i = p then Y else Z

theorem insF_norm {n : ℕ} (k p : Fin n) (X Y Z : A) {c m : ℝ} (hc : 1 ≤ c) (hm : 1 ≤ m) (hX : ‖X‖ ≤ c) (hY : ‖Y‖ ≤ c) (hZ : ‖Z‖ ≤ m) (i : Fin n) :
    ‖insF k p X Y Z i‖ ≤ m * (if i = k then c else 1) * (if i = p then c else 1) := by
  have h2 : (1 : ℝ) ≤ if i = p then c else 1 := by split_ifs <;> linarith
  unfold insF
  by_cases hk : i = k
  · rw [if_pos hk, if_pos hk]
    calc ‖X‖ ≤ c := hX
      _ ≤ m * c := le_mul_of_one_le_left (by linarith) hm
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h2
  · rw [if_neg hk, if_neg hk, mul_one]
    by_cases hp : i = p
    · rw [if_pos hp, if_pos hp]; exact hY.trans (le_mul_of_one_le_left (by linarith) hm)
    · rw [if_neg hp, if_neg hp, mul_one]; exact hZ

theorem prod_M {n : ℕ} (k p : Fin n) (c m : ℝ) : ∏ i : Fin n, m * (if i = k then c else 1) * (if i = p then c else 1) = m ^ n * c * c := by
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite_eq', prod_ite_eq']; simp

variable [NormedAlgebra ℝ A]

/-- **Uniform comparison.** -/
theorem unif {U E V₁ V₂ : ℝ → A} {H S₁ S₂ : A} (hU : HasDerivAt U H 0) (hU0 : U 0 = 1) (hE : HasDerivAt E H 0) (hE0 : E 0 = 1)
    (h1 : ContinuousAt V₁ 0) (h10 : V₁ 0 = S₁) (h2 : ContinuousAt V₂ 0) (h20 : V₂ 0 = S₂) {β : ℝ} (hβ : 0 < β) :
    (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ k p : Fin n, ‖ord (insF k p (S₁ * E (β / n)) (S₂ * E (β / n)) (E (β / n)))‖ ≤ C) ∧
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k p : Fin n,
      ‖ord (insF k p (V₁ (β / n)) (V₂ (β / n)) (U (β / n))) - ord (insF k p (S₁ * E (β / n)) (S₂ * E (β / n)) (E (β / n)))‖ ≤ ε := by
  set c : ℝ := ‖S₁‖ + ‖S₂‖ + 1 with hc
  have hc1 : 1 ≤ c := by have := norm_nonneg S₁; have := norm_nonneg S₂; linarith
  set C : ℝ := ‖H‖ + 1 with hC
  have hC0 : 0 ≤ C := by positivity
  have lim : Tendsto (fun n : ℕ => β / (n : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat β
  have growth : ∀ W : ℝ → A, HasDerivAt W H 0 → W 0 = 1 → ∀ᶠ δ in 𝓝 (0 : ℝ), ‖W δ‖ ≤ 1 + C * ‖δ‖ := by
    intro W hW hW0
    filter_upwards [(hasDerivAt_iff_isLittleO_nhds_zero.1 hW).def zero_lt_one] with δ h
    rw [zero_add, hW0] at h
    have : W δ = (W δ - 1 - δ • H) + 1 + δ • H := by abel
    rw [this]
    have h3 : ‖δ • H‖ = ‖δ‖ * ‖H‖ := norm_smul _ _
    calc _ ≤ ‖W δ - 1 - δ • H‖ + ‖(1 : A)‖ + ‖δ • H‖ := norm_add₃_le
      _ ≤ 1 * ‖δ‖ + 1 + ‖δ‖ * ‖H‖ := by rw [norm_one, h3]; gcongr
      _ = _ := by rw [hC]; ring
  have near : ∀ (V : ℝ → A) (S : A), ContinuousAt V 0 → V 0 = S → ‖S‖ + 1 ≤ c → ∀ᶠ δ in 𝓝 (0 : ℝ), ‖V δ‖ ≤ c := by
    intro V S hV hV0 hS
    have := (hV.norm.eventually (gt_mem_nhds (show ‖V 0‖ < ‖S‖ + 1 by rw [hV0]; linarith)))
    filter_upwards [this] with δ h; linarith
  have cE : ContinuousAt E 0 := hE.continuousAt
  have c1E : ContinuousAt (fun δ => S₁ * E δ) 0 := continuousAt_const.mul cE
  have c2E : ContinuousAt (fun δ => S₂ * E δ) 0 := continuousAt_const.mul cE
  have n1 := norm_nonneg S₁
  have n2 := norm_nonneg S₂
  have pw : ∀ n : ℕ, 0 < n → (1 + C * ‖β / (n : ℝ)‖) ^ n ≤ Real.exp (C * β) := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e : ‖β / (n : ℝ)‖ = β / n := by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [e]
    calc (1 + C * (β / n)) ^ n ≤ Real.exp (C * (β / n)) ^ n := by
          refine pow_le_pow_left₀ (by positivity) ?_ n
          have := Real.add_one_le_exp (C * (β / n)); linarith
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  constructor
  · refine ⟨Real.exp (C * β) * c * c, ?_⟩
    filter_upwards [lim.eventually (growth E hE hE0), lim.eventually (near _ S₁ c1E (by simp [hE0]) (by linarith)),
      lim.eventually (near _ S₂ c2E (by simp [hE0]) (by linarith)), eventually_gt_atTop 0] with n h1 h2 h3 hn k p
    have hm : 1 ≤ 1 + C * ‖β / (n : ℝ)‖ := by have := mul_nonneg hC0 (norm_nonneg (β / (n : ℝ))); linarith
    refine (ord_norm _ _ (insF_norm k p _ _ _ hc1 hm h2 h3 h1)).trans ?_
    rw [prod_M]; gcongr; exact pw n hn
  · intro ε hε
    set K := Real.exp (C * β) * c * c with hK
    have hK0 : 0 < K := by positivity
    set η := ε / ((β + 2) * K) with hη
    have hη0 : 0 < η := by positivity
    have dUE : ∀ᶠ δ in 𝓝 (0 : ℝ), ‖U δ - E δ‖ ≤ η * ‖δ‖ := by
      have := (hasDerivAt_iff_isLittleO_nhds_zero.1 (hU.sub hE)).def hη0
      filter_upwards [this] with δ h
      simpa [hU0, hE0] using h
    have dV : ∀ (V : ℝ → A) (S : A), ContinuousAt V 0 → V 0 = S → ∀ᶠ δ in 𝓝 (0 : ℝ), ‖V δ - S * E δ‖ ≤ η := by
      intro V S hV hV0
      have hcont : ContinuousAt (fun δ => ‖V δ - S * E δ‖) 0 := (hV.sub (continuousAt_const.mul cE)).norm
      have h0 : ‖V 0 - S * E 0‖ < η := by rw [hV0, hE0, mul_one, sub_self, norm_zero]; exact hη0
      filter_upwards [hcont.eventually (gt_mem_nhds h0)] with δ h; exact h.le
    filter_upwards [lim.eventually (growth E hE hE0), lim.eventually (growth U hU hU0), lim.eventually (near _ S₁ c1E (by simp [hE0]) (by linarith)),
      lim.eventually (near _ S₂ c2E (by simp [hE0]) (by linarith)), lim.eventually (near _ S₁ h1 h10 (by linarith)),
      lim.eventually (near _ S₂ h2 h20 (by linarith)), lim.eventually dUE, lim.eventually (dV _ _ h1 h10), lim.eventually (dV _ _ h2 h20),
      eventually_gt_atTop 0] with n g1 g2 g3 g4 g5 g6 g7 g8 g9 hn k p
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hm : 1 ≤ 1 + C * ‖β / (n : ℝ)‖ := by have := mul_nonneg hC0 (norm_nonneg (β / (n : ℝ))); linarith
    have i1 : ∀ (i k : Fin n), (1 : ℝ) ≤ if i = k then c else 1 := fun i k => by split_ifs <;> linarith
    refine (ord_sub _ _ _ (insF_norm k p _ _ _ hc1 hm g5 g6 g2) (insF_norm k p _ _ _ hc1 hm g3 g4 g1)
      fun i => one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hm (i1 i k)) (i1 i p)).trans ?_
    rw [prod_M]
    have e : ‖β / (n : ℝ)‖ = β / n := by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hs : ∑ i, ‖insF k p (V₁ (β / n)) (V₂ (β / n)) (U (β / n)) i - insF k p (S₁ * E (β / n)) (S₂ * E (β / n)) (E (β / n)) i‖ ≤ η * (β + 2) := by
      calc _ ≤ ∑ i : Fin n, (η * (β / n) + (if i = k then η else 0) + if i = p then η else 0) := by
            refine sum_le_sum fun i _ => ?_
            have q0 : 0 ≤ η * (β / n) := by positivity
            unfold insF; split_ifs
            · linarith
            · linarith
            · linarith
            · have g := g7; rw [e] at g; linarith
        _ = η * (β + 2) := by
            rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, sum_ite_eq', sum_ite_eq']
            simp only [mem_univ, if_true, nsmul_eq_mul]; field_simp; ring
    calc _ ≤ η * (β + 2) * K := by
          refine mul_le_mul hs ?_ (by positivity) (by positivity)
          rw [hK]; gcongr; exact pw n hn
      _ = ε := by rw [hη]; field_simp

end Norm

/-! ### The ordered product with exact exponentials -/
section Exact
variable {A : Type} [Ring A]

/-- The ordered product of the first `n` terms of a sequence. -/
def opN (a : ℕ → A) : ℕ → A
  | 0 => 1
  | n + 1 => opN a n * a n

theorem ord_opN (a : ℕ → A) : ∀ n : ℕ, (ord fun k : Fin n => a k) = opN a n
  | 0 => by simp [ord, opN]
  | n + 1 => by
    unfold ord opN; rw [List.ofFn_succ', List.prod_concat, ← ord_opN a n]; rfl

theorem opN_two (e S₁ S₂ : A) {k p : ℕ} (hkp : k < p) : ∀ n : ℕ, opN (fun i => if i = k then S₁ * e else if i = p then S₂ * e else e) n
    = if n ≤ k then e ^ n else if n ≤ p then e ^ k * S₁ * e ^ (n - k) else e ^ k * S₁ * e ^ (p - k) * S₂ * e ^ (n - p)
  | 0 => by simp [opN]
  | n + 1 => by
    unfold opN; rw [opN_two e S₁ S₂ hkp n]
    rcases lt_trichotomy n k with h | h | h
    · rw [if_pos h.le, if_neg h.ne, if_neg (by omega), if_pos (by omega), pow_succ]
    · subst h; rw [if_pos le_rfl, if_pos rfl, if_neg (by omega), if_pos (by omega), show n + 1 - n = 1 by omega, pow_one, mul_assoc]
    · rw [if_neg (by omega), if_neg h.ne', if_neg (show ¬ n + 1 ≤ k by omega)]
      rcases lt_trichotomy n p with h' | h' | h'
      · rw [if_pos h'.le, if_neg h'.ne, if_pos (by omega), show n + 1 - k = (n - k) + 1 by omega, pow_succ]; noncomm_ring
      · subst h'; rw [if_pos le_rfl, if_pos rfl, if_neg (by omega), show n + 1 - n = 1 by omega, pow_one]; noncomm_ring
      · rw [if_neg (by omega), if_neg h'.ne', if_neg (by omega), show n + 1 - p = (n - p) + 1 by omega, pow_succ]; noncomm_ring

theorem ord_ins2 {n : ℕ} (e S₁ S₂ : A) {k p : Fin n} (hkp : k < p) :
    ord (insF k p (S₁ * e) (S₂ * e) e) = e ^ (k : ℕ) * S₁ * e ^ ((p : ℕ) - k) * S₂ * e ^ (n - (p : ℕ)) := by
  have h := ord_opN (fun i => if i = (k : ℕ) then S₁ * e else if i = (p : ℕ) then S₂ * e else e) n
  rw [opN_two e S₁ S₂ (show (k : ℕ) < p from hkp), if_neg (by omega), if_neg (by omega)] at h
  rw [← h]; unfold insF; simp only [Fin.ext_iff]

theorem insF_swap {n : ℕ} {k p : Fin n} (h : k ≠ p) (X Y Z : A) : insF k p X Y Z = insF p k Y X Z := by
  funext i; unfold insF; split_ifs with h1 h2 <;> first | rfl | exact absurd (h1.symm.trans h2) h

theorem ord_one (e : A) {n : ℕ} (k : Fin n) : ord (insF k k (1 * e) (1 * e) e) = e ^ n := by
  have : insF k k (1 * e) (1 * e) e = fun _ : Fin n => e := by funext i; unfold insF; simp
  rw [this]; unfold ord; rw [List.ofFn_const, List.prod_replicate]

end Exact
end Heat
