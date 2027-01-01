/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Lemma 9.1: no long detours, and the drift

A state `s` (the whole history of the walk may be part of it) has a cost `V s` and a number `r s` of steps from the nearest node of the
chain to the target line.  One unit has finitely many results `i` with probabilities `p s i`.  `X = V - η r`.
Used of the walk: (1) `V` falls on average by at least `q` and rises by at most `J`; every result has a probability of at least `p₀`;
(2) if a unit makes `r` smaller, then `X ≤ K₁` after it (this is Lemma 8.1 with the cost of a last ray).
Both are needed only in states with `X ≤ A` in which the walk goes on. -/

namespace KagomeFront

open Finset

/-- the walk: probabilities, next states, cost, distance, and the states in which it stops -/
structure CostWalk (S ι : Type*) [Fintype ι] where
  p : S → ι → ℝ
  next : S → ι → S
  V : S → ℝ
  r : S → ℝ
  stop : S → Prop
  p_nonneg : ∀ s i, 0 ≤ p s i
  p_sum : ∀ s, ∑ i, p s i = 1

variable {S ι : Type*} [Fintype ι]

/-- probability that the walk, started in `s`, is in a state of the set `bad` at one of the times `0, ..., N` before it stops -/
noncomputable def CostWalk.hit (w : CostWalk S ι) (bad : ℕ → S → Prop) : ℕ → ℕ → S → ℝ
  | 0, k, s => by classical exact if bad k s then 1 else 0
  | N + 1, k, s => by classical exact if bad k s then 1 else if w.stop s then 0 else ∑ i, w.p s i * w.hit bad N (k + 1) (w.next s i)

/-- **Exponential moment.**  `θ` depends only on `q`, `J` and `p₀`.  No lower bound for the fall is needed. -/
theorem exp_moment {q J p₀ : ℝ} (hq : 0 < q) (hJ : 0 ≤ J) (hp : 0 < p₀) (hp1 : p₀ ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (p z : ι → ℝ), (∀ i, p₀ ≤ p i) → ∑ i, p i = 1 → (∀ i, z i ≤ J) → ∑ i, p i * z i ≤ -q →
      ∑ i, p i * Real.exp (θ * z i) ≤ Real.exp (-(θ * (q / 2))) := by
  classical
  set M : ℝ := (J + q) / p₀ with hM
  have hMp : M * p₀ = J + q := by rw [hM]; field_simp
  have hM0 : 0 < M := by positivity
  have hMJ : J + q ≤ M := by nlinarith
  refine ⟨q / (2 * M ^ 2), by positivity, ?_⟩
  set θ : ℝ := q / (2 * M ^ 2) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθM : θ * M ^ 2 = q / 2 := by rw [hθ]; field_simp
  have hθM1 : θ * M ≤ 1 := by
    have : θ * M * M ≤ 1 * M := by nlinarith
    exact le_of_mul_le_mul_right this hM0
  intro p z hpi hsum hz hmean
  have hp0 : ∀ i, 0 ≤ p i := fun i => hp.le.trans (hpi i)
  let Y : ι → ℝ := fun i => max (z i) (-M)
  have hYM : ∀ i, |Y i| ≤ M := fun i => abs_le.mpr ⟨le_max_right _ _, max_le (by linarith [hz i]) (by linarith)⟩
  have hY : ∑ i, p i * Y i ≤ -q := by
    by_cases h : ∀ i, -M ≤ z i
    · have : ∑ i, p i * Y i = ∑ i, p i * z i := sum_congr rfl (fun i _ => by simp only [Y]; rw [max_eq_left (h i)])
      rw [this]; exact hmean
    · push_neg at h
      obtain ⟨i₀, hi⟩ := h
      have e : Y i₀ = -M := max_eq_right hi.le
      have b : ∀ i, p i * Y i ≤ p i * J - (if i = i₀ then p i * (J + M) else 0) := by
        intro i
        split_ifs with h'
        · subst h'; rw [e]; linarith
        · have : Y i ≤ J := max_le (hz i) (by linarith)
          nlinarith [hp0 i]
      calc ∑ i, p i * Y i ≤ ∑ i, (p i * J - (if i = i₀ then p i * (J + M) else 0)) := sum_le_sum (fun i _ => b i)
        _ = J - p i₀ * (J + M) := by rw [sum_sub_distrib, ← sum_mul, hsum]; simp
        _ ≤ -q := by nlinarith [hpi i₀]
  have h1 : ∀ i, Real.exp (θ * z i) ≤ 1 + θ * Y i + θ ^ 2 * M ^ 2 := by
    intro i
    have a1 : |θ * Y i| ≤ 1 := by
      rw [abs_mul, abs_of_pos hθ0]
      exact (mul_le_mul_of_nonneg_left (hYM i) hθ0.le).trans hθM1
    have a2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le a1)).2
    have a3 : Real.exp (θ * z i) ≤ Real.exp (θ * Y i) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ0.le)
    have a4 : (Y i) ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.mp (hYM i)).1 (abs_le.mp (hYM i)).2
    have a5 : (θ * Y i) ^ 2 ≤ θ ^ 2 * M ^ 2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left a4 (sq_nonneg _)
    linarith
  calc ∑ i, p i * Real.exp (θ * z i) ≤ ∑ i, p i * (1 + θ * Y i + θ ^ 2 * M ^ 2) :=
        sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h1 i) (hp0 i))
    _ = (1 + θ ^ 2 * M ^ 2) * ∑ i, p i + θ * ∑ i, p i * Y i := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl (fun i _ => by ring)
    _ ≤ -(θ * (q / 2)) + 1 := by
        rw [hsum]
        have : θ ^ 2 * M ^ 2 = θ * (q / 2) := by rw [← hθM]; ring
        nlinarith [mul_le_mul_of_nonneg_left hY hθ0.le]
    _ ≤ Real.exp (-(θ * (q / 2))) := Real.add_one_le_exp _

/-- **Lemma 9.1 (ii), no long detours**, argued up to the first unit after which `X = V - η r` is too large.  The level `A k` may grow with the
time (`A k = (K+1) ε² n` in the phases, `A k = δ (λ + k)` in the tries of step (a)).  The four properties of a unit are asked only in states with
`X ≤ A k`.  Order of the constants: `q, J, p₀`, then `θ`, then `η, K₁`, then `A`. -/
theorem no_long_detours {q J p₀ : ℝ} (hq : 0 < q) (hJ : 0 ≤ J) (hp : 0 < p₀) (hp1 : p₀ ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (w : CostWalk S ι) (η K₁ : ℝ) (A : ℕ → ℝ), 0 ≤ η → Monotone A →
      (∀ k s, ¬ w.stop s → w.V s - η * w.r s ≤ A k →
        (∀ i, p₀ ≤ w.p s i) ∧ (∀ i, w.V (w.next s i) - w.V s ≤ J) ∧ ∑ i, w.p s i * (w.V (w.next s i) - w.V s) ≤ -q ∧
        (∀ i, w.r (w.next s i) < w.r s → w.V (w.next s i) - η * w.r (w.next s i) ≤ K₁)) →
      ∀ (N k : ℕ) (s : S), w.hit (fun k s => A k < w.V s - η * w.r s) N k s ≤
        Real.exp (-(θ * (A k - (w.V s - η * w.r s)))) + ∑ m ∈ range N, Real.exp (-(θ * (A (k + 1 + m) - K₁))) := by
  classical
  obtain ⟨θ, hθ, hmom⟩ := exp_moment (ι := ι) hq hJ hp hp1
  refine ⟨θ, hθ, ?_⟩
  intro w η K₁ A hη hA hyp N
  have one : ∀ k s, A k < w.V s - η * w.r s → 1 ≤ Real.exp (-(θ * (A k - (w.V s - η * w.r s)))) := by
    intro k s h
    exact Real.one_le_exp (by nlinarith)
  induction N with
  | zero =>
    intro k s
    simp only [CostWalk.hit, range_zero, sum_empty, add_zero]
    split_ifs with h
    · exact one k s h
    · positivity
  | succ N ih =>
    intro k s
    have pos : 0 ≤ ∑ m ∈ range (N + 1), Real.exp (-(θ * (A (k + 1 + m) - K₁))) := sum_nonneg (fun _ _ => (Real.exp_pos _).le)
    simp only [CostWalk.hit]
    split_ifs with h h'
    · exact (one k s h).trans (le_add_of_nonneg_right pos)
    · exact add_nonneg (Real.exp_pos _).le pos
    · obtain ⟨h1, h2, h3, h4⟩ := hyp k s h' (not_lt.mp h)
      have hm := hmom (w.p s) (fun i => w.V (w.next s i) - w.V s) h1 (w.p_sum s) h2 h3
      have hm1 : Real.exp (-(θ * (q / 2))) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have : 0 < θ * (q / 2) := by positivity
        linarith
      have hAk : A k ≤ A (k + 1) := hA (Nat.le_succ k)
      set a := Real.exp (-(θ * (A k - (w.V s - η * w.r s)))) with ha
      set b := Real.exp (-(θ * (A (k + 1) - K₁))) with hb
      set c := ∑ m ∈ range N, Real.exp (-(θ * (A (k + 1 + 1 + m) - K₁))) with hc
      have total : ∑ m ∈ range (N + 1), Real.exp (-(θ * (A (k + 1 + m) - K₁))) = c + b := by
        rw [sum_range_succ', hc, hb]
        congr 1
        refine sum_congr rfl (fun m _ => ?_)
        rw [show k + 1 + (m + 1) = k + 1 + 1 + m by omega]
      have step : ∀ i, Real.exp (-(θ * (A (k + 1) - (w.V (w.next s i) - η * w.r (w.next s i))))) ≤
          a * Real.exp (θ * (w.V (w.next s i) - w.V s)) + b := by
        intro i
        by_cases hr : w.r (w.next s i) < w.r s
        · have : Real.exp (-(θ * (A (k + 1) - (w.V (w.next s i) - η * w.r (w.next s i))))) ≤ b :=
            Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left (h4 i hr) hθ.le; linarith)
          have : 0 ≤ a * Real.exp (θ * (w.V (w.next s i) - w.V s)) := by positivity
          linarith
        · have : Real.exp (-(θ * (A (k + 1) - (w.V (w.next s i) - η * w.r (w.next s i))))) ≤
              a * Real.exp (θ * (w.V (w.next s i) - w.V s)) := by
            rw [ha, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (not_lt.mp hr) hη) hθ.le
            have := mul_le_mul_of_nonneg_left hAk hθ.le
            linarith
          have : 0 ≤ b := by positivity
          linarith
      calc ∑ i, w.p s i * w.hit (fun k s => A k < w.V s - η * w.r s) N (k + 1) (w.next s i)
          ≤ ∑ i, w.p s i * (a * Real.exp (θ * (w.V (w.next s i) - w.V s)) + b + c) :=
            sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ((ih (k + 1) _).trans (by linarith [step i])) (w.p_nonneg s i))
        _ = a * ∑ i, w.p s i * Real.exp (θ * (w.V (w.next s i) - w.V s)) + (b + c) * ∑ i, w.p s i := by
            rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl (fun i _ => by ring)
        _ ≤ a * 1 + (b + c) := by
            rw [w.p_sum s, mul_one]
            have : 0 ≤ a := by positivity
            nlinarith [mul_le_mul_of_nonneg_left (hm.trans hm1) this]
        _ = a + ∑ m ∈ range (N + 1), Real.exp (-(θ * (A (k + 1 + m) - K₁))) := by rw [total]; ring

/-- No plan reaches a slit that is `c` steps farther behind than the nearest node of the chain, as long as `X ≤ A`: such a plan costs at least
`η (r + c) - K₁`, a new plan costs at most `V + J`. -/
theorem no_plan_at_the_slit {V r η K₁ J A c cost : ℝ} (hX : V - η * r ≤ A) (hnew : cost ≤ V + J) (hslit : η * (r + c) - K₁ ≤ cost) :
    η * c ≤ A + J + K₁ := by linarith

/-- The distance falls: from the drift of `V`, `X ≤ A` at the beginning and `η r - K₁ ≤ V` at the end. -/
theorem distance_falls {V V' r r' η K₁ A a q k : ℝ} (hX : V - η * r ≤ A) (hd : V' ≤ V - q / 2 * k + a) (hlow : η * r' - K₁ ≤ V') :
    q / 2 * k - (A + a + K₁) ≤ η * (r - r') := by linarith

/-- **Lemma 9.1 (iii), the drift.**  With the same kind of `θ`: except with a probability of at most `exp (-θ a)`, the cost satisfies
`V ≤ V s - (q/2) k + a` at all times `k = 0, ..., N` before the walk stops. -/
theorem drift {q J p₀ : ℝ} (hq : 0 < q) (hJ : 0 ≤ J) (hp : 0 < p₀) (hp1 : p₀ ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (w : CostWalk S ι),
      (∀ s, ¬ w.stop s → (∀ i, p₀ ≤ w.p s i) ∧ (∀ i, w.V (w.next s i) - w.V s ≤ J) ∧
        ∑ i, w.p s i * (w.V (w.next s i) - w.V s) ≤ -q) →
      ∀ (a : ℝ) (N : ℕ) (s : S), w.hit (fun k t => w.V s - q / 2 * k + a < w.V t) N 0 s ≤ Real.exp (-(θ * a)) := by
  classical
  obtain ⟨θ, hθ, hmom⟩ := exp_moment (ι := ι) hq hJ hp hp1
  refine ⟨θ, hθ, ?_⟩
  intro w hyp a N s₀
  have main : ∀ (N k : ℕ) (s : S), w.hit (fun k t => w.V s₀ - q / 2 * k + a < w.V t) N k s ≤
      Real.exp (-(θ * (w.V s₀ - q / 2 * k + a - w.V s))) := by
    intro N
    induction N with
    | zero =>
      intro k s
      simp only [CostWalk.hit]
      split_ifs with h
      · exact Real.one_le_exp (by nlinarith)
      · positivity
    | succ N ih =>
      intro k s
      simp only [CostWalk.hit]
      split_ifs with h h'
      · exact Real.one_le_exp (by nlinarith)
      · positivity
      · obtain ⟨h1, h2, h3⟩ := hyp s h'
        have hm := hmom (w.p s) (fun i => w.V (w.next s i) - w.V s) h1 (w.p_sum s) h2 h3
        set b := Real.exp (-(θ * (w.V s₀ - q / 2 * k + a - w.V s))) with hb
        have hb0 : 0 ≤ b := by positivity
        have e : ∀ i, Real.exp (-(θ * (w.V s₀ - q / 2 * ((k + 1 : ℕ) : ℝ) + a - w.V (w.next s i)))) =
            b * Real.exp (θ * (q / 2)) * Real.exp (θ * (w.V (w.next s i) - w.V s)) := by
          intro i
          rw [hb, ← Real.exp_add, ← Real.exp_add]
          congr 1
          push_cast
          ring
        calc ∑ i, w.p s i * w.hit (fun k t => w.V s₀ - q / 2 * k + a < w.V t) N (k + 1) (w.next s i)
            ≤ ∑ i, w.p s i * (b * Real.exp (θ * (q / 2)) * Real.exp (θ * (w.V (w.next s i) - w.V s))) :=
              sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ((ih (k + 1) _).trans (e i).le) (w.p_nonneg s i))
          _ = b * Real.exp (θ * (q / 2)) * ∑ i, w.p s i * Real.exp (θ * (w.V (w.next s i) - w.V s)) := by
              rw [mul_sum]; exact sum_congr rfl (fun i _ => by ring)
          _ ≤ b * Real.exp (θ * (q / 2)) * Real.exp (-(θ * (q / 2))) := mul_le_mul_of_nonneg_left hm (by positivity)
          _ = b := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have := main N 0 s₀
  simpa using this

end KagomeFront
