import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Double Riemann sums

`riem2`: the double sum with steps `β/n` of a continuous function of two variables tends to the double integral. `limPair`: the same if the function is known only
up to an error that tends to zero uniformly off the diagonal and stays bounded on it. `limOne`, `limZero`: the versions with one sum.
-/

open Finset Filter Topology MeasureTheory

namespace Heat

theorem riem {g : ℝ → ℝ} (hg : Continuous g) (G : ℕ → ℝ) {δ ε : ℝ} (hδ : 0 ≤ δ) : ∀ n : ℕ,
    (∀ k < n, ∀ u ∈ Set.Icc ((k : ℝ) * δ) (((k : ℝ) + 1) * δ), |g u - G k| ≤ ε) → |(∫ u in (0 : ℝ)..n * δ, g u) - ∑ k ∈ range n, δ * G k| ≤ n * δ * ε
  | 0, _ => by simp
  | n + 1, h => by
    have ih := riem hg G hδ n fun k hk => h k (by omega)
    have hi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable a b
    rw [sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (n * δ)) (hi (n * δ) _)]
    have e : ∫ u in (n * δ : ℝ)..((n + 1 : ℕ) : ℝ) * δ, (g u - G n) = (∫ u in (n * δ : ℝ)..((n + 1 : ℕ) : ℝ) * δ, g u) - δ * G n := by
      rw [intervalIntegral.integral_sub (hi _ _) intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
    have b : |∫ u in (n * δ : ℝ)..((n + 1 : ℕ) : ℝ) * δ, (g u - G n)| ≤ ε * δ := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (n * δ : ℝ)) (b := ((n + 1 : ℕ) : ℝ) * δ) (f := fun u => g u - G n) (C := ε) fun u hu => by
        have hab : (n * δ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * δ := by push_cast; nlinarith
        rw [Set.uIoc_of_le hab] at hu
        exact h n (by omega) u ⟨hu.1.le, by have := hu.2; push_cast at this; exact this⟩
      rw [Real.norm_eq_abs] at this
      refine this.trans (le_of_eq ?_)
      have : ((n + 1 : ℕ) : ℝ) * δ - n * δ = δ := by push_cast; ring
      rw [this, abs_of_nonneg hδ]
    rw [e] at b
    have : (∫ u in (0 : ℝ)..n * δ, g u) + (∫ u in (n * δ : ℝ)..((n + 1 : ℕ) : ℝ) * δ, g u) - (∑ k ∈ range n, δ * G k + δ * G n)
        = ((∫ u in (0 : ℝ)..n * δ, g u) - ∑ k ∈ range n, δ * G k) + ((∫ u in (n * δ : ℝ)..((n + 1 : ℕ) : ℝ) * δ, g u) - δ * G n) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ((add_le_add ih b).trans (le_of_eq (by push_cast; ring)))

theorem mem_cell {β : ℝ} (hβ : 0 < β) {n k : ℕ} (hk : k < n) {u : ℝ} (hu : u ∈ Set.Icc ((k : ℝ) * (β / n)) (((k : ℝ) + 1) * (β / n))) :
    u ∈ Set.Icc 0 β ∧ ((k : ℝ) * (β / n) : ℝ) ∈ Set.Icc 0 β ∧ |u - k * (β / n)| ≤ β / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hδ : 0 < β / n := by positivity
  have h1 : ((k : ℝ) + 1) * (β / n) ≤ β := by
    have : ((k : ℝ) + 1) ≤ n := by exact_mod_cast hk
    calc _ ≤ (n : ℝ) * (β / n) := by gcongr
      _ = β := by field_simp
  have h0 : 0 ≤ (k : ℝ) * (β / n) := by positivity
  refine ⟨⟨h0.trans hu.1, hu.2.trans h1⟩, ⟨h0, by linarith⟩, ?_⟩
  rw [abs_le]; constructor <;> linarith [hu.1, hu.2]

theorem node_mem {β : ℝ} (hβ : 0 < β) {n : ℕ} (k : Fin n) : ((k : ℕ) * (β / n) : ℝ) ∈ Set.Icc 0 β := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt k.2)
  have hδ : 0 < β / n := by positivity
  exact (mem_cell hβ k.2 (u := (k : ℕ) * (β / n)) ⟨le_rfl, by nlinarith⟩).2.1

theorem riem2 {f : ℝ → ℝ → ℝ} (hf : Continuous fun z : ℝ × ℝ => f z.1 z.2) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ => ∑ k : Fin n, ∑ p : Fin n, (β / n) * ((β / n) * f ((k : ℕ) * (β / n)) ((p : ℕ) * (β / n)))) atTop
      (𝓝 (∫ u in (0 : ℝ)..β, ∫ v in (0 : ℝ)..β, f u v)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hK : IsCompact (Set.Icc 0 β ×ˢ Set.Icc 0 β : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
  have hu := hK.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨η, hη, hu⟩ := hu (ε / (2 * β * β)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (β / η)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnβ : (n : ℝ) * (β / n) = β := by field_simp
  have hδη : β / n < η := by
    rw [div_lt_iff₀ hn0]; rw [div_lt_iff₀ hη] at hN
    have : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
    nlinarith
  have hδ : 0 < β / n := by positivity
  have cu : ∀ u, Continuous (f u) := fun u => hf.comp (Continuous.prodMk_right u)
  have inner : ∀ k < n, ∀ u ∈ Set.Icc ((k : ℝ) * (β / n)) (((k : ℝ) + 1) * (β / n)),
      |(∫ v in (0 : ℝ)..β, f u v) - ∑ p ∈ range n, (β / n) * f (k * (β / n)) (p * (β / n))| ≤ β * (ε / (2 * β * β)) := by
    intro k hk u huk
    obtain ⟨a1, a2, a3⟩ := mem_cell hβ hk huk
    have := riem (cu u) (fun p => f (k * (β / n)) (p * (β / n))) hδ.le n (ε := ε / (2 * β * β)) fun p hp v hv => by
      obtain ⟨b1, b2, b3⟩ := mem_cell hβ hp hv
      have h := hu (u, v) ⟨a1, b1⟩ (k * (β / n), p * (β / n)) ⟨a2, b2⟩ (by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt (a3.trans_lt hδη) (b3.trans_lt hδη))
      rw [Real.dist_eq] at h; exact h.le
    rwa [hnβ] at this
  have outer := riem (g := fun u => ∫ v in (0 : ℝ)..β, f u v) (by
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 β)
    (fun k => ∑ p ∈ range n, (β / n) * f (k * (β / n)) (p * (β / n))) hδ.le n inner
  rw [hnβ] at outer
  have e : ∑ k : Fin n, ∑ p : Fin n, (β / n) * ((β / n) * f ((k : ℕ) * (β / n)) ((p : ℕ) * (β / n)))
      = ∑ k ∈ range n, (β / n) * ∑ p ∈ range n, (β / n) * f (k * (β / n)) (p * (β / n)) := by
    rw [Finset.sum_range fun k => (β / n) * ∑ p ∈ range n, (β / n) * f (k * (β / n)) (p * (β / n))]
    refine sum_congr rfl fun k _ => ?_
    rw [Finset.sum_range fun p => (β / n) * f (k * (β / n)) (p * (β / n)), mul_sum]
  rw [dist_comm, Real.dist_eq, e]
  refine outer.trans_lt ?_
  have : β * (β * (ε / (2 * β * β))) = ε / 2 := by field_simp
  rw [this]; linarith

/-- The error of the function may be large on the diagonal. -/
theorem limPair {f : ℝ → ℝ} {G : ℝ → ℝ → ℝ} (hf : Continuous f) (hG : Continuous fun z : ℝ × ℝ => G z.1 z.2) {β : ℝ} (hβ : 0 < β)
    {X : ∀ n : ℕ, Fin n → Fin n → ℝ}
    (hX : ∀ ε > 0, ∀ᶠ n in atTop, ∀ k p : Fin n, k ≠ p → |X n k p - G ((k : ℕ) * (β / n)) ((p : ℕ) * (β / n))| ≤ ε)
    (hC : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ k : Fin n, |X n k k| ≤ C) :
    Tendsto (fun n : ℕ => ∑ k : Fin n, ∑ p : Fin n, ((β / n) * f ((k : ℕ) * (β / n))) * ((β / n) * f ((p : ℕ) * (β / n))) * X n k p) atTop
      (𝓝 (∫ u in (0 : ℝ)..β, ∫ v in (0 : ℝ)..β, f u * f v * G u v)) := by
  have h0 := riem2 (f := fun u v => f u * f v * G u v) (by fun_prop) hβ
  obtain ⟨C, hC⟩ := hC
  obtain ⟨F, hF⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := β)).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨D, hD⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := β)).prod (isCompact_Icc (a := (0 : ℝ)) (b := β))).exists_bound_of_continuousOn hG.continuousOn
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0 ⟨le_rfl, hβ.le⟩)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD (0, 0) ⟨⟨le_rfl, hβ.le⟩, ⟨le_rfl, hβ.le⟩⟩)
  have hd : Tendsto (fun n : ℕ => ∑ k : Fin n, ∑ p : Fin n, ((β / n) * f ((k : ℕ) * (β / n))) * ((β / n) * f ((p : ℕ) * (β / n))) * X n k p
      - ∑ k : Fin n, ∑ p : Fin n, (β / n) * ((β / n) * (f ((k : ℕ) * (β / n)) * f ((p : ℕ) * (β / n)) * G ((k : ℕ) * (β / n)) ((p : ℕ) * (β / n))))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hq : 0 < β * β * F * F + 1 := by positivity
    have h1 := hX (ε / (2 * (β * β * F * F + 1))) (by positivity)
    have h2 : ∀ᶠ n : ℕ in atTop, β * F * F * (|C| + D) * (β / n) < ε / 2 := by
      have : Tendsto (fun n : ℕ => β * F * F * (|C| + D) * (β / n)) atTop (𝓝 (β * F * F * (|C| + D) * 0)) :=
        (tendsto_const_div_atTop_nhds_zero_nat β).const_mul _
      rw [mul_zero] at this; exact this.eventually (gt_mem_nhds (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((h1.and hC).and (h2.and (eventually_gt_atTop 0)))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hN n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast g4
    have hδ : 0 < β / n := by positivity
    set ε' := ε / (2 * (β * β * F * F + 1)) with hε'
    have hε'0 : 0 < ε' := by positivity
    rw [Real.dist_eq, sub_zero, ← sum_sub_distrib]
    calc _ ≤ ∑ k : Fin n, ∑ p : Fin n, (β / n) * (β / n) * (F * F) * (ε' + if k = p then |C| + D else 0) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
          rw [← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
          have e : ((β / n) * f ((k : ℕ) * (β / n))) * ((β / n) * f ((p : ℕ) * (β / n))) * X n k p
              - (β / n) * ((β / n) * (f ((k : ℕ) * (β / n)) * f ((p : ℕ) * (β / n)) * G ((k : ℕ) * (β / n)) ((p : ℕ) * (β / n))))
              = (β / n) * (β / n) * (f ((k : ℕ) * (β / n)) * f ((p : ℕ) * (β / n))) * (X n k p - G ((k : ℕ) * (β / n)) ((p : ℕ) * (β / n))) := by ring
          rw [e, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hδ]
          have f1 : |f ((k : ℕ) * (β / n))| ≤ F := hF _ (node_mem hβ k)
          have f2 : |f ((p : ℕ) * (β / n))| ≤ F := hF _ (node_mem hβ p)
          have f3 : |X n k p - G ((k : ℕ) * (β / n)) ((p : ℕ) * (β / n))| ≤ ε' + if k = p then |C| + D else 0 := by
            split_ifs with hkp
            · subst hkp
              have a1 := g2 k
              have a2 : |G ((k : ℕ) * (β / n)) ((k : ℕ) * (β / n))| ≤ D := hD (_, _) ⟨node_mem hβ k, node_mem hβ k⟩
              have a3 := abs_sub (X n k k) (G ((k : ℕ) * (β / n)) ((k : ℕ) * (β / n)))
              have a4 := le_abs_self C
              linarith
            · rw [add_zero]; exact g1 k p hkp
          gcongr
      _ = β * β * (F * F) * ε' + β * (F * F) * (|C| + D) * (β / n) := by
          simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          have : (n : ℝ) ≠ 0 := hn0.ne'
          field_simp
      _ < ε := by
          have : β * β * (F * F) * ε' ≤ ε / 2 := by
            rw [hε', mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [mul_pos hε hq]
          have h3 : β * (F * F) * (|C| + D) * (β / n) = β * F * F * (|C| + D) * (β / n) := by ring
          rw [h3]; linarith
  have := hd.add h0
  simpa using this

theorem limOne {g : ℝ → ℝ} (hg : Continuous g) {β : ℝ} (hβ : 0 < β) {Y : ∀ n : ℕ, Fin n → ℝ} {Z : ℝ}
    (hY : ∀ ε > 0, ∀ᶠ n in atTop, ∀ k : Fin n, |Y n k - Z| ≤ ε) :
    Tendsto (fun n : ℕ => ∑ k : Fin n, (β / n) * g ((k : ℕ) * (β / n)) * Y n k) atTop (𝓝 (Z * ∫ u in (0 : ℝ)..β, g u)) := by
  have h0 := riem2 (f := fun u _ => g u * β⁻¹) (by fun_prop) hβ
  have e1 : (∫ u in (0 : ℝ)..β, ∫ _ in (0 : ℝ)..β, g u * β⁻¹) = ∫ u in (0 : ℝ)..β, g u := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; field_simp
  rw [e1] at h0
  obtain ⟨F, hF⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := β)).exists_bound_of_continuousOn hg.continuousOn
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0 ⟨le_rfl, hβ.le⟩)
  have hd : Tendsto (fun n : ℕ => ∑ k : Fin n, (β / n) * g ((k : ℕ) * (β / n)) * (Y n k - Z)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hY (ε / (2 * (β * F + 1))) (by positivity)).and (eventually_gt_atTop 0))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨g1, g4⟩ := hN n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast g4
    have hδ : 0 < β / n := by positivity
    rw [Real.dist_eq, sub_zero]
    calc _ ≤ ∑ k : Fin n, (β / n) * F * (ε / (2 * (β * F + 1))) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
          rw [abs_mul, abs_mul, abs_of_pos hδ]
          have f1 : |g ((k : ℕ) * (β / n))| ≤ F := hF _ (node_mem hβ k)
          have := g1 k
          gcongr
      _ = β * F * (ε / (2 * (β * F + 1))) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [mul_nonneg hβ.le hF0]
  have hs := hd.add (h0.const_mul Z)
  rw [zero_add] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun k _ => ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := hβ.ne'; field_simp; ring

theorem limZero {g : ℝ → ℝ} (hg : Continuous g) {β : ℝ} (hβ : 0 < β) {Y : ∀ n : ℕ, Fin n → ℝ}
    (hY : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ k : Fin n, |Y n k| ≤ C) :
    Tendsto (fun n : ℕ => ∑ k : Fin n, ((β / n) * g ((k : ℕ) * (β / n))) ^ 2 * Y n k) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hY
  obtain ⟨F, hF⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := β)).exists_bound_of_continuousOn hg.continuousOn
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0 ⟨le_rfl, hβ.le⟩)
  have lim : Tendsto (fun n : ℕ => β * F ^ 2 * |C| * (β / n)) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat β).const_mul (β * F ^ 2 * |C|); rwa [mul_zero] at this
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hC, eventually_gt_atTop 0] with n g1 hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hδ : 0 < β / n := by positivity
  rw [Real.norm_eq_abs]
  calc _ ≤ ∑ k : Fin n, ((β / n) * F) ^ 2 * |C| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
        rw [abs_mul, abs_pow, abs_mul, abs_of_pos hδ]
        have f1 : |g ((k : ℕ) * (β / n))| ≤ F := hF _ (node_mem hβ k)
        have := (g1 k).trans (le_abs_self C)
        gcongr
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

end Heat
