/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Mono
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Sums over currents with a local time (Lemmas 3.3 and 3.4)

A walk that visits the vertex `v` as often as `K v` says changes the number of matchings of the rest of the current at `v` by the factor
`k! / (k + K v)!`, `k = max(in, out)` of the rest. This factor is a mean of powers `r ^ k`, `0 ≤ r ≤ 1`, with positive weights, and a power is a change of
the couplings. So an inequality for all smaller couplings gives the same inequality with a local time. -/

set_option linter.unusedSectionVars false

open Finset MeasureTheory
open scoped Classical Nat

namespace RotatorCurrents

noncomputable section

/-- `k_v = max(in, out)` at the vertex `v` for divergences `-1, 0, 1`: half the degree, rounded up. -/
def half {V E : Type*} [Fintype E] (pos : Half E → V) (v : V) : ℕ := (deg pos v + 1) / 2

/-- The factor `∏ k_v! / (k_v + K_v)!` of the local time `K`. -/
def loc {V : Type*} [Fintype V] (k K : V → ℕ) : ℝ := ∏ v, ((k v)! : ℝ) / ((k v + K v)! : ℝ)

variable {V E₀ : Type*} [Fintype V] [Fintype E₀] {src tgt : E₀ → V} {b : E₀ → ℝ}

/-- `Z_s` with the local time `K`: the sum over the rest of the current when a walk with the local time `K` is given. -/
def ZK (src tgt : E₀ → V) (b : E₀ → ℝ) (K : V → ℕ) (s : V → ℤ) : ℝ :=
  total b fun _ f => ((orient (posOf src tgt f) s).card : ℝ) * loc (half (posOf src tgt f)) K

lemma le_one_mul {x y : ℝ} (hx : x ≤ 1) (h0 : 0 ≤ y) (hy : y ≤ 1) : x * y ≤ 1 := by nlinarith

lemma loc_zero (k : V → ℕ) : loc k 0 = 1 := by
  unfold loc; exact prod_eq_one fun v _ => by simp only [Pi.zero_apply, add_zero]; exact div_self (by positivity)

lemma loc_nonneg (k K : V → ℕ) : 0 ≤ loc k K := prod_nonneg fun _ _ => by positivity

lemma loc_le_one (k K : V → ℕ) : loc k K ≤ 1 := prod_le_one₀ (fun _ _ => by positivity) fun v _ => by
  rw [div_le_one (by positivity)]; exact_mod_cast Nat.factorial_le (Nat.le_add_right _ _)

lemma loc_add {K K' : V → ℕ} (h : ∀ v, K v = 0 ∨ K' v = 0) (k : V → ℕ) : loc k (K + K') = loc k K * loc k K' := by
  unfold loc
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  have h0 : ((k v)! : ℝ) ≠ 0 := by positivity
  rcases h v with h1 | h1 <;> simp [h1, h0]

lemma ZK_zero (s : V → ℤ) : ZK src tgt b 0 s = Zc src tgt b s := by
  unfold ZK Zc; simp only [loc_zero, mul_one]

/-! ## Bounded families -/

lemma layer_bound {n : ℕ} {F : (Fin n → E₀) → ℝ} {C : ℝ} (hF : ∀ f, |F f| ≤ C * 2 ^ n) :
    |∑ f : Fin n → E₀, wt b f * F f| ≤ C * ((∑ e, |b e|) ^ n / n !) := by
  rw [Fintype.sum_pow, sum_div, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f _ => ?_)
  have h1 : |wt b f| = (∏ i, |b (f i)|) / 2 ^ n / n ! := by
    rw [wt, abs_div, Finset.abs_prod, Nat.abs_cast]
    congr 1
    simp only [abs_div, prod_div_distrib, prod_const, Finset.card_univ, Fintype.card_fin, abs_two]
  rw [abs_mul, h1]
  calc _ ≤ (∏ i, |b (f i)|) / 2 ^ n / n ! * (C * 2 ^ n) := mul_le_mul_of_nonneg_left (hF f) (by positivity)
    _ = _ := by field_simp

lemma summable_exp (C : ℝ) : Summable fun n : ℕ => C * ((∑ e, |b e|) ^ n / n !) := (Real.summable_pow_div_factorial _).mul_left C

lemma fine_bd {F : ∀ n, (Fin n → E₀) → ℝ} {C : ℝ} (hF : ∀ n f, |F n f| ≤ C * 2 ^ n) : Fine b F :=
  Summable.of_norm_bounded (summable_exp (b := b) C) fun n => by rw [Real.norm_eq_abs]; exact layer_bound (hF n)

lemma total_sub {F G : ∀ n, (Fin n → E₀) → ℝ} (hF : Fine b F) (hG : Fine b G) : total b (fun n f => F n f - G n f) = total b F - total b G := by
  unfold total
  rw [← Summable.tsum_sub hF hG]
  exact tsum_congr fun n => by simp only [mul_sub, sum_sub_distrib]

lemma total_smul (c : ℝ) (F : ∀ n, (Fin n → E₀) → ℝ) : total b (fun n f => c * F n f) = c * total b F := by
  unfold total
  rw [← tsum_mul_left]
  exact tsum_congr fun n => by rw [mul_sum]; exact sum_congr rfl fun f _ => by ring

lemma orient_bd {n : ℕ} (f : Fin n → E₀) (s : V → ℤ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : |((orient (posOf src tgt f) s).card : ℝ) * q| ≤ 1 * 2 ^ n := by
  rw [abs_mul, abs_of_nonneg h0, mul_comm]
  exact mul_le_mul h1 (orient_le f s) (abs_nonneg _) zero_le_one

/-! ## From powers to local times -/

/-- If `∑ d r^k ≥ 0` for all `r` in `[0,1]`, then `∑ d / (k + j + 1) ≥ 0`. -/
lemma mean_of_powers {d : ∀ n, (Fin n → E₀) → ℝ} {C : ℝ} (hd : ∀ n f, |d n f| ≤ C * 2 ^ n) (k : ∀ n, (Fin n → E₀) → ℕ)
    (H : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → 0 ≤ total b fun n f => d n f * r ^ k n f) (j : ℕ) :
    0 ≤ total b fun n f => d n f * (1 / ((k n f : ℝ) + j + 1)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let F : ℕ → ℝ → ℝ := fun n r => ∑ f : Fin n → E₀, wt b f * (d n f * r ^ (k n f + j))
  have hb : ∀ n, ∀ r ∈ Set.Ioc (0 : ℝ) 1, ‖F n r‖ ≤ C * ((∑ e, |b e|) ^ n / n !) := fun n r hr => by
    refine layer_bound fun f => ?_
    rw [abs_mul, abs_of_nonneg (pow_nonneg hr.1.le _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hr.1.le hr.2)).trans (hd n f)
  have hb' : ∀ n, ∀ᵐ r ∂μ, ‖F n r‖ ≤ C * ((∑ e, |b e|) ^ n / n !) := fun n => (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ (hb n))
  have cF : ∀ n, Continuous (F n) := fun n => by fun_prop
  have hI : ∀ n, Integrable (F n) μ := fun n => Integrable.of_bound (cF n).aestronglyMeasurable _ (hb' n)
  have hS : Summable fun n => ∫ r, ‖F n r‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun θ => norm_nonneg _) (fun n => ?_) (summable_exp (b := b) C)
    refine (integral_mono_ae (hI n).norm (integrable_const _) (hb' n)).trans (le_of_eq ?_)
    rw [integral_const, smul_eq_mul]
    simp [μ]
  have h1 := hasSum_integral_of_summable_integral_norm hI hS
  have h2 : ∀ n, ∫ r, F n r ∂μ = ∑ f : Fin n → E₀, wt b f * (d n f * (1 / ((k n f : ℝ) + j + 1))) := fun n => by
    have i1 : ∀ f : Fin n → E₀, Integrable (fun r : ℝ => wt b f * (d n f * r ^ (k n f + j))) μ := fun f => by
      have : IntegrableOn (fun r : ℝ => wt b f * (d n f * r ^ (k n f + j))) (Set.Icc 0 1) volume := (by fun_prop : Continuous _).continuousOn.integrableOn_Icc
      exact this.mono_set Set.Ioc_subset_Icc_self
    simp only [F]
    rw [integral_finsetSum _ fun f _ => i1 f]
    refine sum_congr rfl fun f _ => ?_
    rw [integral_const_mul, integral_const_mul]
    congr 2
    have := integral_pow (a := (0 : ℝ)) (b := 1) (k n f + j)
    rw [intervalIntegral.integral_of_le zero_le_one] at this
    change ∫ r, r ^ (k n f + j) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) = _
    rw [this]
    simp
  have h3 : total b (fun n f => d n f * (1 / ((k n f : ℝ) + j + 1))) = ∫ r, ∑' n, F n r ∂μ := by
    rw [← h1.tsum_eq]; exact tsum_congr fun n => (h2 n).symm
  rw [h3]
  refine setIntegral_nonneg measurableSet_Ioc fun r hr => ?_
  have h4 : ∑' n, F n r = r ^ j * total b fun n f => d n f * r ^ k n f := by
    rw [← total_smul]
    exact tsum_congr fun n => sum_congr rfl fun f _ => by rw [pow_add]; ring
  rw [h4]
  exact mul_nonneg (pow_nonneg hr.1.le _) (H r hr.1.le hr.2)

/-- **From couplings to local times.** A weighted sum that is nonnegative with the factor `∏ ρ_v ^ k_v` for all `ρ` in `[0,1]` is nonnegative with the
factor of every local time. -/
theorem local_time {c : ∀ n, (Fin n → E₀) → ℝ} {C : ℝ} (hc : ∀ n f, |c n f| ≤ C * 2 ^ n) (k : ∀ n, (Fin n → E₀) → V → ℕ)
    (H : ∀ ρ : V → ℝ, (∀ v, 0 ≤ ρ v) → (∀ v, ρ v ≤ 1) → 0 ≤ total b fun n f => c n f * ∏ v, ρ v ^ k n f v) (K : V → ℕ) :
    0 ≤ total b fun n f => c n f * loc (k n f) K := by
  suffices S : ∀ m (K : V → ℕ), ∑ v, K v = m → ∀ ρ : V → ℝ, (∀ v, 0 ≤ ρ v) → (∀ v, ρ v ≤ 1) →
      0 ≤ total b fun n f => c n f * (∏ v, ρ v ^ k n f v) * loc (k n f) K by
    have := S _ K rfl (fun _ => 1) (fun _ => zero_le_one) fun _ => le_rfl
    simpa only [one_pow, prod_const_one, mul_one] using this
  intro m
  induction m with
  | zero =>
    intro K hK ρ h0 h1
    have : K = 0 := funext fun v => (sum_eq_zero_iff.1 hK) v (mem_univ v)
    subst this
    simpa only [loc_zero, mul_one] using H ρ h0 h1
  | succ m ih =>
    intro K hK ρ h0 h1
    obtain ⟨v, hv⟩ : ∃ v, K v ≠ 0 := by
      by_contra N; push Not at N
      rw [sum_eq_zero fun v _ => N v] at hK; omega
    let K' := Function.update K v (K v - 1)
    have hK' : ∑ v, K' v = m := by
      have e1 := sum_update_of_mem (mem_univ v) K (K v - 1)
      have e2 := (add_sum_erase univ K (mem_univ v))
      rw [sdiff_singleton_eq_erase] at e1
      simp only [K']; omega
    have e3 : ∀ q : V → ℕ, loc q K = loc q K' * (1 / ((q v : ℝ) + (K v - 1 : ℕ) + 1)) := fun q => by
      unfold loc
      rw [← mul_prod_erase univ _ (mem_univ v), ← mul_prod_erase univ (fun w => ((q w)! : ℝ) / ((q w + K' w)! : ℝ)) (mem_univ v)]
      have e4 : ∏ w ∈ univ.erase v, ((q w)! : ℝ) / ((q w + K' w)! : ℝ) = ∏ w ∈ univ.erase v, ((q w)! : ℝ) / ((q w + K w)! : ℝ) :=
        prod_congr rfl fun w hw => by simp only [K', Function.update_of_ne (ne_of_mem_erase hw)]
      rw [e4]
      have e5 : K' v = K v - 1 := by simp [K']
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hv
      rw [e5, hj, Nat.succ_sub_one, Nat.add_succ, Nat.factorial_succ]
      push_cast
      have : ((q v + j)! : ℝ) ≠ 0 := by positivity
      have : (q v : ℝ) + j + 1 ≠ 0 := by positivity
      field_simp
    have := mean_of_powers (b := b) (d := fun n f => c n f * (∏ v, ρ v ^ k n f v) * loc (k n f) K') (fun n f => by
      rw [abs_mul, abs_mul, abs_of_nonneg (loc_nonneg _ _), abs_of_nonneg (prod_nonneg fun v _ => pow_nonneg (h0 v) _)]
      exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (prod_nonneg fun v _ => pow_nonneg (h0 v) _)) (loc_le_one _ _)).trans ((mul_le_of_le_one_right (abs_nonneg _)
        (prod_le_one₀ (fun v _ => pow_nonneg (h0 v) _) fun v _ => pow_le_one₀ (h0 v) (h1 v))).trans (hc n f))) (fun n f => k n f v) (fun r r0 r1 => by
      have := ih K' hK' (Function.update ρ v (ρ v * r)) (fun w => by
        by_cases hw : w = v
        · subst hw; simpa using mul_nonneg (h0 _) r0
        · simpa [hw] using h0 w) (fun w => by
        by_cases hw : w = v
        · subst hw; simpa using le_one_mul (h1 _) r0 r1
        · simpa [hw] using h1 w)
      refine this.trans (le_of_eq (congrArg _ (funext fun n => funext fun f => ?_)))
      have : ∏ w, Function.update ρ v (ρ v * r) w ^ k n f w = (∏ w, ρ w ^ k n f w) * r ^ k n f v := by
        rw [← mul_prod_erase univ _ (mem_univ v), ← mul_prod_erase univ (fun w => ρ w ^ k n f w) (mem_univ v)]
        rw [prod_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_erase hw)]]
        rw [Function.update_self, mul_pow]; ring
      rw [this]; ring) (K v - 1)
    refine this.trans (le_of_eq (congrArg _ (funext fun n => funext fun f => ?_)))
    rw [e3]; ring

/-! ## Powers are changes of the couplings -/

/-- The couplings `b_e σ_i σ_j`, `i`, `j` the ends of `e`. -/
def scale (src tgt : E₀ → V) (b : E₀ → ℝ) (σ : V → ℝ) : E₀ → ℝ := fun e => b e * (σ (src e) * σ (tgt e))

lemma wt_scale {n : ℕ} (f : Fin n → E₀) (σ : V → ℝ) : wt (scale src tgt b σ) f = wt b f * ∏ v, σ v ^ deg (posOf src tgt f) v := by
  have h1 : ∏ v, σ v ^ deg (posOf src tgt f) v = ∏ i, σ (src (f i)) * σ (tgt (f i)) := by
    have h2 : ∀ v, σ v ^ deg (posOf src tgt f) v = ∏ h : Half (Fin n) with posOf src tgt f h = v, σ (posOf src tgt f h) := fun v => by
      rw [prod_congr rfl fun h hh => by rw [(mem_filter.1 hh).2], prod_const]; rfl
    rw [prod_congr rfl fun v _ => h2 v]
    simp only [prod_filter]
    rw [prod_comm]
    simp only [prod_ite_eq, mem_univ, ite_true]
    rw [Fintype.prod_prod_type]
    refine prod_congr rfl fun i _ => ?_
    rw [Fintype.prod_bool]; simp [posOf, mul_comm]
  rw [h1, wt, wt, div_mul_eq_mul_div, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun i _ => by simp only [scale]; ring

/-- An orientation without divergence exists only when all degrees are even. -/
lemma half_even {E : Type*} [Fintype E] {pos : Half E → V} (h : (orient pos (0 : V → ℤ)).card ≠ 0) (v : V) : 2 * half pos v = deg pos v := by
  obtain ⟨a, ha⟩ := card_ne_zero.1 h
  have h1 := side_deg (pos := pos) (a := a) (v := v)
  have h2 := side_div (pos := pos) (a := a) (v := v)
  rw [mem_orient.1 ha, Pi.zero_apply] at h2
  unfold half; omega

lemma power_zero (ρ : V → ℝ) (h0 : ∀ v, 0 ≤ ρ v) :
    total b (fun _ f => ((orient (posOf src tgt f) (0 : V → ℤ)).card : ℝ) * ∏ v, ρ v ^ half (posOf src tgt f) v)
      = Zc src tgt (scale src tgt b fun v => √(ρ v)) 0 := by
  refine tsum_congr fun n => sum_congr rfl fun f _ => ?_
  rw [wt_scale]
  beta_reduce
  by_cases h : (orient (posOf src tgt f) (0 : V → ℤ)).card = 0
  · rw [h]; simp
  · have : ∏ v, ρ v ^ half (posOf src tgt f) v = ∏ v, √(ρ v) ^ deg (posOf src tgt f) v :=
      prod_congr rfl fun v _ => by rw [← half_even h v, pow_mul, Real.sq_sqrt (h0 v)]
    rw [this]; ring

lemma power_le (hb : ∀ e, 0 ≤ b e) (s : V → ℤ) (ρ : V → ℝ) (h0 : ∀ v, 0 ≤ ρ v) (h1 : ∀ v, ρ v ≤ 1) :
    total b (fun _ f => ((orient (posOf src tgt f) s).card : ℝ) * ∏ v, ρ v ^ half (posOf src tgt f) v)
      ≤ Zc src tgt (scale src tgt b fun v => √(ρ v)) s := by
  have p0 : ∀ v, 0 ≤ √(ρ v) := fun v => Real.sqrt_nonneg _
  have p1 : ∀ v, √(ρ v) ≤ 1 := fun v => Real.sqrt_le_one.2 (h1 v)
  refine Summable.tsum_le_tsum (fun n => sum_le_sum fun f _ => ?_) (fine_bd (C := 1) fun n f => orient_bd f s (prod_nonneg fun v _ => pow_nonneg (h0 v) _)
    (prod_le_one₀ (fun v _ => pow_nonneg (h0 v) _) fun v _ => pow_le_one₀ (h0 v) (h1 v))) (summable_total fun _ f => orient_le f s)
  rw [wt_scale, mul_right_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun v _ => pow_nonneg (h0 v) _) fun v _ => ?_) (Nat.cast_nonneg _)) (wt_nonneg hb f)
  calc ρ v ^ half (posOf src tgt f) v = √(ρ v) ^ (2 * half (posOf src tgt f) v) := by rw [pow_mul, Real.sq_sqrt (h0 v)]
    _ ≤ _ := pow_le_pow_of_le_one (p0 v) (p1 v) (by unfold half; omega)

lemma scale_nonneg (hb : ∀ e, 0 ≤ b e) {σ : V → ℝ} (h0 : ∀ v, 0 ≤ σ v) (e : E₀) : 0 ≤ scale src tgt b σ e := mul_nonneg (hb e) (mul_nonneg (h0 _) (h0 _))

lemma scale_le (hb : ∀ e, 0 ≤ b e) {σ : V → ℝ} (h0 : ∀ v, 0 ≤ σ v) (h1 : ∀ v, σ v ≤ 1) (e : E₀) : scale src tgt b σ e ≤ b e :=
  mul_le_of_le_one_right (hb e) (le_one_mul (h1 _) (h0 _) (h1 _))

/-! ## Lemma 3.4 and Lemma 3.3 -/

/-- **Lemma 3.4, general form.** A bound `<s> ≤ C` for all smaller couplings holds for the rest of the current beside every given walk. -/
theorem beside_a_walk (hb : ∀ e, 0 ≤ b e) {s : V → ℤ} {C : ℝ} (hC : 0 ≤ C)
    (H : ∀ b' : E₀ → ℝ, (∀ e, 0 ≤ b' e) → (∀ e, b' e ≤ b e) → corr src tgt b' s ≤ C) (K : V → ℕ) : ZK src tgt b K s ≤ C * ZK src tgt b K 0 := by
  have q : ∀ ρ : V → ℝ, (∀ v, 0 ≤ ρ v) → (∀ v, ρ v ≤ 1) → ∀ n (f : Fin n → E₀), 0 ≤ ∏ v, ρ v ^ half (posOf src tgt f) v ∧ ∏ v, ρ v ^ half (posOf src tgt f) v ≤ 1 :=
    fun ρ h0 h1 n f => ⟨prod_nonneg fun v _ => pow_nonneg (h0 v) _, prod_le_one₀ (fun v _ => pow_nonneg (h0 v) _) fun v _ => pow_le_one₀ (h0 v) (h1 v)⟩
  have key := local_time (b := b) (c := fun _ f => C * ((orient (posOf src tgt f) (0 : V → ℤ)).card : ℝ) - ((orient (posOf src tgt f) s).card : ℝ)) (C := C + 1)
    (fun n f => by
      have h1 := orient_le (src := src) (tgt := tgt) f 0
      have h2 := orient_le (src := src) (tgt := tgt) f s
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hC, add_mul, one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 hC) h2) (fun _ f => half (posOf src tgt f)) (fun ρ h0 h1 => by
      have e1 : ∀ n (f : Fin n → E₀), (C * ((orient (posOf src tgt f) (0 : V → ℤ)).card : ℝ) - ((orient (posOf src tgt f) s).card : ℝ)) * ∏ v, ρ v ^ half (posOf src tgt f) v
          = C * (((orient (posOf src tgt f) (0 : V → ℤ)).card : ℝ) * ∏ v, ρ v ^ half (posOf src tgt f) v)
            - ((orient (posOf src tgt f) s).card : ℝ) * ∏ v, ρ v ^ half (posOf src tgt f) v := fun n f => by ring
      simp only [e1]
      rw [total_sub (((fine_bd (b := b) (C := 1) fun n f => orient_bd (src := src) (tgt := tgt) f 0 (q ρ h0 h1 n f).1 (q ρ h0 h1 n f).2).mul_left C).congr
        fun n => by rw [mul_sum]; exact sum_congr rfl fun f _ => by ring) (fine_bd (C := 1) fun n f => orient_bd f s (q ρ h0 h1 n f).1 (q ρ h0 h1 n f).2),
        total_smul, power_zero ρ h0, sub_nonneg]
      refine (power_le hb s ρ h0 h1).trans ?_
      have p0 : ∀ v, 0 ≤ √(ρ v) := fun v => Real.sqrt_nonneg _
      have p1 : ∀ v, √(ρ v) ≤ 1 := fun v => Real.sqrt_le_one.2 (h1 v)
      have := H _ (scale_nonneg (src := src) (tgt := tgt) hb p0) (scale_le hb p0 p1)
      rwa [corr, div_le_iff₀ (Zc_zero_pos (scale_nonneg hb p0))] at this) K
  have e2 : ∀ n (f : Fin n → E₀), (C * ((orient (posOf src tgt f) (0 : V → ℤ)).card : ℝ) - ((orient (posOf src tgt f) s).card : ℝ)) * loc (half (posOf src tgt f)) K
      = C * (((orient (posOf src tgt f) (0 : V → ℤ)).card : ℝ) * loc (half (posOf src tgt f)) K) - ((orient (posOf src tgt f) s).card : ℝ) * loc (half (posOf src tgt f)) K :=
    fun n f => by ring
  simp only [e2] at key
  rw [total_sub (((fine_bd (b := b) (C := 1) fun n f => orient_bd (src := src) (tgt := tgt) f 0 (loc_nonneg _ K) (loc_le_one _ K)).mul_left C).congr
    fun n => by rw [mul_sum]; exact sum_congr rfl fun f _ => by ring) (fine_bd (C := 1) fun n f => orient_bd f s (loc_nonneg _ K) (loc_le_one _ K)), total_smul, sub_nonneg] at key
  exact key

lemma Zc_mono {b' : E₀ → ℝ} (hb : ∀ e, 0 ≤ b e) (h : ∀ e, b e ≤ b' e) (s : V → ℤ) : Zc src tgt b s ≤ Zc src tgt b' s :=
  Summable.tsum_le_tsum (fun n => sum_le_sum fun f _ => mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (prod_le_prod₀ (fun i _ => div_nonneg (hb _) (by norm_num))
    fun i _ => div_le_div_of_nonneg_right (h _) (by norm_num)) (by positivity)) (Nat.cast_nonneg _)) (summable_total fun _ f => orient_le f s) (summable_total fun _ f => orient_le f s)

/-- Two additions of couplings help each other: `Z(b + c) Z(b + d) ≤ Z(b + d + c) Z(b)`. -/
lemma Zc_super {c d : E₀ → ℝ} (hb : ∀ e, 0 ≤ b e) (hc : ∀ e, 0 ≤ c e) (hd : ∀ e, 0 ≤ d e) :
    Zc src tgt (fun e => b e + c e) 0 * Zc src tgt (fun e => b e + d e) 0 ≤ Zc src tgt (fun e => b e + d e + c e) 0 * Zc src tgt b 0 := by
  have hbd : ∀ e, 0 ≤ b e + d e := fun e => add_nonneg (hb e) (hd e)
  have H1 := (added_couplings (src := src) (tgt := tgt) b c 0).mul_right (Zc src tgt (fun e => b e + d e) 0)
  have H2 := (added_couplings (src := src) (tgt := tgt) (fun e => b e + d e) c 0).mul_right (Zc src tgt b 0)
  refine hasSum_le (fun n => ?_) H1 H2
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun g _ => ?_
  rw [mul_assoc, mul_assoc, sum_mul, sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (wt_nonneg hc g)
  have := corr_mono (src := src) (tgt := tgt) hb (b' := fun e => b e + d e) (fun e => le_add_of_nonneg_right (hd e)) (0 - div (posOf src tgt g) a)
  unfold corr at this
  rwa [div_le_div_iff₀ (Zc_zero_pos hb) (Zc_zero_pos hbd)] at this

/-- **Lemma 3.3.** `Z(K) Z(K') ≤ Z Z(K + K')` for local times with disjoint supports: two walks without a common vertex attract each other. -/
theorem disjoint_walks (hb : ∀ e, 0 ≤ b e) {K K' : V → ℕ} (hK : ∀ v, K v = 0 ∨ K' v = 0) :
    ZK src tgt b K 0 * ZK src tgt b K' 0 ≤ Zc src tgt b 0 * ZK src tgt b (K + K') 0 := by
  let O : ∀ n, (Fin n → E₀) → ℝ := fun n f => ((orient (posOf src tgt f) (0 : V → ℤ)).card : ℝ)
  let P : (V → ℝ) → ∀ n, (Fin n → E₀) → ℝ := fun ρ n f => ∏ v, ρ v ^ half (posOf src tgt f) v
  have q : ∀ ρ : V → ℝ, (∀ v, 0 ≤ ρ v) → (∀ v, ρ v ≤ 1) → ∀ n (f : Fin n → E₀), 0 ≤ P ρ n f ∧ P ρ n f ≤ 1 :=
    fun ρ h0 h1 n f => ⟨prod_nonneg fun v _ => pow_nonneg (h0 v) _, prod_le_one₀ (fun v _ => pow_nonneg (h0 v) _) fun v _ => pow_le_one₀ (h0 v) (h1 v)⟩
  have z0 : 0 ≤ Zc src tgt b 0 := Zc_nonneg hb 0
  -- the inequality between means of products, from the one for all `ρ`
  have step : ∀ G : ∀ n, (Fin n → E₀) → ℝ, (∀ n f, 0 ≤ G n f ∧ G n f ≤ 1) →
      (∀ ρ : V → ℝ, (∀ v, 0 ≤ ρ v) → (∀ v, ρ v ≤ 1) → total b (fun n f => O n f * G n f) * total b (fun n f => O n f * P ρ n f)
        ≤ Zc src tgt b 0 * total b fun n f => O n f * (G n f * P ρ n f)) →
      ∀ L : V → ℕ, total b (fun n f => O n f * G n f) * ZK src tgt b L 0 ≤ Zc src tgt b 0 * total b fun n f => O n f * (G n f * loc (half (posOf src tgt f)) L) := by
    intro G hG H L
    have t0 : 0 ≤ total b fun n f => O n f * G n f := total_nonneg hb fun n f => mul_nonneg (Nat.cast_nonneg _) (hG n f).1
    have lin : ∀ Q : ∀ n, (Fin n → E₀) → ℝ, (∀ n f, 0 ≤ Q n f ∧ Q n f ≤ 1) →
        total b (fun n f => (Zc src tgt b 0 * (O n f * G n f) - total b (fun n f => O n f * G n f) * O n f) * Q n f)
          = Zc src tgt b 0 * total b (fun n f => O n f * (G n f * Q n f)) - total b (fun n f => O n f * G n f) * total b fun n f => O n f * Q n f := by
      intro Q hQ
      have e1 : ∀ n f, (Zc src tgt b 0 * (O n f * G n f) - total b (fun n f => O n f * G n f) * O n f) * Q n f
          = Zc src tgt b 0 * (O n f * (G n f * Q n f)) - total b (fun n f => O n f * G n f) * (O n f * Q n f) := fun n f => by ring
      simp only [e1]
      rw [total_sub, total_smul, total_smul]
      · exact ((fine_bd (b := b) (C := 1) fun n f => orient_bd (src := src) (tgt := tgt) f 0 (mul_nonneg (hG n f).1 (hQ n f).1)
          (le_one_mul (hG n f).2 (hQ n f).1 (hQ n f).2)).mul_left (Zc src tgt b 0)).congr fun n => by rw [mul_sum]; exact sum_congr rfl fun f _ => by ring
      · exact ((fine_bd (b := b) (C := 1) fun n f => orient_bd (src := src) (tgt := tgt) f 0 (hQ n f).1 (hQ n f).2).mul_left
          (total b fun n f => O n f * G n f)).congr fun n => by rw [mul_sum]; exact sum_congr rfl fun f _ => by ring
    have key := local_time (b := b) (c := fun n f => Zc src tgt b 0 * (O n f * G n f) - total b (fun n f => O n f * G n f) * O n f)
      (C := Zc src tgt b 0 + total b fun n f => O n f * G n f) (fun n f => by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul (Zc src tgt b 0), abs_mul (total b fun n f => O n f * G n f), abs_of_nonneg z0, abs_of_nonneg t0, add_mul]
        have h1 := orient_bd (src := src) (tgt := tgt) f 0 (hG n f).1 (hG n f).2
        rw [one_mul] at h1
        exact add_le_add (mul_le_mul_of_nonneg_left h1 z0) (mul_le_mul_of_nonneg_left (orient_le f 0) t0)) (fun _ f => half (posOf src tgt f)) (fun ρ h0 h1 => by
        have := lin (P ρ) (q ρ h0 h1)
        simp only [P] at this ⊢
        rw [this, sub_nonneg]
        exact H ρ h0 h1) L
    rw [lin _ fun n f => ⟨loc_nonneg _ _, loc_le_one _ _⟩, sub_nonneg] at key
    exact key
  -- both factors are powers: a change of the couplings
  have two : ∀ ρ ρ' : V → ℝ, (∀ v, 0 ≤ ρ v) → (∀ v, ρ v ≤ 1) → (∀ v, 0 ≤ ρ' v) → (∀ v, ρ' v ≤ 1) →
      total b (fun n f => O n f * P ρ n f) * total b (fun n f => O n f * P ρ' n f) ≤ Zc src tgt b 0 * total b fun n f => O n f * (P ρ n f * P ρ' n f) := by
    intro ρ ρ' h0 h1 h0' h1'
    have e1 : ∀ n (f : Fin n → E₀), P ρ n f * P ρ' n f = P (fun v => ρ v * ρ' v) n f := fun n f => by simp only [P, mul_pow, prod_mul_distrib]
    simp only [e1]
    have z1 := power_zero (src := src) (tgt := tgt) (b := b) ρ h0
    have z2 := power_zero (src := src) (tgt := tgt) (b := b) ρ' h0'
    have z3 := power_zero (src := src) (tgt := tgt) (b := b) (fun v => ρ v * ρ' v) fun v => mul_nonneg (h0 v) (h0' v)
    simp only [O, P]
    rw [z1, z2, z3]
    let α : E₀ → ℝ := fun e => √(ρ (src e)) * √(ρ (tgt e))
    let β : E₀ → ℝ := fun e => √(ρ' (src e)) * √(ρ' (tgt e))
    have a0 : ∀ e, 0 ≤ α e := fun e => by positivity
    have b0 : ∀ e, 0 ≤ β e := fun e => by positivity
    have a1 : ∀ e, α e ≤ 1 := fun e => le_one_mul (Real.sqrt_le_one.2 (h1 _)) (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (h1 _))
    have b1 : ∀ e, β e ≤ 1 := fun e => le_one_mul (Real.sqrt_le_one.2 (h1' _)) (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (h1' _))
    have := Zc_super (src := src) (tgt := tgt) (b := fun e => b e * (α e * β e)) (c := fun e => b e * (α e * (1 - β e))) (d := fun e => b e * (β e * (1 - α e)))
      (fun e => mul_nonneg (hb e) (mul_nonneg (a0 e) (b0 e))) (fun e => mul_nonneg (hb e) (mul_nonneg (a0 e) (sub_nonneg.2 (b1 e))))
      (fun e => mul_nonneg (hb e) (mul_nonneg (b0 e) (sub_nonneg.2 (a1 e))))
    have f1 : (fun e => b e * (α e * β e) + b e * (α e * (1 - β e))) = scale src tgt b fun v => √(ρ v) := funext fun e => by simp only [scale, α]; ring
    have f2 : (fun e => b e * (α e * β e) + b e * (β e * (1 - α e))) = scale src tgt b fun v => √(ρ' v) := funext fun e => by simp only [scale, β]; ring
    have f3 : (fun e => b e * (α e * β e)) = scale src tgt b fun v => √(ρ v * ρ' v) := funext fun e => by
      simp only [scale, α, β, Real.sqrt_mul (h0 _)]; ring
    rw [f1, f2] at this
    refine this.trans ?_
    rw [f3]
    refine mul_le_mul_of_nonneg_right (Zc_mono (fun e => ?_) (fun e => ?_) 0) (Zc_nonneg (scale_nonneg hb fun v => Real.sqrt_nonneg _) 0)
    · have := mul_nonneg (a0 e) (b0 e)
      have h3 := mul_nonneg (b0 e) (sub_nonneg.2 (a1 e))
      have h4 := mul_nonneg (a0 e) (sub_nonneg.2 (b1 e))
      have : 0 ≤ b e * (α e * β e + β e * (1 - α e) + α e * (1 - β e)) := mul_nonneg (hb e) (by positivity)
      linarith
    · have : 0 ≤ b e * ((1 - α e) * (1 - β e)) := mul_nonneg (hb e) (mul_nonneg (sub_nonneg.2 (a1 e)) (sub_nonneg.2 (b1 e)))
      nlinarith
  have s1 : ∀ ρ : V → ℝ, (∀ v, 0 ≤ ρ v) → (∀ v, ρ v ≤ 1) → total b (fun n f => O n f * loc (half (posOf src tgt f)) K) * total b (fun n f => O n f * P ρ n f)
      ≤ Zc src tgt b 0 * total b fun n f => O n f * (loc (half (posOf src tgt f)) K * P ρ n f) := fun ρ h0 h1 => by
    have := step (P ρ) (q ρ h0 h1) (fun ρ' h0' h1' => two ρ ρ' h0 h1 h0' h1') K
    rw [mul_comm]
    refine this.trans (le_of_eq ?_)
    congr 2; funext n f; ring
  have := step (fun _ f => loc (half (posOf src tgt f)) K) (fun n f => ⟨loc_nonneg _ _, loc_le_one _ _⟩) s1 K'
  refine this.trans (le_of_eq ?_)
  unfold ZK
  simp only [O, loc_add hK]

/-- **Lemma 3.4.** The sum over all second walks from `z` to `t` beside a given walk with the local time `K` is at most `G(z,t)` times the weight of the given walk. -/
theorem second_walk (hb : ∀ e, 0 ≤ b e) (s : V → ℤ) (K : V → ℕ) : ZK src tgt b K s ≤ corr src tgt b s * ZK src tgt b K 0 :=
  beside_a_walk hb (corr_nonneg hb _) (fun _ h0 h1 => corr_mono h0 h1 _) K

end

end RotatorCurrents
