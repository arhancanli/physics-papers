import Mathlib
import BoseConvex.FiniteTime

/-! The matrix of the step on a sector, its powers, and the inequality at every imaginary time. -/

open MvPolynomial Filter Topology BoseHubbard

namespace BoseConvex

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The coefficients of the starting polynomial -/

lemma prod_factorial_sub (n : V →₀ ℕ) (x : V) (h : n x ≠ 0) :
    ∏ v, ((n v).factorial : ℝ) = n x * ∏ v, (((n - Finsupp.single x 1 : V →₀ ℕ) v).factorial : ℝ) := by
  have h1 := Finset.mul_prod_erase (Finset.univ : Finset V) (fun v => ((n v).factorial : ℝ)) (Finset.mem_univ x)
  have h2 := Finset.mul_prod_erase (Finset.univ : Finset V) (fun v => (((n - Finsupp.single x 1 : V →₀ ℕ) v).factorial : ℝ)) (Finset.mem_univ x)
  have h3 : ∏ v ∈ Finset.univ.erase x, (((n - Finsupp.single x 1 : V →₀ ℕ) v).factorial : ℝ) = ∏ v ∈ Finset.univ.erase x, ((n v).factorial : ℝ) := by
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hv), Nat.sub_zero]
  have h4 : ((n x).factorial : ℝ) = n x * (((n - Finsupp.single x 1 : V →₀ ℕ) x).factorial : ℝ) := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
    exact_mod_cast (Nat.mul_factorial_pred h).symm
  rw [← h1, ← h2]
  simp only [h3, h4]
  ring

lemma descFactorial_step (m k : ℕ) : ((m + 1).descFactorial (k + 1) : ℝ) = m.descFactorial (k + 1) + (k + 1) * m.descFactorial k := by
  rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
  rcases Nat.lt_or_ge m k with h | h
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]
  · push_cast [Nat.cast_sub h]; ring

lemma start_value (m : ℕ) : ∀ n : V →₀ ℕ, cf n (start V m) * ∏ v, ((n v).factorial : ℝ) = m.descFactorial (∑ v, n v) := by
  induction m with
  | zero =>
    intro n
    rw [show start V 0 = 1 by simp [start], cf_one]
    split_ifs with h
    · subst h; simp
    · have : 0 < ∑ v, n v := by
        by_contra hc
        apply h
        ext v
        have := Finset.single_le_sum (f := fun v => n v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
        simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr this]; simp
  | succ m ih =>
    intro n
    rw [coeff_start_succ, add_mul, ih, Finset.sum_mul]
    have h1 : ∀ x : V, (if n x = 0 then 0 else cf (n - Finsupp.single x 1) (start V m)) * ∏ v, ((n v).factorial : ℝ)
        = n x * (m.descFactorial (∑ v, n v - 1) : ℝ) := by
      intro x
      split_ifs with h
      · simp [h]
      · have h2 : ∑ v, (n - Finsupp.single x 1 : V →₀ ℕ) v = ∑ v, n v - 1 := by
          have := sum_back x x n h
          simp only [back, Finsupp.add_apply, Finset.sum_add_distrib] at this
          have h3 : ∑ v, (Finsupp.single x 1 : V →₀ ℕ) v = 1 := by simp [Finsupp.single_apply]
          omega
        rw [prod_factorial_sub n x h, ← h2, ← ih]; ring
    rw [Finset.sum_congr rfl fun x _ => h1 x, ← Finset.sum_mul, ← Nat.cast_sum]
    rcases Nat.eq_zero_or_pos (∑ v, n v) with h | h
    · rw [h]; simp
    · obtain ⟨k, hk⟩ : ∃ k, ∑ v, n v = k + 1 := ⟨∑ v, n v - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, descFactorial_step]; push_cast; ring

/-! ### The matrix of the step -/

variable (t : V → V → ℝ) (μ U : V → ℝ)

/-- The components of the `N`-particle part of a polynomial in the orthonormal basis. -/
noncomputable def vec (N : ℕ) (f : MvPolynomial V ℝ) : Conf V N → ℝ := fun n => cf (toF n.1) f * wt n.1

/-- The matrix of the step in the orthonormal basis of the `N`-particle sector. -/
noncomputable def stepM (N : ℕ) (ε : ℝ) : Matrix (Conf V N) (Conf V N) ℝ := fun n m => vec N (T t μ U ε (poly (Pi.single m 1))) n

lemma vec_poly {N : ℕ} (φ : Conf V N → ℝ) : vec N (poly φ) = φ := by
  funext n
  rw [vec, coeff_poly, div_mul_cancel₀ _ (wt_pos _).ne']

lemma poly_eq_sum {N : ℕ} (φ : Conf V N → ℝ) : poly φ = ∑ m : Conf V N, φ m • poly (Pi.single m 1) := by
  have h : ∀ m : Conf V N, poly (Pi.single m (1 : ℝ)) = monomial (toF m.1) (1 / wt m.1) := by
    intro m
    rw [poly, Finset.sum_eq_single m]
    · simp
    · intro n _ hn; simp [hn]
    · simp
  rw [poly]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [h, smul_monomial, smul_eq_mul, mul_one_div]

variable {t μ U} (h0 : ∀ x y, 0 ≤ t x y)
include h0

lemma vec_T {N m : ℕ} (hN : N ≤ m) {ε : ℝ} (hε : Small μ U m ε) (f : MvPolynomial V ℝ) :
    vec N (T t μ U ε f) = (stepM t μ U N ε).mulVec (vec N f) := by
  have hz : ∀ n : Conf V N, cf (toF n.1) (T t μ U ε f) = cf (toF n.1) (T t μ U ε (poly (vec N f))) := by
    intro n
    have e : ∀ k : V →₀ ℕ, ∑ x, k x = N → cf k (f - poly (vec N f)) = 0 := by
      intro k hk
      obtain ⟨c, rfl⟩ := exists_conf k hk
      rw [cf_sub, coeff_poly, vec, mul_div_cancel_right₀ _ (wt_pos _).ne', sub_self]
    have a1 := T_pos h0 hN hε (f - poly (vec N f)) (fun k hk => (e k hk).ge) (toF n.1) n.2
    have a2 := T_pos h0 hN hε (-(f - poly (vec N f))) (fun k hk => by
      have := e k hk
      rw [← neg_one_smul ℝ, cf_smul, this, smul_zero]) (toF n.1) n.2
    rw [map_neg, ← neg_one_smul ℝ, cf_smul, smul_eq_mul] at a2
    rw [map_sub, cf_sub] at a1 a2
    linarith
  funext n
  rw [vec, hz n, poly_eq_sum, map_sum, cf_sum, Finset.sum_mul]
  simp only [Matrix.mulVec, dotProduct, stepM]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, cf_smul, smul_eq_mul]
  simp only [vec]
  ring

lemma vec_pow {N m : ℕ} (hN : N ≤ m) {ε : ℝ} (hε : Small μ U m ε) (f : MvPolynomial V ℝ) (k : ℕ) :
    vec N ((T t μ U ε ^ k) f) = (stepM t μ U N ε ^ k).mulVec (vec N f) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, vec_T h0 hN hε, ih, Matrix.mulVec_mulVec, ← pow_succ']

omit h0

/-- The rate of change of the matrix of the step at `ε = 0` is `-H`. -/
lemma stepM_deriv (hU : ∀ x, 0 ≤ U x) (N : ℕ) (n m : Conf V N) :
    Tendsto (fun ε : ℝ => ε⁻¹ * (stepM t μ U N ε n m - (1 : Matrix (Conf V N) (Conf V N) ℝ) n m)) (𝓝[>] 0) (𝓝 (-ham t μ U N n m)) := by
  have h1 := (T_deriv (t := t) (μ := μ) (U := U) (poly (Pi.single m (1 : ℝ))) (toF n.1)).mul_const (wt n.1)
  have h2 : gen t μ U (poly (Pi.single m (1 : ℝ))) (toF n.1) * wt n.1 = -ham t μ U N n m := by
    rw [gen_poly, div_mul_cancel₀ _ (wt_pos _).ne']
    congr 1
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  rw [h2] at h1
  refine h1.tendsto_slope_zero_right.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  rw [zero_add, smul_eq_mul, ← coeff_T hU ε hε.le]
  congr 1
  simp only [numVal_zero, hopPart_zero, Module.End.one_apply, one_mul]
  rw [coeff_poly, div_mul_cancel₀ _ (wt_pos _).ne', stepM, vec, Matrix.one_apply, Pi.single_apply]

open scoped Matrix.Norms.Operator in
/-- `stepM (b / k) ^ k → exp (-b H)`. -/
lemma stepM_pow_tendsto [Nonempty V] (hU : ∀ x, 0 ≤ U x) (N : ℕ) (b : ℝ) (hb : 0 < b) :
    Tendsto (fun k : ℕ => stepM t μ U N (b / k) ^ k) atTop (𝓝 (NormedSpace.exp (-b • ham t μ U N))) := by
  refine pow_tendsto_exp ?_
  have hlim : Tendsto (fun k : ℕ => b / (k : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat b, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact div_pos hb (show (0 : ℝ) < k by exact_mod_cast hk)
  refine tendsto_pi_nhds.mpr fun n => tendsto_pi_nhds.mpr fun m => ?_
  have h1 := ((stepM_deriv (t := t) (μ := μ) (U := U) hU N n m).comp hlim).const_mul b
  have h2 : b * -ham t μ U N n m = (-b • ham t μ U N) n m := by rw [Matrix.smul_apply, smul_eq_mul]; ring
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [Function.comp, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, inv_div]
  field_simp

end BoseConvex

namespace BoseHubbard
open BoseConvex

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vector with the components `1 / √(∏ x, (n x)!)`. -/
noncomputable def chi (N : ℕ) : Conf V N → ℝ := fun n => 1 / √(∏ x, ((n.1 x).factorial : ℝ))

/-- `⟨χ_N, exp (-b H_N) χ_N⟩`. -/
noncomputable def heat (t : V → V → ℝ) (μ U : V → ℝ) (N : ℕ) (b : ℝ) : ℝ :=
  ∑ n : Conf V N, ∑ m : Conf V N, chi N n * NormedSpace.exp (-b • ham t μ U N) n m * chi N m

lemma S_eq_vec (N : ℕ) (f : MvPolynomial V ℝ) : S N f = ∑ n : Conf V N, chi N n * vec N f n := by
  refine Finset.sum_congr rfl fun n _ => ?_
  change _ = 1 / wt n.1 * (cf (toF n.1) f * wt n.1)
  have := (wt_pos n.1).ne'
  field_simp

lemma vec_start (N m : ℕ) : vec N (start V m) = fun n => (m.descFactorial N : ℝ) * chi N n := by
  funext n
  have h1 := start_value m (toF n.1)
  have h2 : wt n.1 * wt n.1 = ∏ x, ((n.1 x).factorial : ℝ) := Real.mul_self_sqrt (Finset.prod_nonneg fun x _ => Nat.cast_nonneg _)
  have h3 := (wt_pos n.1).ne'
  simp only [toF_apply] at h1
  rw [n.2, ← h2] at h1
  change cf (toF n.1) (start V m) * wt n.1 = _ * (1 / wt n.1)
  rw [← h1]
  field_simp

/-- The sums over the sectors of the iterates converge to the finite-time quantity. -/
lemma S_tendsto [Nonempty V] {t : V → V → ℝ} {μ U : V → ℝ} (h0 : ∀ x y, 0 ≤ t x y) (hU : ∀ x, 0 ≤ U x) {N m : ℕ} (hN : N ≤ m) (b : ℝ) (hb : 0 < b) :
    Tendsto (fun k : ℕ => S N ((T t μ U (b / k) ^ k) (start V m))) atTop (𝓝 (m.descFactorial N * heat t μ U N b)) := by
  have hlim : Tendsto (fun k : ℕ => b / (k : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat b, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact div_pos hb (show (0 : ℝ) < k by exact_mod_cast hk)
  have h1 := stepM_pow_tendsto (t := t) (μ := μ) (U := U) hU N b hb
  have h2 : Tendsto (fun k : ℕ => ∑ n : Conf V N, ∑ l : Conf V N, chi N n * (stepM t μ U N (b / k) ^ k) n l * (m.descFactorial N * chi N l)) atTop
      (𝓝 (∑ n : Conf V N, ∑ l : Conf V N, chi N n * NormedSpace.exp (-b • ham t μ U N) n l * (m.descFactorial N * chi N l))) := by
    refine tendsto_finset_sum _ fun n _ => tendsto_finset_sum _ fun l _ => ?_
    exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h1 n) l).const_mul _).mul_const _
  have h3 : ∑ n : Conf V N, ∑ l : Conf V N, chi N n * NormedSpace.exp (-b • ham t μ U N) n l * (m.descFactorial N * chi N l)
      = m.descFactorial N * heat t μ U N b := by
    simp only [heat, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun l _ => by ring
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [hlim.eventually (small_eventually μ U m)] with k hk
  rw [S_eq_vec, vec_pow h0 hN hk, vec_start]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- **The inequality at every imaginary time**: `N d_N(b)² ≥ (N + 1) d_{N-1}(b) d_{N+1}(b)` with `d_N(b) = ⟨χ_N, exp (-b H_N) χ_N⟩`, for symmetric or
non-symmetric nonnegative hopping amplitudes, `U ≥ 0`, `N ≥ 1`, `b ≥ 0`. -/
theorem finite_time [Nonempty V] (t : V → V → ℝ) (μ U : V → ℝ) (h0 : ∀ x y, 0 ≤ t x y) (hU : ∀ x, 0 ≤ U x) (N : ℕ) (hN : 1 ≤ N) (b : ℝ) (hb : 0 ≤ b) :
    ((N : ℝ) + 1) * (heat t μ U (N - 1) b * heat t μ U (N + 1) b) ≤ N * heat t μ U N b ^ 2 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  -- positive times first
  have key : ∀ b : ℝ, 0 < b → ((M : ℝ) + 2) * (heat t μ U M b * heat t μ U (M + 2) b) ≤ (M + 1) * heat t μ U (M + 1) b ^ 2 := by
    intro b hb
    have hlim : Tendsto (fun k : ℕ => b / (k : ℝ)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat b, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with k hk
      exact div_pos hb (show (0 : ℝ) < k by exact_mod_cast hk)
    have step : ∀ m, M + 2 ≤ m → ((M : ℝ) + 2) * ((m.descFactorial M * heat t μ U M b) * (m.descFactorial (M + 2) * heat t μ U (M + 2) b))
        ≤ (M + 1) * (m.descFactorial (M + 1) * heat t μ U (M + 1) b) ^ 2 := by
      intro m hm
      refine le_of_tendsto_of_tendsto (((S_tendsto h0 hU (N := M) (m := m) (by omega) b hb).mul
        (S_tendsto h0 hU (N := M + 2) (m := m) hm b hb)).const_mul ((M : ℝ) + 2))
        (((S_tendsto h0 hU (N := M + 1) (m := m) (by omega) b hb).pow 2).const_mul ((M : ℝ) + 1)) ?_
      filter_upwards [hlim.eventually (small_eventually μ U m)] with k hk
      have hstart := start_coeff (V := V) m
      have good : ∀ j : ℕ, Stable ((T t μ U (b / k) ^ j) (start V m)) ∧ DegLe m ((T t μ U (b / k) ^ j) (start V m)) := by
        intro j
        induction j with
        | zero => exact ⟨by simpa using start_stable m, fun n hn => by simpa using (hstart n).2.2 hn⟩
        | succ j ih => rw [pow_succ', Module.End.mul_apply]; exact T_stable h0 hk _ ih
      have hpos : ∀ K : ℕ, Pos K ((T t μ U (b / k) ^ k) (start V m)) := by
        intro K
        rcases Nat.lt_or_ge m K with h | h
        · intro n hn
          exact le_of_eq ((good k).2 n (by omega)).symm
        · exact iterate_pos _ (fun f hf => T_pos h0 h hk f hf) k _ fun n _ => (hstart n).1
      have hc : ∀ K, 0 ≤ (aeval (fun _ : V => (Polynomial.X : Polynomial ℝ)) ((T t μ U (b / k) ^ k) (start V m))).coeff K := fun K => by
        rw [coeff_diag]; exact Finset.sum_nonneg fun c _ => hpos K _ c.2
      have := newton2 _ hc (fun z hz => by rw [aeval_diag]; exact (good k).1 _ fun _ => hz) M
      rwa [coeff_diag, coeff_diag, coeff_diag] at this
    -- the factors `m! / (m - M)!` drop out as `m → ∞`
    set X := ((M : ℝ) + 2) * (heat t μ U M b * heat t μ U (M + 2) b) with hX
    set Y := ((M : ℝ) + 1) * heat t μ U (M + 1) b ^ 2 with hY
    have bound : ∀ j : ℕ, 1 ≤ j → (j : ℝ) * X ≤ (j + 1) * Y := by
      intro j hj
      have h := step (M + 1 + j) (by omega)
      have hD : (0 : ℝ) < (M + 1 + j).descFactorial M := by exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
      have e1 : ((M + 1 + j).descFactorial (M + 1) : ℝ) = (j + 1) * (M + 1 + j).descFactorial M := by
        rw [Nat.descFactorial_succ, show M + 1 + j - M = j + 1 by omega]; push_cast; ring
      have e2 : ((M + 1 + j).descFactorial (M + 2) : ℝ) = j * ((j + 1) * (M + 1 + j).descFactorial M) := by
        rw [show M + 2 = (M + 1) + 1 from rfl, Nat.descFactorial_succ, show M + 1 + j - (M + 1) = j by omega]; push_cast; rw [e1]
      rw [e1, e2] at h
      have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      refine le_of_mul_le_mul_left ?_ (mul_pos (mul_pos hD hD) hj0)
      rw [hX, hY]
      nlinarith [h]
    by_contra hc
    have hc : 0 < X - Y := sub_pos.mpr (not_le.mp hc)
    obtain ⟨j, hj⟩ := exists_nat_gt (Y / (X - Y))
    rw [div_lt_iff₀ hc] at hj
    have h1 := bound (j + 1) (by omega)
    push_cast at h1
    nlinarith
  rcases hb.eq_or_lt with rfl | hb
  · -- continuity at `b = 0`
    have cont : ∀ K, ContinuousAt (heat t μ U K) 0 := by
      intro K
      have h1 : Continuous fun b : ℝ => NormedSpace.exp (-b • ham t μ U K) := by
        open scoped Matrix.Norms.Operator in
        exact NormedSpace.exp_continuous.comp (by fun_prop)
      have h2 : ∀ n m, Continuous fun b : ℝ => NormedSpace.exp (-b • ham t μ U K) n m := fun n m => (continuous_apply m).comp ((continuous_apply n).comp h1)
      refine Continuous.continuousAt ?_
      unfold heat
      exact continuous_finset_sum _ fun n _ => continuous_finset_sum _ fun m _ => ((continuous_const.mul (h2 n m)).mul continuous_const)
    have l1 := (((cont M).mul (cont (M + 2))).const_mul ((M : ℝ) + 2)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have l2 := (((cont (M + 1)).pow 2).const_mul ((M : ℝ) + 1)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have := le_of_tendsto_of_tendsto l1 l2 (by filter_upwards [eventually_mem_nhdsWithin] with b hb using key b hb)
    push_cast
    rw [show (M : ℝ) + 1 + 1 = M + 2 by ring]
    exact this
  · have := key b hb
    push_cast
    rw [show (M : ℝ) + 1 + 1 = M + 2 by ring]
    exact this

end BoseHubbard
