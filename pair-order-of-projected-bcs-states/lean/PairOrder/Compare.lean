import PairOrder.Blocks
import PairOrder.Limit

/-!
# Three comparisons of weights

Forbidding some spin directions makes the weights smaller; changing the pair function costs little; two
separate groups give at least the product.
-/

open Finset

namespace PairOrder

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

section Restrict

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]
variable {c : Λ × Bool → H →L[ℂ] H} {vac : H}

/-- The mode is allowed: up electrons only on `U`, down electrons only on `D`. -/
def allowed (U D : Λ → Bool) (i : Λ × Bool) : Bool := if i.2 then U i.1 else D i.1

/-- The states without electrons in forbidden modes. -/
noncomputable def pattern (c : Λ × Bool → H →L[ℂ] H) (U D : Λ → Bool) : Submodule ℂ H :=
  ⨅ i : {i // allowed U D i = false}, LinearMap.ker (c i.1).toLinearMap

omit [Fintype Λ] [DecidableEq Λ] [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem mem_pattern {U D : Λ → Bool} {v : H} :
    v ∈ pattern c U D ↔ ∀ i, allowed U D i = false → c i v = 0 := by
  simp only [pattern, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]; rfl

variable (he : Electrons c vac) (U D : Λ → Bool)
include he

omit [FiniteDimensional ℂ H] in
theorem pattern_c {v : H} (hv : v ∈ pattern c U D) (i) : c i v ∈ pattern c U D := by
  rw [mem_pattern] at hv ⊢
  intro j hj
  rw [← ContinuousLinearMap.mul_apply, he.cc j i, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply, hv j hj, map_zero, neg_zero]

omit [FiniteDimensional ℂ H] in
theorem pattern_star {v : H} (hv : v ∈ pattern c U D) {i} (hi : allowed U D i = true) :
    star (c i) v ∈ pattern c U D := by
  have hv' := mem_pattern.mp hv
  rw [mem_pattern]
  intro j hj
  have hji : j ≠ i := by rintro rfl; rw [hi] at hj; exact Bool.noConfusion hj
  rw [he.c_star_apply, if_neg hji, hv' j hj, map_zero, zero_smul, sub_zero]

omit [FiniteDimensional ℂ H] in
theorem pattern_empt {v : H} (hv : v ∈ pattern c U D) (i) : (1 - occ c i) v ∈ pattern c U D := by
  change v - star (c i) (c i v) ∈ _
  refine Submodule.sub_mem _ hv ?_
  cases hi : allowed U D i with
  | true => exact pattern_star he U D (pattern_c he U D hv i) hi
  | false => rw [mem_pattern.mp hv i hi, map_zero]; exact Submodule.zero_mem _

theorem wt_restrict_aux (g : Λ → Λ → ℂ) (k : ℕ) :
    weight (localCreator c fun x y => if U x = true ∧ D y = true then g x y else 0) vac k
      ≤ weight (localCreator c g) vac k := by
  set R : H →L[ℂ] H := (pattern c U D).starProjection with hR
  have mem : ∀ v, R v ∈ pattern c U D := fun v => Submodule.starProjection_apply_mem _ v
  have self : ∀ v ∈ pattern c U D, R v = v := fun v hv => Submodule.starProjection_eq_self_iff.mpr hv
  have sR : star R = R := (isSelfAdjoint_starProjection (pattern c U D)).star_eq
  have r1 : ∀ i, allowed U D i = true → R * put c i = put c i * R := by
    intro i hi
    have k1 : R * put c i * R = put c i * R := by
      ext v
      exact self _ (pattern_star he U D (pattern_empt he U D (mem v) _) hi)
    have k2 : R * star (put c i) * R = star (put c i) * R := by
      ext v
      refine self _ ?_
      change star (put c i) (R v) ∈ pattern c U D
      rw [star_put_apply he]
      exact pattern_empt he U D (pattern_c he U D (mem v) _) _
    have := congrArg star k2
    rw [star_mul, star_mul, star_mul, sR, star_star, ← mul_assoc, k1] at this
    exact this.symm
  have r0 : ∀ i, allowed U D i = false → R * put c i = 0 := by
    intro i hi
    have k2 : star (put c i) * R = 0 := by
      ext v
      change star (put c i) (R v) = 0
      rw [star_put_apply he, mem_pattern.mp (mem v) i hi, map_zero]
    have := congrArg star k2
    rwa [star_mul, star_star, sR, star_zero] at this
  have rS : R * localCreator c g
      = localCreator c (fun x y => if U x = true ∧ D y = true then g x y else 0) * R := by
    rw [localCreator, localCreator, mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, pairPut, ← mul_assoc]
    cases h1 : U p.1 with
    | false => rw [r0 (p.1, true) (by simpa [allowed] using h1)]; simp
    | true =>
      rw [r1 (p.1, true) (by simpa [allowed] using h1), mul_assoc]
      cases h2 : D p.2 with
      | false => rw [r0 (p.2, false) (by simpa [allowed] using h2)]; simp
      | true => rw [r1 (p.2, false) (by simpa [allowed] using h2)]; simp [mul_assoc]
  have rv : R vac = vac := self _ (mem_pattern.mpr fun i _ => he.vac_zero i)
  have rn : ∀ n, R ((localCreator c g ^ n) vac)
      = (localCreator c (fun x y => if U x = true ∧ D y = true then g x y else 0) ^ n) vac := by
    intro n
    induction n with
    | zero => simpa using rv
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, rS,
        ContinuousLinearMap.mul_apply, ih, pow_succ', ContinuousLinearMap.mul_apply]
  have hn : ‖R‖ ≤ 1 := Submodule.starProjection_norm_le _
  rw [weight, weight, pairState, pairState, ← rn, norm_smul, norm_smul]
  gcongr
  exact (R.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)

end Restrict

/-- **Forbidding spin directions makes the weights smaller.** -/
theorem wt_restrict (U D : Λ → Bool) (g : Λ → Λ → ℂ) (k : ℕ) :
    wt (fun x y => if U x = true ∧ D y = true then g x y else 0) k ≤ wt g k :=
  wt_restrict_aux electrons_ref U D g k

theorem wt_eq_creator (g : Λ → Λ → ℂ) (k : ℕ) :
    weight (creator (ann fun i => (Fintype.equivFin (Λ × Bool) i : ℕ)) g) (EuclideanSpace.single ∅ 1) k
      = wt g k := electrons_ref.weight_creator g k

theorem wt_zero (g : Λ → Λ → ℂ) : wt g 0 = 1 := by
  rw [wt, weight, pairState_zero, electrons_ref.vac_norm, one_pow]

theorem weights_wt (g : Λ → Λ → ℂ) : Weights (wt g) where
  nonneg k := weight_nonneg _ _ _
  zero_pos := by rw [wt_zero]; exact one_pos
  down k h := weight_pos_of_succ h

theorem expo_step (K : ℝ) (hK : 0 ≤ K) (s : ℝ) (k : ℕ) :
    -K * |((k + 1 : ℕ) : ℝ) - s| ≤ -K * |(k : ℝ) - s| + K := by
  have h1 : |(k : ℝ) - s| ≤ |((k + 1 : ℕ) : ℝ) - s| + 1 := by
    have := abs_sub_abs_le_abs_sub ((k : ℝ) - s) (((k + 1 : ℕ) : ℝ) - s)
    have e : (k : ℝ) - s - (((k + 1 : ℕ) : ℝ) - s) = -1 := by push_cast; ring
    rw [e, abs_neg, abs_one] at this
    linarith
  nlinarith

/-- **Changing the pair function** by `f` moves the regularised logarithm by at most the absolute sum of `f`
divided by the volume, times a constant. -/
theorem regLog_change {K : ℝ} (hK : 0 ≤ K) (n : ℕ) (y : ℝ) {g g' : Λ → Λ → ℂ} {F : ℝ}
    (hF : ∑ x, ∑ y, ‖g' x y - g x y‖ ≤ F) :
    |regLog (wt g') K n y - regLog (wt g) K n y| ≤ √2 * Real.exp (K / 2) * F / 2 ^ n := by
  have hV : (0 : ℝ) < 2 ^ n := by positivity
  have h := (electrons_ref (Λ := Λ)).abs_log_partition_creator_sub_le g (fun x y => g' x y - g x y)
    (h := fun k : ℕ => -K * |(k : ℝ) - y * 2 ^ n|) (K := K) (expo_step K hK _) (2 ^ n)
  simp only [add_sub_cancel, partition, wt_eq_creator] at h
  rw [regLog, regLog, ← sub_div, abs_div, abs_of_pos hV]
  refine div_le_div_of_nonneg_right (h.trans ?_) hV.le
  gcongr

theorem sum_wt_le (n : ℕ) {g : Λ → Λ → ℂ} {F : ℝ} (hF : ∑ x, ∑ y, ‖g x y‖ ≤ F) :
    ∑ k ∈ range (2 ^ n + 1), wt g k ≤ Real.exp (√2 * F) := by
  have h := (electrons_ref (Λ := Λ)).abs_log_partition_creator_sub_le (fun _ _ => 0) g
    (h := fun _ : ℕ => 0) (K := 0) (fun _ => by simp) (2 ^ n)
  have h0 : ∀ k, wt (fun _ _ : Λ => (0 : ℂ)) k = if k = 0 then 1 else 0 := by
    intro k
    split_ifs with hk
    · rw [hk, wt_zero]
    · rw [wt, weight, pairState, localCreator]; simp [zero_pow hk]
  simp only [zero_add, partition, wt_eq_creator, h0, Real.exp_zero, one_mul, zero_div, mul_one] at h
  rw [sum_ite_eq' (range (2 ^ n + 1)) 0, if_pos (by simp), Real.log_one, sub_zero] at h
  have hp : 0 < ∑ k ∈ range (2 ^ n + 1), wt g k :=
    sum_pos' (fun k _ => (weights_wt g).nonneg k) ⟨0, by simp, (weights_wt g).zero_pos⟩
  rw [← Real.log_le_iff_le_exp hp]
  exact (le_abs_self _).trans (h.trans (by gcongr))

/-- **Two separate groups** give at least the product. -/
theorem regSum_blocks {K : ℝ} (hK : 0 ≤ K) (n : ℕ) (y z : ℝ) {u v t : ℕ → ℝ} (hu : Weights u)
    (hv : Weights v) (ht : ∀ k, t k = ∑ p ∈ antidiagonal k, u p.1 * v p.2) :
    regSum u K n y * regSum v K n z ≤ regSum t K (n + 1) ((y + z) / 2) := by
  set F : ℕ × ℕ → ℝ := fun p =>
    Real.exp (-K * |((p.1 + p.2 : ℕ) : ℝ) - (y + z) / 2 * 2 ^ (n + 1)|) * (u p.1 * v p.2) with hF
  have hF0 : ∀ p, 0 ≤ F p := fun p =>
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (hu.nonneg _) (hv.nonneg _))
  have e1 : regSum t K (n + 1) ((y + z) / 2)
      = ∑ k ∈ range (2 ^ (n + 1) + 1), ∑ p ∈ antidiagonal k, F p := by
    refine sum_congr rfl fun k _ => ?_
    rw [ht, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [← mem_antidiagonal.mp hp]
  have e2 : regSum u K n y * regSum v K n z
      ≤ ∑ p ∈ range (2 ^ n + 1) ×ˢ range (2 ^ n + 1), F p := by
    rw [regSum, regSum, sum_mul_sum, ← sum_product']
    refine sum_le_sum fun p _ => ?_
    beta_reduce
    have h1 : Real.exp (-K * |(p.1 : ℝ) - y * 2 ^ n|) * Real.exp (-K * |(p.2 : ℝ) - z * 2 ^ n|)
        ≤ Real.exp (-K * |((p.1 + p.2 : ℕ) : ℝ) - (y + z) / 2 * 2 ^ (n + 1)|) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have e : ((p.1 + p.2 : ℕ) : ℝ) - (y + z) / 2 * 2 ^ (n + 1)
          = ((p.1 : ℝ) - y * 2 ^ n) + ((p.2 : ℝ) - z * 2 ^ n) := by push_cast; ring
      rw [e]
      nlinarith [abs_add_le ((p.1 : ℝ) - y * 2 ^ n) ((p.2 : ℝ) - z * 2 ^ n)]
    calc _ = Real.exp (-K * |(p.1 : ℝ) - y * 2 ^ n|) * Real.exp (-K * |(p.2 : ℝ) - z * 2 ^ n|)
          * (u p.1 * v p.2) := by ring
      _ ≤ F p := mul_le_mul_of_nonneg_right h1 (mul_nonneg (hu.nonneg _) (hv.nonneg _))
  refine e2.trans ?_
  rw [e1, ← sum_fiberwise_of_maps_to (s := range (2 ^ n + 1) ×ˢ range (2 ^ n + 1))
    (t := range (2 ^ (n + 1) + 1)) (g := fun p : ℕ × ℕ => p.1 + p.2) (by
      intro p hp
      simp only [mem_product, mem_range] at hp ⊢
      rw [pow_succ]; omega)]
  refine sum_le_sum fun k _ => sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => hF0 p
  intro p hp
  simpa using (mem_filter.mp hp).2

/-- One pair on two sites has weight one half. -/
theorem wt_single {x₀ y₀ : Λ} (h : x₀ ≠ y₀) {g : Λ → Λ → ℂ} (hg : ∀ x y, (x, y) ≠ (x₀, y₀) → g x y = 0) :
    wt g 1 = ‖g x₀ y₀‖ ^ 2 / 2 := by
  have he := electrons_ref (Λ := Λ)
  rw [wt, weight]
  set c := ann fun i => (Fintype.equivFin (Λ × Bool) i : ℕ)
  set vac : EuclideanSpace ℂ (Finset (Λ × Bool)) := EuclideanSpace.single ∅ 1
  have e1 : pairState (localCreator c g) vac 1 = (√2)⁻¹ • g x₀ y₀ • pairPut c x₀ y₀ vac := by
    rw [pairState, localCreator, sum_eq_single (x₀, y₀)
      (fun p _ hp => by rw [hg p.1 p.2 hp, zero_smul]) (by simp)]
    simp
  have cz : ∀ i, c i vac = 0 := he.vac_zero
  have e2 : pairPut c x₀ y₀ vac = star (c (x₀, true)) (star (c (y₀, false)) vac) := by
    have q1 : put c (y₀, false) vac = star (c (y₀, false)) vac := by
      change star (c (y₀, false)) (vac - star (c (y₀, true)) (c (y₀, true) vac)) = _
      rw [cz, map_zero, sub_zero]
    change put c (x₀, true) (put c (y₀, false) vac) = _
    rw [q1]
    change star (c (x₀, true)) (star (c (y₀, false)) vac
      - star (c (x₀, false)) (c (x₀, false) (star (c (y₀, false)) vac))) = _
    rw [he.c_star_apply, if_neg (by simp [h]), cz]; simp
  have nn : ∀ i (v : EuclideanSpace ℂ (Finset (Λ × Bool))), c i v = 0 → ‖star (c i) v‖ ^ 2 = ‖v‖ ^ 2 := by
    intro i v hv
    have := he.normSq_add i v
    rw [hv, norm_zero] at this; linarith
  have e3 : ‖pairPut c x₀ y₀ vac‖ ^ 2 = 1 := by
    rw [e2, nn _ _ (by rw [he.c_star_apply, if_neg (by simp), cz]; simp), nn _ _ (cz _), he.vac_norm, one_pow]
  have e4 : ((√2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [e1, norm_smul, norm_smul, mul_pow, mul_pow, e3, Real.norm_eq_abs, sq_abs, e4]
  ring

end PairOrder
