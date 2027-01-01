import PairOrder.Nodal.Number

/-!
# The theorem: pair order of the projected d-wave state with node lines at every mean doping
-/

open Finset Complex

namespace PairOrder.Nodal

/-- The average of a pair creator gives pair correlations. -/
theorem mean_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) {ψ : H}
    (hψ : ψ ≠ 0) : mean A ψ ^ 2 ≤ mean (A * star A) ψ := by
  have n0 : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  rw [mean, mean, re_inner_mul_star, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have a : |(inner ℂ ψ (A ψ)).re| ≤ ‖star A ψ‖ * ‖ψ‖ := by
    have : inner ℂ ψ (A ψ) = inner ℂ (star A ψ) ψ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rw [this]; exact (abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have b : (inner ℂ ψ (A ψ)).re ^ 2 ≤ (‖star A ψ‖ * ‖ψ‖) ^ 2 := by rw [← sq_abs]; gcongr
  calc _ ≤ (‖star A ψ‖ * ‖ψ‖) ^ 2 * ‖ψ‖ ^ 2 := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
/-- **Pair order of the projected d-wave state with node lines, every mean doping `0 < δ < 1`, every band.** -/
theorem nodal_order : NodalOrder := by
  intro δ hδ hδ1 lam h0
  set Z : ℝ := max 1 (Real.exp (Real.log (8 / lam) / δ)) with hZ
  have Z1 : 1 ≤ Z := le_max_left _ _
  set K : ℝ := 64 * 10 ^ 16 * Z ^ 2 / lam ^ 2 with hK
  have K0 : 0 < K := by positivity
  set b : ℝ := (1 - δ) / 4 with hb
  have b0 : 0 < b := by rw [hb]; linarith
  set w : ℝ := min (b / 2) (b ^ 2 / (4 * K)) with hw
  have w0 : 0 < w := lt_min (by positivity) (by positivity)
  have wb : w + √(w * K) ≤ b := by
    have a1 : w ≤ b / 2 := min_le_left _ _
    have a2 : w * K ≤ (b / 2) ^ 2 := by
      have : w ≤ b ^ 2 / (4 * K) := min_le_right _ _
      calc w * K ≤ b ^ 2 / (4 * K) * K := by gcongr
        _ = (b / 2) ^ 2 := by field_simp; ring
    have a3 : √(w * K) ≤ b / 2 := (Real.sqrt_le_sqrt a2).trans (by rw [Real.sqrt_sq (by positivity)])
    linarith
  have l4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set ε : ℝ := lam * Real.exp (-(Real.log 4 / w)) with hε
  have ε0 : 0 < ε := by positivity
  refine ⟨ε, ε0, b / Z, by positivity, 2000, fun L hL hev D ξ hD hE H _ _ _ _ c vac he => ?_⟩
  have L0 : 0 < L := by omega
  refine ⟨exists_fugacity he hD h0 hE L0 hev hδ hδ1, fun z hz hm => ?_⟩
  have zZ : z ≤ Z := fugacity_le he hD h0 hE L0 hev hδ hz hm
  have l2 : (0 : ℝ) < (L : ℝ) ^ 2 := by have : (0 : ℝ) < L := by exact_mod_cast L0
                                        positivity
  have Wp : 0 < ‖projected c vac D ξ z‖ ^ 2 := lt_of_lt_of_le (by positivity) (norm_ge he hD h0 hE L0 hev hz)
  have or := order_at he hD h0 hE hL hz ε0
  set ψ := projected c vac D ξ z with hψ
  set W := ‖ψ‖ ^ 2 with hW
  set A := pairOp c D ξ ε with hA
  have hψ0 : ψ ≠ 0 := fun h => by rw [hW, h, norm_zero] at Wp; norm_num at Wp
  have nn : (inner ℂ ψ (number c ψ)).re = (1 - δ) * L ^ 2 * W := by
    rw [← hm, mean, ← hW]; field_simp
  -- the number of momenta left out
  have cnt : (#{q | bcsU D ξ q < ε} : ℝ) ≤ w * L ^ 2 := by
    have t0 : 0 < 2 * Real.exp (-(Real.log 4 / w)) := by positivity
    have t2 : 2 * Real.exp (-(Real.log 4 / w)) < 2 := by
      have : Real.exp (-(Real.log 4 / w)) < 1 := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (by positivity))
      linarith
    have a := count_le L0 t0 t2 (univ.filter fun q => bcsU D ξ q < ε) fun q hq => by
      have hq' : bcsU D ξ q < ε := (mem_filter.mp hq).2
      have u := (uv_facts (ξ := ξ) L0 hD h0 hE q).2.2.1
      change lam / 2 * dist q ≤ _ at u
      have : lam / 2 * dist q ≤ lam / 2 * (2 * Real.exp (-(Real.log 4 / w))) := by
        refine u.trans (hq'.le.trans (le_of_eq (by rw [hε]; ring)))
      exact le_of_mul_le_mul_left this (by positivity)
    have e : Real.log (2 / (2 * Real.exp (-(Real.log 4 / w)))) = Real.log 4 / w := by
      rw [div_mul_cancel_left₀ two_ne_zero, Real.log_inv, Real.log_exp, neg_neg]
    rw [e, div_div_cancel₀ l4.ne'] at a
    exact a
  have rest : (#{q | bcsU D ξ q < ε} : ℝ) + √((#{q | bcsU D ξ q < ε} : ℝ) * (64 * 10 ^ 16 * max 1 z ^ 2 / lam ^ 2 * L ^ 2)) ≤ b * L ^ 2 := by
    have k1 : 64 * 10 ^ 16 * max 1 z ^ 2 / lam ^ 2 ≤ K := by
      have : max 1 z ≤ Z := max_le Z1 zZ
      have m0 : 0 ≤ max 1 z := zero_le_one.trans (le_max_left _ _)
      rw [hK]; gcongr
    have k2 : √((#{q | bcsU D ξ q < ε} : ℝ) * (64 * 10 ^ 16 * max 1 z ^ 2 / lam ^ 2 * L ^ 2)) ≤ √(w * K) * L ^ 2 := by
      have s : √(w * K) * (L : ℝ) ^ 2 = √(w * K * ((L : ℝ) ^ 2) ^ 2) := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ w * K) (((L : ℝ) ^ 2) ^ 2), Real.sqrt_sq l2.le]
      rw [s]
      refine Real.sqrt_le_sqrt ?_
      calc _ ≤ (w * L ^ 2) * (K * L ^ 2) := by gcongr
        _ = _ := by ring
    calc _ ≤ w * L ^ 2 + √(w * K) * L ^ 2 := add_le_add cnt k2
      _ = (w + √(w * K)) * L ^ 2 := by ring
      _ ≤ _ := by gcongr
  have main : b * L ^ 2 * W ≤ z * (inner ℂ ψ (A ψ)).re := by
    have r2 := mul_le_mul_of_nonneg_left rest Wp.le
    rw [nn] at or
    have : (1 - δ) * (L : ℝ) ^ 2 * W / 2 = 2 * (b * L ^ 2 * W) := by rw [hb]; ring
    linarith
  have re0 : 0 < (inner ℂ ψ (A ψ)).re := by
    have : 0 < z * (inner ℂ ψ (A ψ)).re := lt_of_lt_of_le (by positivity) main
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hz.le (not_lt.mp h)
    linarith
  have first : b / Z * L ^ 2 ≤ mean A ψ := by
    rw [mean, ← hW, le_div_iff₀ Wp, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    refine main.trans ?_
    rw [mul_comm z]; gcongr
  refine ⟨hψ0, first, ?_⟩
  exact (pow_le_pow_left₀ (by positivity) first 2).trans (mean_sq_le A hψ0)

end PairOrder.Nodal

#print axioms PairOrder.Nodal.nodal_order
