import PairOrder.Nodal.Waves
import PairOrder.Nodal.Bcs

/-!
# Electrons in momentum space, and the numbers `u_p`, `v_p`
-/

open Finset Complex

namespace PairOrder.Nodal

section Numbers

variable {L : ℕ}

theorem phA_pow (hL : 0 < L) (q : Site L) : phA q ^ L = -1 := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [phA, ← exp_nat_mul, ← exp_pi_mul_I, exp_eq_exp_iff_exists_int]
  refine ⟨(q.1 : ℕ) + (q.2 : ℕ), ?_⟩
  simp only [mom₁, mom₂]; push_cast; field_simp; ring

theorem phB_pow (hL : 0 < L) (q : Site L) : phB q ^ L = -1 := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [phB, ← exp_nat_mul, ← exp_pi_mul_I, exp_eq_exp_iff_exists_int]
  refine ⟨(q.1 : ℕ) - (q.2 : ℕ) - 1, ?_⟩
  simp only [mom₁, mom₂]; push_cast; field_simp; ring

/-- No allowed momentum lies on a node line. -/
theorem cos_ne (hL : 0 < L) (q : Site L) : Real.cos (mom₁ q) - Real.cos (mom₂ q) ≠ 0 := by
  intro h
  have h1 := norm_ph_mul q
  rw [h, abs_zero, mul_zero] at h1
  rcases mul_eq_zero.mp h1 with h2 | h2
  · have := phA_pow hL q
    rw [sub_eq_zero.mp (norm_eq_zero.mp h2), one_pow] at this; norm_num at this
  · have := phB_pow hL q
    rw [sub_eq_zero.mp (norm_eq_zero.mp h2), one_pow] at this; norm_num at this

variable {D lam : ℝ} {ξ : Site L → ℝ}

theorem ratio_sq (hL : 0 < L) (hD : 0 < D) (q : Site L) : 0 < energy D ξ q ∧
    1 - (ξ q / energy D ξ q) ^ 2 = (gap D q / energy D ξ q) ^ 2 := by
  have g0 : gap D q ≠ 0 := mul_ne_zero hD.ne' (cos_ne hL q)
  have p : 0 < ξ q ^ 2 + gap D q ^ 2 := by positivity
  have e0 : 0 < energy D ξ q := Real.sqrt_pos.mpr p
  refine ⟨e0, ?_⟩
  have s : energy D ξ q ^ 2 = ξ q ^ 2 + gap D q ^ 2 := Real.sq_sqrt p.le
  rw [div_pow, div_pow]; field_simp; linarith

theorem uv_facts (hL : 0 < L) (hD : 0 < D) (h0 : 0 < lam) (hE : ∀ q, lam * energy D ξ q ≤ D) (q : Site L) :
    bcsU D ξ q ^ 2 + bcsV D ξ q ^ 2 = 1 ∧ 0 < bcsU D ξ q ∧
      lam / 2 * |Real.cos (mom₁ q) - Real.cos (mom₂ q)| ≤ bcsU D ξ q ∧
      lam / 2 * |Real.cos (mom₁ q) - Real.cos (mom₂ q)| ≤ |bcsV D ξ q| := by
  obtain ⟨e0, hx⟩ := ratio_sq (ξ := ξ) hL hD q
  set x := ξ q / energy D ξ q with hxdef
  have g0 : gap D q ≠ 0 := mul_ne_zero hD.ne' (cos_ne hL q)
  have g1 : 0 < (gap D q / energy D ξ q) ^ 2 := by positivity
  have hx1 : |x| < 1 := by rw [← sq_lt_one_iff_abs_lt_one]; linarith
  rw [abs_lt] at hx1
  have sg : |Real.sign (gap D q)| = 1 := by
    rcases lt_or_gt_of_ne g0 with h | h
    · rw [Real.sign_of_neg h]; norm_num
    · rw [Real.sign_of_pos h]; norm_num
  have vabs : |bcsV D ξ q| = √((1 - x) / 2) := by
    rw [bcsV, abs_mul, sg, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have v2 : bcsV D ξ q ^ 2 = (1 - x) / 2 := by rw [← sq_abs, vabs, Real.sq_sqrt (by linarith)]
  have u2 : bcsU D ξ q ^ 2 = (1 + x) / 2 := by rw [bcsU, Real.sq_sqrt (by linarith)]
  have key : (lam / 2 * |Real.cos (mom₁ q) - Real.cos (mom₂ q)|) ^ 2 ≤ (1 - x ^ 2) / 4 := by
    have a : lam ^ 2 ≤ (D / energy D ξ q) ^ 2 := by
      have : lam ≤ D / energy D ξ q := by rw [le_div_iff₀ e0]; exact hE q
      gcongr
    have b : (gap D q / energy D ξ q) ^ 2 = (D / energy D ξ q) ^ 2 * (Real.cos (mom₁ q) - Real.cos (mom₂ q)) ^ 2 := by
      rw [gap]; ring
    rw [hx, b, mul_pow, sq_abs]
    nlinarith [sq_nonneg (Real.cos (mom₁ q) - Real.cos (mom₂ q))]
  refine ⟨by rw [u2, v2]; ring, Real.sqrt_pos.mpr (by rw [← hxdef]; linarith), ?_, ?_⟩
  · refine Real.le_sqrt_of_sq_le (key.trans ?_)
    rw [← hxdef]; nlinarith [hx1.1, hx1.2]
  · rw [vabs]; refine Real.le_sqrt_of_sq_le (key.trans ?_)
    nlinarith [hx1.1, hx1.2]

/-- The label of `-p`. -/
def neg (q : Site L) : Site L :=
  (⟨(L - (q.1 : ℕ)) % L, Nat.mod_lt _ (by have := q.1.2; omega)⟩, ⟨L - 1 - (q.2 : ℕ), by have := q.2.2; omega⟩)

theorem wave_neg (hL : 0 < L) (q x : Site L) : wave (neg q) x = starRingEnd ℂ (wave q x) := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have h1 := q.1.2
  have h2 := q.2.2
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ((((L - (q.1 : ℕ)) % L : ℕ)) : ℤ) = L - (q.1 : ℕ) + L * k := by
    refine ⟨-(((L - (q.1 : ℕ)) / L : ℕ) : ℤ), ?_⟩
    have := Nat.mod_add_div (L - (q.1 : ℕ)) L
    have h3 : ((L - (q.1 : ℕ) : ℕ) : ℤ) = L - (q.1 : ℕ) := by omega
    rw [← h3]; push_cast at this ⊢
    have t : (((L - (q.1 : ℕ)) % L + L * ((L - (q.1 : ℕ)) / L) : ℕ) : ℤ) = ((L - (q.1 : ℕ) : ℕ) : ℤ) := by rw [this]
    push_cast at t; linarith
  have hk' : ((((L - (q.1 : ℕ)) % L : ℕ)) : ℂ) = L - (q.1 : ℕ) + L * k := by
    have := congrArg (fun t : ℤ => (t : ℂ)) hk
    simpa only [Int.cast_natCast, Int.cast_add, Int.cast_sub, Int.cast_mul] using this
  have h4 : ((L - 1 - (q.2 : ℕ) : ℕ) : ℂ) = L - 1 - (q.2 : ℕ) := by
    have : ((L - 1 - (q.2 : ℕ) : ℕ) : ℤ) = L - 1 - (q.2 : ℕ) := by omega
    exact_mod_cast congrArg (fun t : ℤ => (t : ℂ)) this
  rw [wave, wave, map_mul, map_inv₀, map_natCast, ← exp_conj, map_mul, conj_I, conj_ofReal]
  congr 1
  refine exp_eq_exp_iff_exists_int.mpr ⟨(1 + k) * (x.1 : ℕ) + (x.2 : ℕ), ?_⟩
  simp only [mom₁, mom₂, neg]; push_cast
  rw [hk', h4]; field_simp; ring

theorem cos_neg (hL : 0 < L) (q : Site L) :
    (Real.cos (mom₁ (neg q)) - Real.cos (mom₂ (neg q))) ^ 2 = (Real.cos (mom₁ q) - Real.cos (mom₂ q)) ^ 2 := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have h1 := q.1.2
  have h2 := q.2.2
  have a2 : Real.cos (mom₂ (neg q)) = Real.cos (mom₂ q) := by
    have h4 : ((L - 1 - (q.2 : ℕ) : ℕ) : ℝ) = L - 1 - (q.2 : ℕ) := by
      have : ((L - 1 - (q.2 : ℕ) : ℕ) : ℤ) = L - 1 - (q.2 : ℕ) := by omega
      exact_mod_cast congrArg (fun t : ℤ => (t : ℝ)) this
    have : mom₂ (neg q) = 2 * Real.pi - mom₂ q := by
      simp only [mom₂, neg]; rw [h4]; field_simp; ring
    rw [this, Real.cos_two_pi_sub]
  have a1 : Real.cos (mom₁ (neg q)) = Real.cos (mom₁ q) := by
    by_cases h0 : (q.1 : ℕ) = 0
    · have : ((L - (q.1 : ℕ)) % L) = (q.1 : ℕ) := by rw [h0, Nat.sub_zero, Nat.mod_self]
      simp only [mom₁, neg, this]
    · have h3 : ((L - (q.1 : ℕ)) % L) = L - (q.1 : ℕ) := Nat.mod_eq_of_lt (by omega)
      have h4 : ((L - (q.1 : ℕ) : ℕ) : ℝ) = L - (q.1 : ℕ) := by rw [Nat.cast_sub h1.le]
      have : mom₁ (neg q) = 2 * Real.pi - mom₁ q := by
        simp only [mom₁, neg, h3]; rw [h4]; field_simp
      rw [this, Real.cos_two_pi_sub]
  rw [a1, a2]

end Numbers

section Operators

variable {L : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {c : Site L × Bool → H →L[ℂ] H} {vac : H}

/-- The coefficients of a mode. -/
noncomputable def coef (i : Site L × Bool) (x : Site L) : ℂ := if i.2 then starRingEnd ℂ (wave i.1 x) else wave i.1 x

theorem mode_eq (i : Site L × Bool) : mode c i = ∑ x, coef i x • c (x, i.2) := rfl

theorem star_mode (i : Site L × Bool) : star (mode c i) = ∑ x, starRingEnd ℂ (coef i x) • star (c (x, i.2)) := by
  rw [mode_eq, star_sum]; exact sum_congr rfl fun x _ => by rw [star_smul]; rfl

theorem coef_orth (hL : 0 < L) (b : Bool) (q q' : Site L) :
    ∑ x, coef (q, b) x * starRingEnd ℂ (coef (q', b) x) = if q = q' then 1 else 0 := by
  cases b
  · rw [show (if q = q' then (1 : ℂ) else 0) = if q' = q then 1 else 0 by simp only [eq_comm], ← wave_orth hL q q']
    exact sum_congr rfl fun x _ => mul_comm _ _
  · rw [← wave_orth hL q' q]
    exact sum_congr rfl fun x _ => by simp only [coef, if_true, conj_conj]

/-- **The modes obey the same anticommutation relations.** -/
theorem mode_electrons (hL : 0 < L) (he : Electrons c vac) : Electrons (mode c) vac where
  anti i j := by
    simp only [mode_eq, sum_mul, mul_sum, smul_mul_smul_comm]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_eq_zero fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_eq_zero fun y _ => ?_
    rw [mul_comm (coef j y), ← smul_add, he.anti, smul_zero]
  mixed i j := by
    rw [star_mode, mode_eq]
    simp only [sum_mul, mul_sum, smul_mul_smul_comm]
    rw [sum_comm, ← sum_add_distrib]
    have e : ∀ x, ∑ y, (coef i x * starRingEnd ℂ (coef j y)) • (c (x, i.2) * star (c (y, j.2)))
        + ∑ y, (starRingEnd ℂ (coef j y) * coef i x) • (star (c (y, j.2)) * c (x, i.2))
        = if i.2 = j.2 then (coef i x * starRingEnd ℂ (coef j x)) • (1 : H →L[ℂ] H) else 0 := by
      intro x
      rw [← sum_add_distrib]
      have t : ∀ y, (coef i x * starRingEnd ℂ (coef j y)) • (c (x, i.2) * star (c (y, j.2)))
          + (starRingEnd ℂ (coef j y) * coef i x) • (star (c (y, j.2)) * c (x, i.2))
          = if x = y then (if i.2 = j.2 then (coef i x * starRingEnd ℂ (coef j y)) • (1 : H →L[ℂ] H) else 0) else 0 := by
        intro y
        rw [mul_comm (starRingEnd ℂ (coef j y)), ← smul_add, he.mixed]
        by_cases h1 : x = y <;> by_cases h2 : i.2 = j.2 <;> simp [h1, h2]
      simp only [t, sum_ite_eq, mem_univ, if_true]
    simp only [e]
    obtain ⟨q, b⟩ := i; obtain ⟨q', b'⟩ := j
    by_cases h2 : b = b'
    · subst h2
      simp only [if_true]
      rw [← sum_smul, coef_orth hL]
      by_cases h1 : q = q'
      · rw [if_pos h1, if_pos (by rw [h1]), one_smul]
      · rw [if_neg h1, if_neg (fun h => h1 (congrArg Prod.fst h)), zero_smul]
    · simp only [if_neg h2, sum_const_zero]
      rw [if_neg (fun h => h2 (congrArg Prod.snd h))]
  vac_zero i := by simp [mode_eq, ContinuousLinearMap.sum_apply, he.vac_zero]
  vac_norm := he.vac_norm

/-- The number of electrons with one spin is the same in both descriptions. -/
theorem sum_mode (hL : 0 < L) (b : Bool) (v : H) :
    ∑ q, star (mode c (q, b)) (mode c (q, b) v) = ∑ x, star (c (x, b)) (c (x, b) v) := by
  have e : ∀ q, star (mode c (q, b)) (mode c (q, b) v)
      = ∑ x, ∑ y, (starRingEnd ℂ (coef (q, b) x) * coef (q, b) y) • star (c (x, b)) (c (y, b) v) := by
    intro q
    rw [star_mode, mode_eq, ContinuousLinearMap.sum_apply]
    refine sum_congr rfl fun x _ => ?_
    rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_sum, smul_sum]
    exact sum_congr rfl fun y _ => by rw [ContinuousLinearMap.smul_apply, map_smul, smul_smul]
  have o : ∀ x y : Site L, ∑ q : Site L, starRingEnd ℂ (coef (q, b) x) * coef (q, b) y = if x = y then 1 else 0 := by
    intro x y
    cases b
    · exact wave_orth' hL x y
    · rw [show (if x = y then (1 : ℂ) else 0) = if y = x then 1 else 0 by simp only [eq_comm], ← wave_orth' hL y x]
      exact sum_congr rfl fun q _ => by simp only [coef, if_true, conj_conj]; exact mul_comm _ _
  simp only [e]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [← sum_smul, o, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true]

end Operators

end PairOrder.Nodal
