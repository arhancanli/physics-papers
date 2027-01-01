import PairOrder.Model

/-!
# The commutator of the projected pair operators is bounded by `2 V G ^ 2`
-/

open Finset

namespace PairOrder

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Two contractions that live on the two sides of a projection: their difference is a contraction. -/
theorem norm_block_le {E M N : H →L[ℂ] H} (hE : star E = E) (hE2 : E * E = E) (h1 : E * M = M)
    (h2 : M * E = M) (h3 : E * N = 0) (h4 : N * E = 0) (hM : ‖M‖ ≤ 1) (hN : ‖N‖ ≤ 1) :
    ‖M - N‖ ≤ 1 := by
  have swap : ∀ a b : H, inner ℂ (E a) b = inner ℂ a (E b) := by
    intro a b
    conv_lhs => rw [← hE, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, ContinuousLinearMap.sub_apply]
  have i1 : inner ℂ (M v) (N v) = 0 := by
    have e1 : M v = E (M v) := by rw [← ContinuousLinearMap.mul_apply, h1]
    rw [e1, swap, ← ContinuousLinearMap.mul_apply, h3]; simp
  have i2 : inner ℂ (E v) (v - E v) = 0 := by
    rw [swap, map_sub, ← ContinuousLinearMap.mul_apply, hE2, sub_self, inner_zero_right]
  have n1 : ‖M v - N v‖ ^ 2 = ‖M v‖ ^ 2 + ‖N v‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), i1]; simp
  have n2 : ‖v‖ ^ 2 = ‖E v‖ ^ 2 + ‖v - E v‖ ^ 2 := by
    have := norm_add_sq (𝕜 := ℂ) (E v) (v - E v)
    rw [i2, add_sub_cancel] at this
    simpa using this
  have m1 : ‖M v‖ ≤ ‖E v‖ := by
    have e1 : M v = M (E v) := by rw [← ContinuousLinearMap.mul_apply, h2]
    rw [e1]
    exact (M.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hM)
  have m2 : ‖N v‖ ≤ ‖v - E v‖ := by
    have e1 : N v = N (v - E v) := by rw [map_sub, ← ContinuousLinearMap.mul_apply, h4]; simp
    rw [e1]
    exact (N.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hN)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [n1, n2]
  gcongr

/-- The creator of an up electron on `x` and a down electron on `y`, both sites empty before. -/
noncomputable def pairPut (c : Λ × Bool → H →L[ℂ] H) (x y : Λ) : H →L[ℂ] H :=
  put c (x, true) * put c (y, false)

/-- The commutator of one pair annihilator with one pair creator. -/
noncomputable def pairComm (c : Λ × Bool → H →L[ℂ] H) (p q : Λ × Λ) : H →L[ℂ] H :=
  star (pairPut c p.1 p.2) * pairPut c q.1 q.2 - pairPut c q.1 q.2 * star (pairPut c p.1 p.2)

variable {c : Λ × Bool → H →L[ℂ] H} {vac : H}

namespace Electrons

variable (he : Electrons c vac)
include he

theorem pairPut_self (x : Λ) : pairPut c x x = 0 := by
  have h1 : (1 - occ c (x, false)) * star (c (x, false)) = 0 := by
    rw [sub_mul, one_mul, he.occ_mul_star, sub_self]
  change star (c (x, true)) * (1 - occ c (x, false)) * (star (c (x, false)) * (1 - occ c (x, true))) = 0
  rw [mul_assoc, ← mul_assoc (1 - occ c (x, false)), h1, zero_mul, mul_zero]

theorem norm_pairPut_le (x y : Λ) : ‖pairPut c x y‖ ≤ 1 :=
  (norm_mul_le _ _).trans (mul_le_one₀ (he.norm_put_le _) (norm_nonneg _) (he.norm_put_le _))

theorem pairPut_mul_hole {x y s : Λ} (h : s = x ∨ s = y) :
    pairPut c x y * hole c s = pairPut c x y := by
  by_cases hxy : x = y
  · subst hxy; rw [he.pairPut_self, zero_mul]
  rcases h with rfl | rfl
  · rw [pairPut, mul_assoc, ← (he.hole_comm_put (i := (y, false)) hxy).eq, ← mul_assoc,
      he.put_mul_hole (s, true)]
  · rw [pairPut, mul_assoc, he.put_mul_hole (s, false)]

theorem hole_mul_pairPut {x y s : Λ} (h : s = x ∨ s = y) : hole c s * pairPut c x y = 0 := by
  by_cases hxy : x = y
  · subst hxy; rw [he.pairPut_self, mul_zero]
  rcases h with rfl | rfl
  · rw [pairPut, ← mul_assoc, he.hole_mul_put (s, true), zero_mul]
  · rw [pairPut, ← mul_assoc, (he.hole_comm_put (i := (x, true)) (Ne.symm hxy)).eq, mul_assoc,
      he.hole_mul_put (s, false), mul_zero]

/-- Pairs without a common site commute. -/
theorem pairComm_eq_zero {p q : Λ × Λ} (h1 : p.1 ≠ q.1) (h2 : p.2 ≠ q.2) (h3 : p.1 ≠ q.2)
    (h4 : p.2 ≠ q.1) : pairComm c p q = 0 := by
  have a1 := he.star_put_mul_put (i := (p.1, true)) (j := (q.1, true)) h1
  have a2 := he.star_put_mul_put (i := (p.2, false)) (j := (q.2, false)) h2
  have a3 := he.star_put_mul_put (i := (p.1, true)) (j := (q.2, false)) h3
  have a4 := he.star_put_mul_put (i := (p.2, false)) (j := (q.1, true)) h4
  rw [pairComm, pairPut, pairPut, star_mul, sub_eq_zero]
  set a := star (put c (p.2, false))
  set b := star (put c (p.1, true))
  set d := put c (q.1, true)
  set e := put c (q.2, false)
  calc a * b * (d * e) = a * (b * d) * e := by simp only [mul_assoc]
    _ = -(a * d * (b * e)) := by rw [a1]; simp only [mul_neg, neg_mul, mul_assoc]
    _ = -(d * (a * e) * b) := by rw [a4, a3]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
    _ = d * e * (a * b) := by rw [a2]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]

/-- Pairs with a common site: the commutator is a contraction. -/
theorem norm_pairComm_le {p q : Λ × Λ} {s : Λ} (h1 : s = p.1 ∨ s = p.2) (h2 : s = q.1 ∨ s = q.2) :
    ‖pairComm c p q‖ ≤ 1 := by
  have b1 := he.pairPut_mul_hole h1
  have b2 := he.hole_mul_pairPut h1
  have b3 := he.pairPut_mul_hole h2
  have b4 := he.hole_mul_pairPut h2
  have b1' : hole c s * star (pairPut c p.1 p.2) = star (pairPut c p.1 p.2) := by
    have := congrArg star b1
    rwa [star_mul, he.star_hole] at this
  have b2' : star (pairPut c p.1 p.2) * hole c s = 0 := by
    have := congrArg star b2
    rwa [star_mul, he.star_hole, star_zero] at this
  have n1 := he.norm_pairPut_le p.1 p.2
  have n2 := he.norm_pairPut_le q.1 q.2
  rw [← norm_star] at n1
  refine norm_block_le (he.star_hole s) (he.hole_idem s) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← mul_assoc, b1']
  · rw [mul_assoc, b3]
  · rw [← mul_assoc, b4, zero_mul]
  · rw [mul_assoc, b2', mul_zero]
  · exact (norm_mul_le _ _).trans (mul_le_one₀ n1 (norm_nonneg _) n2)
  · exact (norm_mul_le _ _).trans (mul_le_one₀ n2 (norm_nonneg _) n1)

/-- The number of common roles of two pairs bounds the norm of their commutator. -/
theorem norm_pairComm_le_ite (p q : Λ × Λ) : ‖pairComm c p q‖ ≤
    (if p.1 = q.1 then 1 else 0) + (if p.2 = q.2 then 1 else 0) + (if p.1 = q.2 then 1 else 0)
      + (if p.2 = q.1 then 1 else 0) := by
  have n0 : ∀ a b : Λ, (0 : ℝ) ≤ if a = b then 1 else 0 := fun a b => by split_ifs <;> norm_num
  by_cases h1 : p.1 = q.1
  · have := he.norm_pairComm_le (p := p) (q := q) (Or.inl rfl) (Or.inl h1)
    rw [if_pos h1]; linarith [n0 p.2 q.2, n0 p.1 q.2, n0 p.2 q.1]
  by_cases h2 : p.2 = q.2
  · have := he.norm_pairComm_le (p := p) (q := q) (Or.inr rfl) (Or.inr h2)
    rw [if_pos h2]; linarith [n0 p.1 q.1, n0 p.1 q.2, n0 p.2 q.1]
  by_cases h3 : p.1 = q.2
  · have := he.norm_pairComm_le (p := p) (q := q) (Or.inl rfl) (Or.inr h3)
    rw [if_pos h3]; linarith [n0 p.1 q.1, n0 p.2 q.2, n0 p.2 q.1]
  by_cases h4 : p.2 = q.1
  · have := he.norm_pairComm_le (p := p) (q := q) (Or.inr rfl) (Or.inl h4)
    rw [if_pos h4]; linarith [n0 p.1 q.1, n0 p.2 q.2, n0 p.1 q.2]
  rw [he.pairComm_eq_zero h1 h2 h3 h4, norm_zero]
  linarith [n0 p.1 q.1, n0 p.2 q.2, n0 p.1 q.2, n0 p.2 q.1]

omit he [CompleteSpace H] in
theorem sum_share_le {a : Λ → Λ → ℝ} {G : ℝ} (hr : ∀ x, ∑ y, a x y ≤ G) (hc : ∀ y, ∑ x, a x y ≤ G)
    (p : Λ × Λ) : ∑ q : Λ × Λ, a q.1 q.2 *
      ((if p.1 = q.1 then 1 else 0) + (if p.2 = q.2 then 1 else 0) + (if p.1 = q.2 then 1 else 0)
        + (if p.2 = q.1 then 1 else 0)) ≤ 4 * G := by
  have r1 : ∀ s : Λ, ∑ q : Λ × Λ, a q.1 q.2 * (if s = q.1 then 1 else 0) = ∑ y, a s y := by
    intro s
    rw [Fintype.sum_prod_type, sum_comm]
    simp
  have r2 : ∀ s : Λ, ∑ q : Λ × Λ, a q.1 q.2 * (if s = q.2 then 1 else 0) = ∑ x, a x s := by
    intro s
    rw [Fintype.sum_prod_type]
    simp
  simp only [mul_add, sum_add_distrib]
  rw [r1, r2, r2, r1]
  linarith [hr p.1, hc p.2, hc p.1, hr p.2]

/-- The pair creator written with creation on empty sites only. -/
theorem norm_comm_sum_le {g : Λ → Λ → ℂ} {G : ℝ} (hr : ∀ x, ∑ y, ‖g x y‖ ≤ G)
    (hc : ∀ y, ∑ x, ‖g x y‖ ≤ G) {S : H →L[ℂ] H}
    (hS : S = (√2)⁻¹ • ∑ p : Λ × Λ, g p.1 p.2 • pairPut c p.1 p.2) :
    ‖star S * S - S * star S‖ ≤ 2 * Fintype.card Λ * G ^ 2 := by
  set U := ∑ p : Λ × Λ, g p.1 p.2 • pairPut c p.1 p.2 with hU
  have e0 : star S * S - S * star S = ((√2)⁻¹ * (√2)⁻¹) • (star U * U - U * star U) := by
    rw [hS, star_smul, star_trivial, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub]
  have e1 : star U * U - U * star U
      = ∑ p : Λ × Λ, ∑ q : Λ × Λ, (star (g p.1 p.2) * g q.1 q.2) • pairComm c p q := by
    have u1 : star U = ∑ p : Λ × Λ, star (g p.1 p.2) • star (pairPut c p.1 p.2) := by
      rw [hU, star_sum]; exact sum_congr rfl fun p _ => star_smul _ _
    have u2 : U * star U = ∑ p : Λ × Λ, ∑ q : Λ × Λ,
        (star (g p.1 p.2) * g q.1 q.2) • (pairPut c q.1 q.2 * star (pairPut c p.1 p.2)) := by
      rw [u1, hU, sum_mul_sum, sum_comm]
      refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
      rw [smul_mul_smul_comm, mul_comm]
    rw [u2, u1, hU, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [smul_mul_smul_comm, ← smul_sub, pairComm]
  have hG : ∀ x : Λ, 0 ≤ G := fun x => (sum_nonneg fun _ _ => norm_nonneg _).trans (hr x)
  have e2 : ‖star U * U - U * star U‖ ≤ 4 * Fintype.card Λ * G ^ 2 := by
    rw [e1]
    calc _ ≤ ∑ p : Λ × Λ, ∑ q : Λ × Λ, ‖g p.1 p.2‖ * (‖g q.1 q.2‖ *
          ((if p.1 = q.1 then 1 else 0) + (if p.2 = q.2 then 1 else 0) + (if p.1 = q.2 then 1 else 0)
            + (if p.2 = q.1 then 1 else 0))) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => (norm_sum_le _ _).trans
            (sum_le_sum fun q _ => ?_))
          rw [norm_smul, norm_mul, norm_star, mul_assoc]
          gcongr
          exact he.norm_pairComm_le_ite p q
      _ ≤ ∑ p : Λ × Λ, ‖g p.1 p.2‖ * (4 * G) := by
          refine sum_le_sum fun p _ => ?_
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_share_le (a := fun x y => ‖g x y‖) hr hc p)
            (norm_nonneg _)
      _ = ∑ x, (∑ y, ‖g x y‖) * (4 * G) := by
          rw [← sum_mul, Fintype.sum_prod_type, sum_mul]
      _ ≤ ∑ _x : Λ, G * (4 * G) := sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_right (hr x) (by linarith [hG x])
      _ = 4 * Fintype.card Λ * G ^ 2 := by
          rw [sum_const, card_univ, nsmul_eq_mul]; ring
  have e3 : ((√2)⁻¹ * (√2)⁻¹ : ℝ) = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [e0, e3, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

end Electrons

end PairOrder
