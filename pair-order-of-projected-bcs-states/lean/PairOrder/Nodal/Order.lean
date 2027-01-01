import PairOrder.Nodal.Field
import PairOrder.Nodal.Count

/-!
# The order inequality at a given fugacity

`share`: the total weight of the states with exactly one doubly occupied site (one electron of it removed) is at most
`K V W`. `order_at`: half the electrons ≤ `z Re ⟨A⁺⟩` + the number of momenta left out + a square root.
-/

open Finset Complex

namespace PairOrder.Nodal

section Projection

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
variable {c : Λ × Bool → H →L[ℂ] H} {vac : H} (he : Electrons c vac)

omit [Fintype Λ] [DecidableEq Λ] in
theorem gutz_swap (a b : H) : inner ℂ (gutz c a) b = inner ℂ a (gutz c b) := by
  conv_lhs => rw [← star_gutz, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

omit [Fintype Λ] [DecidableEq Λ] in
theorem gutz_twice (v : H) : gutz c (gutz c v) = gutz c v := gutz_eq_self (gutz_mem v)

include he

theorem gutz_occ (i : Λ × Bool) (v : H) : gutz c (occ c i v) = occ c i (gutz c v) := by
  have k : gutz c * occ c i * gutz c = occ c i * gutz c := by
    refine gutz_keep fun x => Or.inl ?_
    have q : ∀ b, Commute (occ c (x, b)) (occ c i) := fun b => by
      by_cases h : (x, b) = i
      · rw [h]
      · exact he.occ_comm h
    exact (q _).mul_left (q _)
  have s := congrArg star k
  rw [star_mul, star_mul, star_mul, star_gutz, Electrons.star_occ, ← mul_assoc, k] at s
  exact (congrArg (fun T : H →L[ℂ] H => T v) s).symm

theorem gutz_c (i : Λ × Bool) (v : H) : gutz c (c i (gutz c v)) = c i (gutz c v) :=
  congrArg (fun T : H →L[ℂ] H => T v) (he.keep_c i)

theorem gutz_star (i : Λ × Bool) (v : H) : gutz c (star (c i) (gutz c v)) = gutz c (star (c i) v) :=
  congrArg (fun T : H →L[ℂ] H => T v) (he.gutz_mul_star i)

/-- Annihilators can repair one doubly occupied site: what comes back is an electron put on the site. -/
theorem repair (i : Λ × Bool) (v : H) :
    gutz c (c i (v - gutz c v)) = put c (i.1, !i.2) (gutz c (c (i.1, !i.2) (c i v))) := by
  have e1 : gutz c * c i * gutz c = gutz c * ((1 - occ c (i.1, !i.2)) * c i) := by
    have := congrArg star (he.gutz_mul_star_eq i)
    rw [star_mul, star_mul, star_gutz, star_star, star_put] at this
    rw [he.keep_c, this]
  have e2 : put c (i.1, !i.2) * gutz c * (c (i.1, !i.2) * c i) = gutz c * (occ c (i.1, !i.2) * c i) := by
    rw [← he.gutz_mul_star_eq, occ]; simp only [mul_assoc]
  have e3 : gutz c * c i - gutz c * c i * gutz c = put c (i.1, !i.2) * gutz c * (c (i.1, !i.2) * c i) := by
    rw [e1, e2, sub_mul, one_mul, mul_sub, sub_sub_cancel]
  have := congrArg (fun T : H →L[ℂ] H => T v) e3
  simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, ← map_sub] using this

end Projection

section Nodal

variable {L : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
variable {c : Site L × Bool → H →L[ℂ] H} {vac : H} (he : Electrons c vac)

/-- The field of singlets behind the states with one doubly occupied site. -/
noncomputable def field (c : Site L × Bool → H →L[ℂ] H) (Φ : H) (y : Site L) : Two H :=
  sgl c y (gutz c (c (y, false) (c (y, true) Φ)))

omit [FiniteDimensional ℂ H] in
theorem two_sum_apply {ι : Type*} (T : Finset ι) (f : ι → Two H) (b : Bool) : (∑ i ∈ T, f i) b = ∑ i ∈ T, f i b := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]

theorem gutz_mode_sum (i : Site L × Bool) (v : H) : gutz c (mode c i v) = ∑ x, coef i x • gutz c (c (x, i.2) v) := by
  rw [mode_eq, ContinuousLinearMap.sum_apply, map_sum]
  exact sum_congr rfl fun x _ => by rw [ContinuousLinearMap.smul_apply, map_smul]

include he

theorem hat_field (hL : 0 < L) (Φ : H) (q : Site L) :
    hat (field c Φ) q true = gutz c (mode c (q, true) (Φ - gutz c Φ)) ∧
      hat (field c Φ) q false = gutz c (mode c (neg q, false) (Φ - gutz c Φ)) := by
  constructor
  · rw [hat, two_sum_apply, gutz_mode_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [PiLp.smul_apply, repair he (y, true) Φ]; rfl
  · rw [hat, two_sum_apply, gutz_mode_sum]
    refine sum_congr rfl fun y _ => ?_
    have s : c (y, true) (c (y, false) Φ) = -c (y, false) (c (y, true) Φ) :=
      congrArg (fun T : H →L[ℂ] H => T Φ) (he.cc (y, true) (y, false))
    rw [PiLp.smul_apply, repair he (y, false) Φ]
    change starRingEnd ℂ (wave q y) • (-put c (y, true) (gutz c (c (y, false) (c (y, true) Φ))))
      = wave (neg q) y • put c (y, true) (gutz c (c (y, true) (c (y, false) Φ)))
    rw [wave_neg hL, s, map_neg, map_neg]

theorem mode_keep (i : Site L × Bool) (v : H) : gutz c (mode c i (gutz c v)) = mode c i (gutz c v) := by
  rw [gutz_mode_sum]; simp only [gutz_c he]
  rw [mode_eq, ContinuousLinearMap.sum_apply]; rfl

theorem mode_star (i : Site L × Bool) (v : H) : gutz c (star (mode c i) (gutz c v)) = gutz c (star (mode c i) v) := by
  simp only [star_mode, ContinuousLinearMap.sum_apply, map_sum, ContinuousLinearMap.smul_apply, map_smul, gutz_star he]

variable {D lam : ℝ} {ξ : Site L → ℝ} (hD : 0 < D) (h0 : 0 < lam) (hE : ∀ q, lam * energy D ξ q ≤ D)

omit [FiniteDimensional ℂ H] he in
theorem bcs_eq (z : ℝ) : bcs c vac D ξ z = bcsList (mode c) (fun q => ((bcsU D ξ q : ℝ) : ℂ))
    (fun q => ((z * bcsV D ξ q : ℝ) : ℂ)) vac (univ : Finset (Site L)).toList := rfl

include hD h0 hE

set_option maxHeartbeats 2000000 in
/-- One momentum: the weight behind one doubly occupied site, multiplied with the distance from the node lines. -/
theorem share_one (hL : 0 < L) {z : ℝ} (hz : 0 < z) (q : Site L) (b : Bool) :
    (Real.cos (mom₁ q) - Real.cos (mom₂ q)) ^ 2 * ‖gutz c (mode c (q, b) (bcs c vac D ξ z - projected c vac D ξ z))‖ ^ 2
      ≤ 8 * max 1 z ^ 2 / lam ^ 2 * ‖projected c vac D ξ z‖ ^ 2 := by
  have ha := mode_electrons hL he
  obtain ⟨uv, u0, ul, _⟩ := uv_facts (ξ := ξ) hL hD h0 hE q
  obtain ⟨r1, r2⟩ := quasi (vac := vac) ha (fun q => ((bcsU D ξ q : ℝ) : ℂ)) (fun q => ((z * bcsV D ξ q : ℝ) : ℂ))
    (nodup_toList _) (mem_toList.mpr (mem_univ q))
  rw [← bcs_eq] at r1 r2
  set Φ := bcs c vac D ξ z
  set Ψ := projected c vac D ξ z with hΨ
  have hΨ' : Ψ = gutz c Φ := rfl
  set u := bcsU D ξ q
  set v := bcsV D ξ q
  set X := gutz c (mode c (q, b) (Φ - Ψ)) with hX
  have n1 : ∀ i x, ‖mode c i x‖ ≤ ‖x‖ := fun i x =>
    norm_apply_le (ha.norm_c_le i) x
  have n2 : ∀ i x, ‖star (mode c i) x‖ ≤ ‖x‖ := fun i x =>
    norm_apply_le (by rw [norm_star]; exact ha.norm_c_le i) x
  have n3 : ∀ x, ‖gutz c x‖ ≤ ‖x‖ := fun x => norm_apply_le norm_gutz_le x
  have Z1 : u ^ 2 + (z * v) ^ 2 ≤ max 1 z ^ 2 := by
    have a : 1 ≤ max 1 z ^ 2 := one_le_pow₀ (le_max_left _ _)
    have b : z ^ 2 ≤ max 1 z ^ 2 := by gcongr; exact le_max_right _ _
    nlinarith [sq_nonneg u, sq_nonneg v]
  have B : u * ‖X‖ ≤ |z * v| * ‖Ψ‖ + u * ‖Ψ‖ := by
    have e : ((u : ℝ) : ℂ) • X = (if b then (1 : ℂ) else -1) • ((z * v : ℝ) : ℂ) • gutz c (star (mode c (q, !b)) Ψ)
        - ((u : ℝ) : ℂ) • gutz c (mode c (q, b) Ψ) := by
      cases b
      · have := congrArg (gutz c) r2
        rw [map_smul, map_neg, map_smul] at this
        simp only [hX, map_sub, smul_sub, this, hΨ', mode_star he]; simp
      · have := congrArg (gutz c) r1
        rw [map_smul, map_smul] at this
        simp only [hX, map_sub, smul_sub, this, hΨ', mode_star he]; simp
    have f := congrArg norm e
    rw [norm_smul, norm_real, Real.norm_eq_abs, abs_of_pos u0] at f
    rw [f]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_smul, norm_real, Real.norm_eq_abs]
      have : ‖(if b then (1 : ℂ) else -1)‖ = 1 := by split_ifs <;> simp
      rw [this, one_mul]
      exact mul_le_mul_of_nonneg_left ((n3 _).trans (n2 _ _)) (abs_nonneg _)
    · rw [norm_smul, norm_real, Real.norm_eq_abs, abs_of_pos u0]
      exact mul_le_mul_of_nonneg_left ((n3 _).trans (n1 _ _)) u0.le
  have B2 : (u * ‖X‖) ^ 2 ≤ 2 * max 1 z ^ 2 * ‖Ψ‖ ^ 2 := by
    have a : (u * ‖X‖) ^ 2 ≤ (|z * v| * ‖Ψ‖ + u * ‖Ψ‖) ^ 2 := by gcongr
    have b : (|z * v| * ‖Ψ‖ + u * ‖Ψ‖) ^ 2 ≤ 2 * (u ^ 2 + (z * v) ^ 2) * ‖Ψ‖ ^ 2 := by
      rw [← sq_abs (z * v)]; nlinarith [sq_nonneg ((|z * v| - u) * ‖Ψ‖)]
    nlinarith [sq_nonneg ‖Ψ‖, mul_le_mul_of_nonneg_right Z1 (sq_nonneg ‖Ψ‖)]
  have C : (lam / 2) ^ 2 * ((Real.cos (mom₁ q) - Real.cos (mom₂ q)) ^ 2 * ‖X‖ ^ 2) ≤ (u * ‖X‖) ^ 2 := by
    have a : (lam / 2 * |Real.cos (mom₁ q) - Real.cos (mom₂ q)|) ^ 2 ≤ u ^ 2 := by gcongr
    rw [mul_pow, sq_abs] at a
    rw [mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right a (sq_nonneg _)
  have l2 : 0 < (lam / 2) ^ 2 := by positivity
  refine le_of_mul_le_mul_left ((C.trans B2).trans (le_of_eq ?_)) l2
  field_simp; ring

/-- **The states with one doubly occupied site have at most the weight `K V W`.** -/
theorem share (hL : 2000 ≤ L) {z : ℝ} (hz : 0 < z) :
    ∑ q, ‖hat (field c (bcs c vac D ξ z)) q‖ ^ 2
      ≤ 64 * 10 ^ 16 * max 1 z ^ 2 / lam ^ 2 * L ^ 2 * ‖projected c vac D ξ z‖ ^ 2 := by
  have L0 : 0 < L := by omega
  rw [parseval L0]
  refine (field_le he hL _).trans ?_
  have a : ∀ q : Site L, (Real.cos (mom₁ q) - Real.cos (mom₂ q)) ^ 2 * ‖hat (field c (bcs c vac D ξ z)) q‖ ^ 2
      ≤ 16 * max 1 z ^ 2 / lam ^ 2 * ‖projected c vac D ξ z‖ ^ 2 := by
    intro q
    obtain ⟨t, f⟩ := hat_field he L0 (bcs c vac D ξ z) q
    have s1 := share_one he hD h0 hE L0 hz q true
    have s2 := share_one he hD h0 hE L0 hz (neg q) false
    rw [cos_neg L0] at s2
    rw [two_normSq, t, f, mul_add]
    refine (add_le_add s1 s2).trans (le_of_eq (by ring))
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => a q) (by norm_num)).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

set_option maxHeartbeats 2000000 in
/-- Equal numbers of both spins. -/
theorem number_eq (hL : 0 < L) (z : ℝ) :
    (inner ℂ (projected c vac D ξ z) (number c (projected c vac D ξ z))).re
      = 2 * (∑ q, inner ℂ (mode c (q, true) (projected c vac D ξ z)) (mode c (q, true) (bcs c vac D ξ z))).re := by
  have ha := mode_electrons hL he
  set Φ := bcs c vac D ξ z with hΦ
  have hΨ' : projected c vac D ξ z = gutz c Φ := rfl
  rw [hΨ']
  have s1 : ∀ b, ∑ x, occ c (x, b) Φ = ∑ q, star (mode c (q, b)) (mode c (q, b) Φ) := fun b => (sum_mode hL b Φ).symm
  have s2 : ∑ q, star (mode c (q, false)) (mode c (q, false) Φ) = ∑ q, star (mode c (q, true)) (mode c (q, true) Φ) := by
    refine sum_congr rfl fun q _ => ?_
    obtain ⟨_, u0, _, _⟩ := uv_facts (ξ := ξ) hL hD h0 hE q
    obtain ⟨r1, r2⟩ := quasi (vac := vac) ha (fun q => ((bcsU D ξ q : ℝ) : ℂ)) (fun q => ((z * bcsV D ξ q : ℝ) : ℂ))
      (nodup_toList _) (mem_toList.mpr (mem_univ q))
    rw [← bcs_eq] at r1 r2
    have u1 : ((bcsU D ξ q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast u0.ne'
    refine smul_right_injective H u1 ?_
    change ((bcsU D ξ q : ℝ) : ℂ) • star (mode c (q, false)) (mode c (q, false) Φ)
      = ((bcsU D ξ q : ℝ) : ℂ) • star (mode c (q, true)) (mode c (q, true) Φ)
    have k1 := congrArg (fun v => star (mode c (q, true)) v) r1
    have k2 := congrArg (fun v => star (mode c (q, false)) v) r2
    simp only [ContinuousLinearMap.map_smul, map_neg] at k1 k2
    rw [k1, k2]
    have s : star (mode c (q, false)) (star (mode c (q, true)) Φ) = -star (mode c (q, true)) (star (mode c (q, false)) Φ) :=
      congrArg (fun T : H →L[ℂ] H => T Φ) (ha.ss (q, false) (q, true))
    rw [s, smul_neg, neg_neg]
  have e : number c (gutz c Φ) = (2 : ℂ) • gutz c (∑ q, star (mode c (q, true)) (mode c (q, true) Φ)) := by
    rw [number, ContinuousLinearMap.sum_apply, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, sum_add_distrib, ← gutz_occ he, ← map_sum]
    rw [s1, s1, s2, two_smul, map_add]
  rw [e, inner_smul_right, ← gutz_swap, gutz_twice, inner_sum]
  have t : ∀ q, inner ℂ (gutz c Φ) (star (mode c (q, true)) (mode c (q, true) Φ))
      = inner ℂ (mode c (q, true) (gutz c Φ)) (mode c (q, true) Φ) := fun q => by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  simp only [t]
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, re_ofReal_mul]

set_option maxHeartbeats 2000000 in
/-- **Order at a given fugacity.** `S` is the set of the momenta that the pair creator leaves out. -/
theorem order_at (hL : 2000 ≤ L) {z ε : ℝ} (hz : 0 < z) (hε : 0 < ε) :
    (inner ℂ (projected c vac D ξ z) (number c (projected c vac D ξ z))).re / 2
      ≤ z * (inner ℂ (projected c vac D ξ z) (pairOp c D ξ ε (projected c vac D ξ z))).re
        + ‖projected c vac D ξ z‖ ^ 2 * ((#{q | bcsU D ξ q < ε} : ℝ)
          + √((#{q | bcsU D ξ q < ε} : ℝ) * (64 * 10 ^ 16 * max 1 z ^ 2 / lam ^ 2 * L ^ 2))) := by
  have L0 : 0 < L := by omega
  have ha := mode_electrons L0 he
  have sh := share he hD h0 hE hL hz
  rw [number_eq he hD h0 hE L0 z, mul_div_cancel_left₀ _ two_ne_zero, re_sum]
  set Φ := bcs c vac D ξ z with hΦ
  set Ψ := projected c vac D ξ z with hΨ
  have hΨ' : Ψ = gutz c Φ := rfl
  set T : Finset (Site L) := {q | bcsU D ξ q < ε} with hT
  set M := 64 * 10 ^ 16 * max 1 z ^ 2 / lam ^ 2 * (L : ℝ) ^ 2 with hM
  have M0 : 0 ≤ M := by positivity
  have n1 : ∀ i x, ‖mode c i x‖ ≤ ‖x‖ := fun i x =>
    norm_apply_le (ha.norm_c_le i) x
  have sp := sum_filter_add_sum_filter_not (univ : Finset (Site L)) (fun q => ε ≤ bcsU D ξ q)
    (fun q => (inner ℂ (mode c (q, true) Ψ) (mode c (q, true) Φ)).re)
  have hT' : (univ.filter fun q => ¬ ε ≤ bcsU D ξ q) = T := by simp only [not_le, hT]
  rw [hT'] at sp
  rw [← sp]
  refine add_le_add (le_of_eq ?_) ?_
  · -- the pairs kept
    rw [pairOp, ContinuousLinearMap.sum_apply, inner_sum, ← re_ofReal_mul, mul_sum, re_sum]
    refine sum_congr rfl fun q _ => ?_
    obtain ⟨_, u0, _, _⟩ := uv_facts (ξ := ξ) L0 hD h0 hE q
    obtain ⟨r1, _⟩ := quasi (vac := vac) ha (fun q => ((bcsU D ξ q : ℝ) : ℂ)) (fun q => ((z * bcsV D ξ q : ℝ) : ℂ))
      (nodup_toList _) (mem_toList.mpr (mem_univ q))
    rw [← bcs_eq, ← hΦ] at r1
    have u1 : ((bcsU D ξ q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast u0.ne'
    have r3 : mode c (q, true) Φ = ((z : ℂ) * ((bcsV D ξ q / bcsU D ξ q : ℝ) : ℂ)) • star (mode c (q, false)) Φ := by
      refine smul_right_injective H u1 ?_
      change ((bcsU D ξ q : ℝ) : ℂ) • mode c (q, true) Φ = ((bcsU D ξ q : ℝ) : ℂ) • _
      rw [r1, smul_smul]; congr 1; push_cast; field_simp
    have r4 : inner ℂ (mode c (q, true) Ψ) (star (mode c (q, false)) Φ) = inner ℂ Ψ (modePair c q Ψ) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
      have a : Ψ = gutz c Ψ := by rw [hΨ', gutz_twice]
      have b : gutz c (star (mode c (q, true)) (star (mode c (q, false)) Φ)) = gutz c (modePair c q Ψ) := by
        rw [modePair, ContinuousLinearMap.mul_apply, ← mode_star he (q, true), ← mode_star he (q, false), ← hΨ',
          mode_star he (q, true)]
      conv_lhs => rw [a, gutz_swap, b, ← gutz_swap, ← a]
    rw [r3, inner_smul_right, r4, ContinuousLinearMap.smul_apply, inner_smul_right, mul_assoc]
  · -- the momenta left out
    have a : ∀ q ∈ T, (inner ℂ (mode c (q, true) Ψ) (mode c (q, true) Φ)).re
        ≤ ‖Ψ‖ ^ 2 + ‖Ψ‖ * ‖hat (field c Φ) q‖ := by
      intro q _
      have e1 : mode c (q, true) Ψ = gutz c (mode c (q, true) Ψ) := by rw [hΨ', mode_keep he]
      have e2 : gutz c (mode c (q, true) Φ) = mode c (q, true) Ψ + hat (field c Φ) q true := by
        rw [(hat_field he L0 Φ q).1, ← hΨ', map_sub, map_sub, ← e1]; abel
      have e3 : ‖hat (field c Φ) q true‖ ≤ ‖hat (field c Φ) q‖ := by
        refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
        rw [two_normSq]; linarith [sq_nonneg ‖hat (field c Φ) q false‖]
      rw [e1, gutz_swap, e2, inner_add_right, add_re]
      have b1 : (inner ℂ (mode c (q, true) Ψ) (mode c (q, true) Ψ)).re = ‖mode c (q, true) Ψ‖ ^ 2 :=
        inner_self_eq_norm_sq (𝕜 := ℂ) _
      have b2 : (inner ℂ (mode c (q, true) Ψ) (hat (field c Φ) q true)).re ≤ ‖Ψ‖ * ‖hat (field c Φ) q‖ :=
        (re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul (n1 _ _) e3 (norm_nonneg _) (norm_nonneg _)))
      have b3 : ‖mode c (q, true) Ψ‖ ^ 2 ≤ ‖Ψ‖ ^ 2 := by gcongr; exact n1 _ _
      rw [b1]; exact add_le_add b3 b2
    have b : ∑ q ∈ T, ‖hat (field c Φ) q‖ ≤ √(#T * M) * ‖Ψ‖ := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      have h1 := sq_sum_le_card_mul_sum_sq (s := T) (f := fun q => ‖hat (field c Φ) q‖)
      have h2 : ∑ q ∈ T, ‖hat (field c Φ) q‖ ^ 2 ≤ ∑ q, ‖hat (field c Φ) q‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc _ ≤ (#T : ℝ) * (M * ‖Ψ‖ ^ 2) := h1.trans (mul_le_mul_of_nonneg_left (h2.trans sh) (by positivity))
        _ = _ := by ring
    refine (sum_le_sum a).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    nlinarith [norm_nonneg Ψ, mul_le_mul_of_nonneg_left b (norm_nonneg Ψ)]

end Nodal

end PairOrder.Nodal
