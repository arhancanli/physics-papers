import PairOrder.Nodal.Half

/-!
# The mean number of electrons as a function of the fugacity

`weights`: the squared norm of the projected state is `∑ z ^ (2 k) ω k`. `norm_ge`: it is at least `(z lam / 8) ^ V`.
`fugacity_le`: at mean doping `δ` the fugacity is at most `(8 / lam) ^ (1 / δ)`. `exists_fugacity`: every doping occurs.
-/

open Finset Complex

namespace PairOrder.Nodal

variable {L : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
variable {c : Site L × Bool → H →L[ℂ] H} {vac : H} (he : Electrons c vac)
variable {D lam : ℝ} {ξ : Site L → ℝ} (hD : 0 < D) (h0 : 0 < lam) (hE : ∀ q, lam * energy D ξ q ≤ D)
include he hD h0 hE

set_option maxHeartbeats 2000000 in
/-- **The weights of the pair numbers.** -/
theorem weights (hL : 0 < L) : ∃ ω : ℕ → ℝ, (∀ k, 0 ≤ ω k) ∧ ∀ z : ℝ,
    ‖projected c vac D ξ z‖ ^ 2 = ∑ k ∈ range (L * L + 1), z ^ (2 * k) * ω k ∧
      (inner ℂ (projected c vac D ξ z) (number c (projected c vac D ξ z))).re
        = ∑ k ∈ range (L * L + 1), 2 * k * (z ^ (2 * k) * ω k) := by
  have ha := mode_electrons hL he
  obtain ⟨f, hf, hz⟩ := graded (vac := vac) ha (fun q => ((bcsU D ξ q : ℝ) : ℂ)) (fun q => ((bcsV D ξ q : ℝ) : ℂ))
    (univ : Finset (Site L)).toList
  have len : (univ : Finset (Site L)).toList.length = L * L := by
    rw [length_toList, card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [len] at hz
  have hΦ : ∀ z : ℝ, bcs c vac D ξ z = ∑ k ∈ range (L * L + 1), (z : ℂ) ^ k • f k := by
    intro z; rw [bcs_eq, ← hz]; congr 1; funext q; push_cast; ring
  have hΨ : ∀ z : ℝ, projected c vac D ξ z = ∑ k ∈ range (L * L + 1), (z : ℂ) ^ k • gutz c (f k) := by
    intro z; rw [projected, hΦ, map_sum]; exact sum_congr rfl fun k _ => by rw [map_smul]
  have hN : ∀ k, ∑ x, occ c (x, true) (gutz c (f k)) = (k : ℂ) • gutz c (f k) := by
    intro k
    simp only [← gutz_occ he, ← map_sum]
    rw [show ∑ x, occ c (x, true) (f k) = (k : ℂ) • f k from (sum_mode hL true (f k)).symm.trans (hf k), map_smul]
  have orth : ∀ j k, j ≠ k → inner ℂ (gutz c (f j)) (gutz c (f k)) = 0 := by
    intro j k hjk
    have sym : inner ℂ (∑ x, occ c (x, true) (gutz c (f j))) (gutz c (f k))
        = inner ℂ (gutz c (f j)) (∑ x, occ c (x, true) (gutz c (f k))) := by
      rw [sum_inner, inner_sum]; refine sum_congr rfl fun x _ => ?_
      conv_lhs => rw [← Electrons.star_occ (c := c) (x, true), ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
    rw [hN, hN, inner_smul_left, inner_smul_right, map_natCast] at sym
    have : ((j : ℂ) - k) * inner ℂ (gutz c (f j)) (gutz c (f k)) = 0 := by rw [sub_mul, sym, sub_self]
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hjk))
  have pick : ∀ (z : ℝ) k, k ∈ range (L * L + 1) →
      inner ℂ (projected c vac D ξ z) (gutz c (f k)) = ((z ^ k * ‖gutz c (f k)‖ ^ 2 : ℝ) : ℂ) := by
    intro z k hk
    rw [hΨ, sum_inner, sum_eq_single k]
    · rw [inner_smul_left, inner_self_eq_norm_sq_to_K, map_pow, conj_ofReal]; push_cast; rfl
    · intro j _ hj; rw [inner_smul_left, orth j k hj, mul_zero]
    · intro h; exact absurd hk h
  refine ⟨fun k => ‖gutz c (f k)‖ ^ 2, fun k => sq_nonneg _, fun z => ⟨?_, ?_⟩⟩
  · have a : ((‖projected c vac D ξ z‖ ^ 2 : ℝ) : ℂ) = ((∑ k ∈ range (L * L + 1), z ^ (2 * k) * ‖gutz c (f k)‖ ^ 2 : ℝ) : ℂ) := by
      have b := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (projected c vac D ξ z)
      conv_lhs at b => rw [show inner ℂ (projected c vac D ξ z) (projected c vac D ξ z)
        = inner ℂ (projected c vac D ξ z) (∑ k ∈ range (L * L + 1), (z : ℂ) ^ k • gutz c (f k)) by rw [← hΨ]]
      rw [inner_sum] at b
      push_cast
      refine Eq.trans b.symm (sum_congr rfl fun k hk => ?_)
      rw [inner_smul_right, pick z k hk]; push_cast; ring
    exact_mod_cast a
  · rw [number_eq he hD h0 hE hL z]
    have a : ∑ q, inner ℂ (mode c (q, true) (projected c vac D ξ z)) (mode c (q, true) (bcs c vac D ξ z))
        = ((∑ k ∈ range (L * L + 1), k * (z ^ (2 * k) * ‖gutz c (f k)‖ ^ 2) : ℝ) : ℂ) := by
      have t : ∀ q, inner ℂ (mode c (q, true) (projected c vac D ξ z)) (mode c (q, true) (bcs c vac D ξ z))
          = inner ℂ (projected c vac D ξ z) (star (mode c (q, true)) (mode c (q, true) (bcs c vac D ξ z))) := fun q => by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      simp only [t]
      have s : ∑ q, star (mode c (q, true)) (mode c (q, true) (bcs c vac D ξ z))
          = ∑ k ∈ range (L * L + 1), (z : ℂ) ^ k • (k : ℂ) • f k := by
        rw [hΦ]; simp only [map_sum, map_smul]
        rw [sum_comm]; refine sum_congr rfl fun k _ => ?_
        rw [← smul_sum, hf]
      rw [← inner_sum, s, inner_sum]
      push_cast
      refine sum_congr rfl fun k hk => ?_
      have g : inner ℂ (projected c vac D ξ z) (f k) = inner ℂ (projected c vac D ξ z) (gutz c (f k)) := by
        conv_lhs => rw [show projected c vac D ξ z = gutz c (projected c vac D ξ z) from (gutz_twice _).symm, gutz_swap]
      rw [inner_smul_right, inner_smul_right, g, pick z k hk]; push_cast; ring
    rw [a, ofReal_re, mul_sum]; exact sum_congr rfl fun k _ => by ring

theorem norm_one_le (hL : 0 < L) : ‖projected c vac D ξ 1‖ ^ 2 ≤ 1 := by
  have ha := mode_electrons hL he
  have a : ‖bcs c vac D ξ 1‖ = 1 := by
    rw [bcs_eq]
    refine norm_bcsList ha _ _ (fun q => ?_) (nodup_toList _)
    rw [norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, one_mul]
    exact (uv_facts hL hD h0 hE q).1
  have b : ‖projected c vac D ξ 1‖ ≤ 1 := (norm_apply_le norm_gutz_le _).trans a.le
  exact pow_le_one₀ (norm_nonneg _) b

theorem norm_zero_pos (hL : 0 < L) : 0 < ‖projected c vac D ξ 0‖ ^ 2 := by
  have e : ∀ l : List (Site L), bcsList (mode c) (fun q => ((bcsU D ξ q : ℝ) : ℂ)) (fun q => ((0 * bcsV D ξ q : ℝ) : ℂ)) vac l
      = (((l.map fun q => bcsU D ξ q).prod : ℝ) : ℂ) • vac := by
    intro l
    induction l with
    | nil => simp [bcsList]
    | cons q l ih =>
      rw [bcsList_cons, fac_apply, ih, List.map_cons, List.prod_cons, zero_mul, ofReal_zero, zero_smul, add_zero, smul_smul,
        ofReal_mul]
  have p : 0 < ((univ : Finset (Site L)).toList.map fun q => bcsU D ξ q).prod :=
    List.prod_pos (by
      intro x hx; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
      exact (uv_facts hL hD h0 hE q).2.1)
  have v0 : vac ≠ 0 := fun h => by have := he.vac_norm; rw [h, norm_zero] at this; exact zero_ne_one this
  have a : projected c vac D ξ 0 ≠ 0 := by
    rw [projected, bcs_eq, e, map_smul, he.gutz_vac]
    exact smul_ne_zero (by exact_mod_cast p.ne') v0
  have := norm_pos_iff.mpr a
  positivity

set_option maxHeartbeats 2000000 in
/-- **Lower bound of the norm from one configuration at half filling.** -/
theorem norm_ge (hL : 0 < L) (hev : Even L) {z : ℝ} (hz : 0 < z) :
    (z * lam / 8) ^ (L * L) ≤ ‖projected c vac D ξ z‖ ^ 2 := by
  obtain ⟨h, hh⟩ := hev
  obtain rfl : L = 2 * h := by omega
  have hp : 0 < h := by omega
  have ha := mode_electrons hL he
  set l : List (Site (2 * h)) := (univ.filter low).toList with hl
  have l1 : ∀ k ∈ l, low k := fun k hk => by simpa [hl] using hk
  have l2 : l.Nodup := nodup_toList _
  set X := neel (mode c) vac l with hX
  let w : Site (2 * h) → ℝ := fun q => z * bcsV D ξ q
  have perm : (univ : Finset (Site (2 * h))).toList.Perm (both l) := by
    refine (List.perm_ext_iff_of_nodup (nodup_toList _) (both_nodup l1 l2)).mpr fun q => ?_
    rw [mem_both]; simp only [mem_toList, mem_univ, true_iff, hl, mem_filter, true_and]
    by_cases hq : low q
    · exact Or.inl hq
    · exact Or.inr (low_of_not hq)
  have cf : ∀ q k : Site (2 * h), Commute (fac (mode c) (fun q => ((bcsU D ξ q : ℝ) : ℂ)) (fun q => ((w q : ℝ) : ℂ)) q)
      (fac (mode c) (fun q => ((bcsU D ξ q : ℝ) : ℂ)) (fun q => ((w q : ℝ) : ℂ)) k) := by
    intro q k
    have b : Commute (pr (mode c) q) (pr (mode c) k) := (comm_star_pr ha _ k).mul_left (comm_star_pr ha _ k)
    exact ((((Commute.one_left _).smul_left _).add_left ((((Commute.one_right _).smul_right _).add_right
      (b.smul_right _)).smul_left _)))
  have hΦ : bcs c vac D ξ z = bcsList (mode c) (fun q => ((bcsU D ξ q : ℝ) : ℂ)) (fun q => ((w q : ℝ) : ℂ)) vac (both l) := by
    rw [bcs_eq, bcsList, bcsList]
    have := (perm.map (fac (mode c) (fun q => ((bcsU D ξ q : ℝ) : ℂ)) (fun q => ((w q : ℝ) : ℂ)))).prod_eq'
      (by rw [List.pairwise_map]; exact List.Pairwise.imp (fun _ => cf _ _) (nodup_toList _))
    exact congrArg (fun T : H →L[ℂ] H => T vac) this
  have ov := neel_overlap ha (bcsU D ξ) w l1 l2
  rw [← hΦ, ← hX] at ov
  have pos : ∀ q : Site (2 * h), 0 ≤ z * lam / 4 * dist q := fun q => by unfold dist; positivity
  have one : ∀ q : Site (2 * h), z * lam / 4 * dist q ≤ |(w q * bcsU D ξ (sh q) - bcsU D ξ q * w (sh q)) / 2| := by
    intro q
    obtain ⟨uv, u0, _, _⟩ := uv_facts (ξ := ξ) hL hD h0 hE q
    obtain ⟨_, u0', ul, vl⟩ := uv_facts (ξ := ξ) hL hD h0 hE (sh q)
    change lam / 2 * dist (sh q) ≤ _ at ul
    change lam / 2 * dist (sh q) ≤ _ at vl
    rw [dist_sh hp] at ul vl
    have d0 : 0 ≤ lam / 2 * dist q := by unfold dist; positivity
    have sg : bcsV D ξ q * bcsV D ξ (sh q) ≤ 0 := by
      have g : gap D (sh q) = -gap D q := by rw [gap, cos_sh hp, gap]; ring
      rw [bcsV, bcsV, g, Real.sign_neg]
      have s1 := Real.sqrt_nonneg ((1 - ξ q / energy D ξ q) / 2)
      have s2 := Real.sqrt_nonneg ((1 - ξ (sh q) / energy D ξ (sh q)) / 2)
      nlinarith [mul_nonneg (sq_nonneg (Real.sign (gap D q))) (mul_nonneg s1 s2)]
    refine (pow_le_pow_iff_left₀ (pos q) (abs_nonneg _) two_ne_zero).mp ?_
    rw [sq_abs]
    have a1 : (lam / 2 * dist q) ^ 2 ≤ bcsU D ξ (sh q) ^ 2 := by gcongr
    have a2 : (lam / 2 * dist q) ^ 2 ≤ bcsV D ξ (sh q) ^ 2 := by rw [← sq_abs (bcsV D ξ (sh q))]; gcongr
    have a3 : (lam / 2 * dist q) ^ 2 ≤ (bcsV D ξ q * bcsU D ξ (sh q) - bcsU D ξ q * bcsV D ξ (sh q)) ^ 2 := by
      have b1 := mul_le_mul_of_nonneg_left a1 (sq_nonneg (bcsV D ξ q))
      have b2 := mul_le_mul_of_nonneg_left a2 (sq_nonneg (bcsU D ξ q))
      have b3 : 0 ≤ -(bcsV D ξ q * bcsV D ξ (sh q)) * (bcsU D ξ q * bcsU D ξ (sh q)) :=
        mul_nonneg (by linarith) (by positivity)
      have b4 : (lam / 2 * dist q) ^ 2 = bcsV D ξ q ^ 2 * (lam / 2 * dist q) ^ 2 + bcsU D ξ q ^ 2 * (lam / 2 * dist q) ^ 2 := by
        rw [← add_mul, add_comm (bcsV D ξ q ^ 2), uv, one_mul]
      nlinarith
    have a4 := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ z ^ 2 / 4)
    simp only [w]; nlinarith
  have B : ∏ q ∈ univ.filter (low (h := h)), (z * lam / 4 * dist q) ≤ ‖projected c vac D ξ z‖ := by
    have e : ‖inner ℂ X (bcs c vac D ξ z)‖ = ∏ q ∈ univ.filter (low (h := h)), |(w q * bcsU D ξ (sh q) - bcsU D ξ q * w (sh q)) / 2| := by
      rw [ov, norm_real, Real.norm_eq_abs, hl, ← Finset.abs_prod]
      congr 1; exact prod_map_toList _ _
    have b : ‖inner ℂ X (bcs c vac D ξ z)‖ ≤ ‖projected c vac D ξ z‖ := by
      have g : gutz c X = X := gutz_neel he hp l
      rw [← g, gutz_swap]
      refine (norm_inner_le_norm _ _).trans ?_
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_neel_le ha l1 l2)
    rw [e] at b
    exact (prod_mono_nonneg _ (fun q _ => pos q) fun q _ => one q).trans b
  have sq : (∏ q ∈ univ.filter (low (h := h)), (z * lam / 4 * dist q)) ^ 2 = ∏ q : Site (2 * h), (z * lam / 4 * dist q) := by
    rw [sq, ← prod_filter_mul_prod_filter_not univ (low (h := h)) (fun q => z * lam / 4 * dist q)]
    congr 1
    refine prod_nbij' sh sh ?_ ?_ (fun q _ => sh_sh q) (fun q _ => sh_sh q) (fun q _ => by rw [dist_sh hp])
    · intro q hq; rw [mem_filter] at hq ⊢; exact ⟨mem_univ _, low_sh hq.2⟩
    · intro q hq; rw [mem_filter] at hq ⊢; exact ⟨mem_univ _, low_of_not hq.2⟩
  have fin : (z * lam / 8) ^ (2 * h * (2 * h)) ≤ ∏ q : Site (2 * h), (z * lam / 4 * dist q) := by
    have e : ∏ q : Site (2 * h), (z * lam / 4 * dist q) = (z * lam / 8) ^ (2 * h * (2 * h)) * ∏ q : Site (2 * h), (2 * dist q) := by
      have : ∀ q : Site (2 * h), z * lam / 4 * dist q = z * lam / 8 * (2 * dist q) := fun q => by ring
      simp only [this]
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [e]; exact le_mul_of_one_le_right (by positivity) (prod_dist hL)
  rw [← sq] at fin
  refine fin.trans ?_
  have : 0 ≤ ∏ q ∈ univ.filter (low (h := h)), (z * lam / 4 * dist q) := prod_nonneg fun q _ => pos q
  gcongr

set_option maxHeartbeats 2000000 in
/-- **Jensen**: the mean number grows at least like this with the logarithm of the fugacity. -/
theorem mean_number_ge (hL : 0 < L) (hev : Even L) {z : ℝ} (hz : 1 ≤ z) :
    (L : ℝ) ^ 2 * Real.log (z * lam / 8) ≤ mean (number c) (projected c vac D ξ z) * Real.log z := by
  have z0 : 0 < z := by linarith
  obtain ⟨ω, w0, hw⟩ := weights he hD h0 hE hL
  obtain ⟨n1, n2⟩ := hw z
  have W1 : ∑ k ∈ range (L * L + 1), ω k ≤ 1 := by
    have := (hw 1).1; simp only [one_pow, one_mul] at this; rw [← this]; exact norm_one_le he hD h0 hE hL
  have low := norm_ge he hD h0 hE hL hev z0
  set W := ‖projected c vac D ξ z‖ ^ 2 with hW
  have Wp : 0 < W := lt_of_lt_of_le (by positivity) low
  set n := mean (number c) (projected c vac D ξ z) with hn
  have n3 : ∑ k ∈ range (L * L + 1), 2 * k * (z ^ (2 * k) * ω k) = n * W := by
    rw [← n2, hn, mean, ← hW]; field_simp
  have key : ∀ k : ℕ, Real.exp (-(n * Real.log z)) * (1 - (2 * k - n) * Real.log z) * (z ^ (2 * k) * ω k) ≤ ω k := by
    intro k
    have a := Real.add_one_le_exp (-((2 * k - n) * Real.log z))
    have b : Real.exp (-(n * Real.log z)) * Real.exp (-((2 * k - n) * Real.log z)) * z ^ (2 * k) = 1 := by
      have : z ^ (2 * k) = Real.exp ((2 * k : ℕ) * Real.log z) := by rw [Real.exp_nat_mul, Real.exp_log z0]
      rw [this, ← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]; push_cast; ring
    have e := Real.exp_pos (-(n * Real.log z))
    have d : Real.exp (-(n * Real.log z)) * (1 - (2 * k - n) * Real.log z) * z ^ (2 * k) ≤ 1 := by
      rw [← b]; gcongr; linarith
    calc _ = Real.exp (-(n * Real.log z)) * (1 - (2 * k - n) * Real.log z) * z ^ (2 * k) * ω k := by ring
      _ ≤ 1 * ω k := mul_le_mul_of_nonneg_right d (w0 k)
      _ = ω k := one_mul _
  have s : Real.exp (-(n * Real.log z)) * W ≤ 1 := by
    have a := (sum_le_sum fun k (_ : k ∈ range (L * L + 1)) => key k).trans W1
    have b : ∑ k ∈ range (L * L + 1), Real.exp (-(n * Real.log z)) * (1 - (2 * k - n) * Real.log z) * (z ^ (2 * k) * ω k)
        = Real.exp (-(n * Real.log z)) * ((1 + n * Real.log z) * ∑ k ∈ range (L * L + 1), z ^ (2 * k) * ω k
          - Real.log z * ∑ k ∈ range (L * L + 1), 2 * k * (z ^ (2 * k) * ω k)) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [b, ← n1, n3] at a
    refine le_trans (le_of_eq ?_) a; ring
  have t : W ≤ Real.exp (n * Real.log z) := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at s; exact s
  have u := Real.log_le_log (by positivity) (low.trans t)
  rw [Real.log_exp, Real.log_pow] at u
  push_cast at u; rw [sq]; exact u

/-- **The fugacity is bounded, uniformly in the size of the lattice.** -/
theorem fugacity_le (hL : 0 < L) (hev : Even L) {δ z : ℝ} (hδ : 0 < δ) (hz : 0 < z)
    (hm : mean (number c) (projected c vac D ξ z) = (1 - δ) * L ^ 2) : z ≤ max 1 (Real.exp (Real.log (8 / lam) / δ)) := by
  rcases le_total z 1 with h | h
  · exact h.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have a := mean_number_ge he hD h0 hE hL hev h
    have l0 : (0 : ℝ) < (L : ℝ) ^ 2 := by have : (0 : ℝ) < L := by exact_mod_cast hL
                                          positivity
    have b : Real.log (z * lam / 8) = Real.log z - Real.log (8 / lam) := by
      rw [show z * lam / 8 = z / (8 / lam) by field_simp, Real.log_div hz.ne' (by positivity)]
    rw [hm, b] at a
    have d : (L : ℝ) ^ 2 * (δ * Real.log z) ≤ (L : ℝ) ^ 2 * Real.log (8 / lam) := by nlinarith
    have e := le_of_mul_le_mul_left d l0
    rw [← Real.log_le_iff_le_exp hz, le_div_iff₀ hδ]; linarith

set_option maxHeartbeats 2000000 in
/-- **Every mean doping between zero and one occurs.** -/
theorem exists_fugacity (hL : 0 < L) (hev : Even L) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ z > 0, mean (number c) (projected c vac D ξ z) = (1 - δ) * L ^ 2 := by
  obtain ⟨ω, w0, hw⟩ := weights he hD h0 hE hL
  have l0 : (0 : ℝ) < (L : ℝ) ^ 2 := by have : (0 : ℝ) < L := by exact_mod_cast hL
                                        positivity
  have W1 : ∑ k ∈ range (L * L + 1), ω k ≤ 1 := by
    have := (hw 1).1; simp only [one_pow, one_mul] at this; rw [← this]; exact norm_one_le he hD h0 hE hL
  have ω0 : 0 < ω 0 := by
    have a := norm_zero_pos he hD h0 hE hL
    rw [(hw 0).1, sum_eq_single 0] at a
    · simpa using a
    · intro k _ hk; rw [zero_pow (by omega), zero_mul]
    · simp
  have ω1 : ω 0 ≤ 1 := (single_le_sum (fun k _ => w0 k) (mem_range.mpr (by omega))).trans W1
  have Wge : ∀ z : ℝ, ω 0 ≤ ∑ k ∈ range (L * L + 1), z ^ (2 * k) * ω k := by
    intro z
    have := single_le_sum (f := fun k => z ^ (2 * k) * ω k) (s := range (L * L + 1))
      (fun k _ => mul_nonneg (by rw [pow_mul]; positivity) (w0 k)) (mem_range.mpr (by omega : 0 < L * L + 1))
    simpa using this
  let F : ℝ → ℝ := fun z => (∑ k ∈ range (L * L + 1), 2 * k * (z ^ (2 * k) * ω k)) / ∑ k ∈ range (L * L + 1), z ^ (2 * k) * ω k
  have hF : ∀ z, mean (number c) (projected c vac D ξ z) = F z := fun z => by rw [mean, (hw z).1, (hw z).2]
  have cF : Continuous F := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun z => (ω0.trans_le (Wge z)).ne'
  set z₀ := √((1 - δ) * ω 0 / 2) with hz₀
  have p0 : 0 < (1 - δ) * ω 0 / 2 := by have : 0 < 1 - δ := by linarith
                                        positivity
  have z0p : 0 < z₀ := Real.sqrt_pos.mpr p0
  have z0sq : z₀ ^ 2 = (1 - δ) * ω 0 / 2 := Real.sq_sqrt p0.le
  have z0le : z₀ ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  set z₁ := Real.exp (max 1 (Real.log (8 / lam) / δ)) with hz₁
  have z1ge : 1 ≤ z₁ := Real.one_le_exp (by positivity)
  have f0 : F z₀ ≤ (1 - δ) * L ^ 2 := by
    refine div_le_of_le_mul₀ ((w0 0).trans (Wge z₀)) (by have : 0 < 1 - δ := by linarith
                                                         positivity) ?_
    have a : ∑ k ∈ range (L * L + 1), 2 * k * (z₀ ^ (2 * k) * ω k) ≤ ∑ k ∈ range (L * L + 1), 2 * L ^ 2 * z₀ ^ 2 * ω k := by
      refine sum_le_sum fun k hk => ?_
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp only [Nat.cast_zero, mul_zero, zero_mul]; have := w0 0; positivity
      · have k1 : (k : ℝ) ≤ (L : ℝ) ^ 2 := by
          have : k ≤ L * L := by rw [mem_range] at hk; omega
          rw [sq]; exact_mod_cast this
        have k2 : z₀ ^ (2 * k) ≤ z₀ ^ 2 := pow_le_pow_of_le_one z0p.le z0le (by omega)
        have := w0 k
        calc 2 * (k : ℝ) * (z₀ ^ (2 * k) * ω k) ≤ 2 * (L : ℝ) ^ 2 * (z₀ ^ 2 * ω k) := by gcongr
          _ = _ := by ring
    rw [← mul_sum] at a
    refine a.trans ?_
    calc 2 * (L : ℝ) ^ 2 * z₀ ^ 2 * ∑ k ∈ range (L * L + 1), ω k ≤ 2 * (L : ℝ) ^ 2 * z₀ ^ 2 * 1 := by gcongr
      _ = (1 - δ) * L ^ 2 * ω 0 := by rw [z0sq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Wge z₀) (by have : 0 < 1 - δ := by linarith
                                                      positivity)
  have f1 : (1 - δ) * L ^ 2 ≤ F z₁ := by
    have a := mean_number_ge he hD h0 hE hL hev z1ge
    have l1 : Real.log z₁ = max 1 (Real.log (8 / lam) / δ) := Real.log_exp _
    have l2 : 0 < Real.log z₁ := by rw [l1]; positivity
    have l3 : Real.log (8 / lam) ≤ δ * Real.log z₁ := by
      have : Real.log (8 / lam) / δ ≤ Real.log z₁ := by rw [l1]; exact le_max_right _ _
      rw [div_le_iff₀ hδ] at this; linarith
    have b : Real.log (z₁ * lam / 8) = Real.log z₁ - Real.log (8 / lam) := by
      rw [show z₁ * lam / 8 = z₁ / (8 / lam) by field_simp, Real.log_div (by positivity) (by positivity)]
    rw [hF, b] at a
    refine le_of_mul_le_mul_right (le_trans ?_ a) l2
    nlinarith
  obtain ⟨z, hz, hzF⟩ := intermediate_value_Icc (z0le.trans z1ge) cF.continuousOn ⟨f0, f1⟩
  exact ⟨z, z0p.trans_le hz.1, by rw [hF, hzF]⟩

end PairOrder.Nodal
