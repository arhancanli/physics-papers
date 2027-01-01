import Doped.Trial
import Doped.Chains

/-!
# All ground states

In a ground state every inequality of `Collapse` is an equality. So every picture `σ` has the coefficient `f (holes σ) • χ₀` with one vector `χ₀` and the
ground state `f` of the bosons, and `⟨D_l⁺ D_l'⟩` is the boson amplitude `GG f` (`ground_corr`).
-/

open Finset BoseHubbard
open scoped ComplexConjugate InnerProductSpace Pointwise
open PairOrder (Electrons occ hole)

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 4000

namespace Doped
open Slot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {L : ℕ} [NeZero L] {c : Orb L × Bool → H →L[ℂ] H} {vac : H}

/-- Equality in the inequality of Schwarz. -/
theorem cs_eq {a b : H} {g : ℝ} (hb : ‖b‖ ≤ g) (h : g * ‖a‖ ≤ (⟪a, b⟫_ℂ).re) : (g : ℂ) • a = (‖a‖ : ℂ) • b := by
  have e : ‖(g : ℂ) • a - (‖a‖ : ℂ) • b‖ ^ 2 = g ^ 2 * ‖a‖ ^ 2 - 2 * (g * ‖a‖ * (⟪a, b⟫_ℂ).re) + ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    have h1 : (⟪b, a⟫_ℂ).re = (⟪a, b⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
    rw [← re_self]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul, re_self, h1]
    ring
  have g0 : 0 ≤ g := (norm_nonneg b).trans hb
  have h2 : ‖b‖ ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (norm_nonneg b) hb 2
  have h3 : ‖(g : ℂ) • a - (‖a‖ : ℂ) • b‖ ^ 2 ≤ 0 := by
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg g0 (norm_nonneg a)), mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖a‖)]
  have h4 : ‖(g : ℂ) • a - (‖a‖ : ℂ) • b‖ = 0 := by nlinarith [norm_nonneg ((g : ℂ) • a - (‖a‖ : ℂ) • b), sq_nonneg ‖(g : ℂ) • a - (‖a‖ : ℂ) • b‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp h4)

/-- The colours of a picture. -/
theorem ec_pic (σ : Bd L) (v : Site L) : ec (pic σ v) = mk ∅ (holes σ) v := by
  simp only [ec, mk, mem_site, mem_holes, notMem_empty, if_false]
  rcases zm (bdr σ v) with h | h <;> simp [h]

theorem mk_swap (S : Finset (Site L)) (v w : Site L) : mk ∅ (Equiv.swap v w • S) = mk ∅ S ∘ Equiv.swap v w := by
  funext u; simp only [mk, Function.comp_apply, notMem_empty, if_false, mem_sw]

section
variable (he : Electrons c vac)
include he

theorem star_PX_col (σ : Bd L) (v : Site L) : star (PX c (pic σ)) * col c v (mk ∅ (holes σ) v) = star (PX c (pic σ)) := by
  have h1 := swap_PX he (pic_even σ) v (pic σ v) (pic_even σ v)
  rw [if_pos rfl, Function.update_eq_self] at h1
  have h2 : col c v (ec (pic σ v)) * PX c (pic σ) = PX c (pic σ) := by
    conv_lhs => rw [← h1]
    rw [← mul_assoc, col_swap he v (pic_even σ v), h1]
  have h3 := congrArg star h2
  rwa [star_mul, star_col he, ec_pic] at h3

theorem star_PX_Q (σ : Bd L) (κ : Site L → Fin 3) : star (PX c (pic σ)) * Q c κ = if κ = mk ∅ (holes σ) then star (PX c (pic σ)) else 0 := by
  by_cases h : κ = mk ∅ (holes σ)
  · rw [if_pos h, h]
    have key : ∀ l : List (Site L), star (PX c (pic σ)) * (l.map fun v => col c v (mk ∅ (holes σ) v)).prod = star (PX c (pic σ)) := by
      intro l
      induction l with
      | nil => simp
      | cons v l ih => rw [List.map_cons, List.prod_cons, ← mul_assoc, star_PX_col he, ih]
    exact key _
  · rw [if_neg h]
    obtain ⟨v, hv⟩ := Function.ne_iff.mp h
    rw [← star_PX_col he σ v, mul_assoc, col_Q he, if_neg hv, mul_zero]

/-- A state without bad sites and bad bonds is a sum over the `σ`. -/
theorem sigma_sum {y : H} (h1 : ∀ v, good c v y = y) (h2 : ∀ v j, bond c v j y = y) : ∑ σ : Bd L, PX c (pic σ) (star (PX c (pic σ)) y) = y := by
  conv_rhs => rw [← good_sum he h1]
  rw [← sum_image (f := fun b => PX c b (star (PX c b) y)) (g := (pic : Bd L → Pic L)) (s := univ) fun a _ b _ h => pic_inj h]
  refine sum_subset (fun b hb => ?_) fun b hb hn => ?_
  · obtain ⟨σ, -, rfl⟩ := mem_image.mp hb
    exact Fintype.mem_piFinset.mpr (pic_even σ)
  · have hb' := Fintype.mem_piFinset.mp hb
    have h3 : ∃ v j, ¬ (fwd j ∈ b v ↔ bwd j ∉ b (v + step j)) := by
      by_contra hno
      push_neg at hno
      obtain ⟨σ, hσ⟩ := pic_surj hb' fun v j => by have := hno v j; tauto
      exact hn (mem_image.mpr ⟨σ, mem_univ _, hσ⟩)
    obtain ⟨v, j, h4⟩ := h3
    have h5 : star (PX c b) * bond c v j = ((if fwd j ∈ b v then (1 : ℂ) else 0) + if bwd j ∈ b (v + step j) then 1 else 0) • star (PX c b) := by
      have h6 : bond c v j * PX c b = ((if fwd j ∈ b v then (1 : ℂ) else 0) + if bwd j ∈ b (v + step j) then 1 else 0) • PX c b := by
        rw [bond, add_mul, num_PX he hb', num_PX he hb', add_smul]
        congr 1 <;> split_ifs <;> simp
      have h7 := congrArg star h6
      rw [star_mul, star_bond, star_smul] at h7
      rw [h7]; congr 1; split_ifs <;> simp
    have h8 : star (PX c b) y = ((if fwd j ∈ b v then (1 : ℂ) else 0) + if bwd j ∈ b (v + step j) then 1 else 0) • star (PX c b) y := by
      conv_lhs => rw [← h2 v j, ← ContinuousLinearMap.mul_apply, h5]
      rfl
    have h9 : star (PX c b) y = 0 := by
      by_cases a1 : fwd j ∈ b v <;> by_cases a2 : bwd j ∈ b (v + step j)
      · rw [if_pos a1, if_pos a2, add_smul, one_smul] at h8; exact left_eq_add.mp h8
      · exact absurd (by tauto) h4
      · exact absurd (by tauto) h4
      · rw [if_neg a1, if_neg a2, add_zero, zero_smul] at h8; exact h8
    rw [h9, map_zero]

theorem star_VV : star (VV c) = VV c := by rw [← PX_self he (pic_even (0 : Bd L)), star_mul, star_star]

theorem PX_inner (σ τ ρ : Bd L) (x y : H) : ⟪PX c (pic σ) x, PX c (pic τ) (star (PX c (pic ρ)) y)⟫_ℂ = if σ = τ then ⟪x, star (PX c (pic ρ)) y⟫_ℂ else 0 := by
  rw [← inner_star, ← ContinuousLinearMap.mul_apply]
  by_cases h : σ = τ
  · subst h
    have h1 : VV c * star (PX c (pic ρ)) = star (PX c (pic ρ)) := by
      have := congrArg star (PX_VV he (pic_even ρ)); rwa [star_mul, star_VV he] at this
    rw [if_pos rfl, PX_self he (pic_even σ), ← ContinuousLinearMap.mul_apply, h1]
  · rw [if_neg h, PX_ne he (pic_even σ) (pic_even τ) fun e => h (pic_inj e)]; simp

theorem star_PX_hop (hL : 3 ≤ L) {σ : Bd L} {v : Site L} {j : Fin 3} (h : bdr σ v = 1 ∧ bdr σ (v + step j) = 0) :
    star (PX c (pic (σ + bd v j))) * hop c v j = star (PX c (pic σ)) := by
  have hv := ne_step hL v j
  have h1 := hop_pic he hL σ v j
  rw [if_pos h] at h1
  have F := pairFrame he hv
  have h2 : star (hop c v j) * hop c v j = ∑ A ∈ evens, ∑ B ∈ evens, if site ∉ A ∧ site ∈ B ∧ (fwd j ∈ A ↔ bwd j ∉ B) then
      swap c v A A * swap c (v + step j) B B else 0 := by
    rw [hop_eq he hv, F.star_mv_mv (Act_sub j _) _ (fun q hq => turn_mem j (Act_sub j _ hq)) (turn_inj j _), mv, Act, sum_filter, sum_product]
    refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
    rw [swap_eq he, swap_eq he, (siteFrame he v).pair_eq (siteFrame he (v + step j)) (at_disj hv)]
    exact if_congr (by simp) rfl rfl
  have h3 : star (hop c v j) * hop c v j * PX c (pic σ) = PX c (pic σ) := by
    rw [h2, two_PX he (pic_even σ) hv (fun A B => site ∉ A ∧ site ∈ B ∧ (fwd j ∈ A ↔ bwd j ∉ B)) (fun A => A) (fun B => B) fun _ h => h, if_pos]
    · simp only [Function.update_eq_self]
    · rw [mem_site, mem_site, mem_fwd, mem_bwd, add_sub_cancel_right, zm_not, zm_not]; exact ⟨h.1, h.2, Iff.rfl⟩
  have h4 := congrArg star h3
  rw [star_mul, star_mul, star_star, ← mul_assoc, ← star_mul, h1] at h4
  exact h4

/-- A ground state has no bad site, no bad bond and the right number of holes, and the mean of the hops is large. -/
theorem ground_good (hL : 3 ≤ L) {J U K t : ℝ} (ht : 0 < t) (hJ : 6 * t < J) (hU : 6 * t < U) (hK : 0 ≤ K) {Nh Ne : ℕ}
    (hN : Nh + Ne = 4 * Fintype.card (Site L)) (h2 : Nh ≤ Fintype.card (Site L)) (hev : Even Nh) {Ψ : H}
    (hΨ : IsGround c (ham c J U K t) Ne Ψ) : (∀ v, good c v Ψ = Ψ) ∧ (∀ v j, bond c v j Ψ = Ψ) ∧ (∀ κ : Site L → Fin 3, (∃ v, κ v = 0) → Q c κ Ψ = 0) ∧
      (∀ κ : Site L → Fin 3, #(Cl κ 1) ≠ Nh → Q c κ Ψ = 0) ∧ -(xy hL).E Nh ≤ 2 * ∑ v, ∑ j, (⟪Ψ, hop c v j Ψ⟫_ℂ).re := by
  obtain ⟨Φ, a1, a2, a3⟩ := trial he hL J U K t hN h2 hev
  have en1 := hΨ.least Φ a1 a2
  rw [a3] at en1
  have low1 := lower hL he (J := J) (U := U) (K := K) ht hK hN h2 hΨ.number
  rw [hΨ.norm, one_pow, mul_one] at low1
  have g0 : ∀ v, 0 ≤ (⟪Ψ, (1 - good c v) Ψ⟫_ℂ).re := fun v => by rw [good_cost he]; positivity
  have b0 : ∀ v, 0 ≤ ∑ j, (⟪Ψ, ((bond c v j - 1) ^ 2 : H →L[ℂ] H) Ψ⟫_ℂ).re := fun v => sum_nonneg fun j _ => bond_nonneg he v j Ψ
  have mpos : 0 < min J U - 6 * t := by have := lt_min hJ hU; linarith
  have dre := Dg_re he Ψ
  have d1 : 0 ≤ ∑ v, (⟪Ψ, (1 - good c v) Ψ⟫_ℂ).re := sum_nonneg fun v _ => g0 v
  have d2 : 0 ≤ ∑ v, ∑ j, (⟪Ψ, ((bond c v j - 1) ^ 2 : H →L[ℂ] H) Ψ⟫_ℂ).re := sum_nonneg fun v _ => b0 v
  have d0 : (⟪Ψ, Dg c Ψ⟫_ℂ).re = 0 := by
    refine le_antisymm ?_ (by rw [dre]; linarith)
    by_contra hc
    push_neg at hc
    nlinarith [mul_pos mpos hc]
  have z1 : ∑ v, (⟪Ψ, (1 - good c v) Ψ⟫_ℂ).re = 0 := by linarith
  have z2 : ∑ v, ∑ j, (⟪Ψ, ((bond c v j - 1) ^ 2 : H →L[ℂ] H) Ψ⟫_ℂ).re = 0 := by linarith
  have col0 : ∀ v, col c v 0 Ψ = 0 := fun v => by
    have := (sum_eq_zero_iff_of_nonneg fun v _ => g0 v).mp z1 v (mem_univ _)
    rw [good_cost he] at this
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  have gd : ∀ v, good c v Ψ = Ψ := fun v => by
    have := col0 v
    rw [col, if_pos rfl, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, sub_eq_zero] at this
    exact this.symm
  have bdn : ∀ v j, bond c v j Ψ = Ψ := fun v j => by
    have h3 := (sum_eq_zero_iff_of_nonneg fun v _ => b0 v).mp z2 v (mem_univ _)
    have h4 := (sum_eq_zero_iff_of_nonneg fun j _ => bond_nonneg he v j Ψ).mp h3 j (mem_univ _)
    rw [sq, ContinuousLinearMap.mul_apply] at h4
    have h5 : star (bond c v j - 1) = bond c v j - 1 := by rw [star_sub, star_bond, star_one]
    nth_rewrite 1 [← h5] at h4
    rw [inner_star, re_self] at h4
    have h6 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4)
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, sub_eq_zero] at h6
    exact h6
  have Qbad : ∀ κ : Site L → Fin 3, (∃ v, κ v = 0) → Q c κ Ψ = 0 := fun κ ⟨v, hv⟩ => by
    have h3 := col_Q_ap he κ v 0 Ψ
    rw [if_pos hv] at h3
    rw [← h3, ← ContinuousLinearMap.mul_apply, (comm_Q he (fun w k => col_comm he v w 0 k) κ).eq, ContinuousLinearMap.mul_apply, col0, map_zero]
  have Qcard : ∀ κ : Site L → Fin 3, #(Cl κ 1) ≠ Nh → Q c κ Ψ = 0 := fun κ hκ => by
    have h3 := Dg_ge he hN hΨ.number
    rw [d0] at h3
    have h4 : ∀ κ ∈ (univ : Finset (Site L → Fin 3)), 0 ≤ |(Nh : ℝ) - #(Cl κ 1)| * ‖Q c κ Ψ‖ ^ 2 := fun κ _ => by positivity
    have h5 := (sum_eq_zero_iff_of_nonneg h4).mp (le_antisymm h3 (sum_nonneg h4)) κ (mem_univ _)
    rcases mul_eq_zero.mp h5 with h | h
    · rw [abs_eq_zero, sub_eq_zero] at h; exact absurd (by exact_mod_cast h.symm) hκ
    · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
  have w0 : 0 ≤ ∑ v, ∑ i, ∑ j, (if i < j then (⟪Ψ, (faceOne c v i j - faceTurn c v i j) Ψ⟫_ℂ).re else 0) :=
    sum_nonneg fun v _ => sum_nonneg fun i _ => sum_nonneg fun j _ => by
      split_ifs with h
      exacts [face_nonneg hL he v h.ne Ψ, le_rfl]
  have hopge : -(xy hL).E Nh ≤ 2 * ∑ v, ∑ j, (⟪Ψ, hop c v j Ψ⟫_ℂ).re := by
    rw [ham_re he, z1, z2, mul_zero, mul_zero, add_zero, zero_add] at en1
    have h3 := mul_nonneg (show 0 ≤ K / 2 by linarith) w0
    have h4 : -(t * (2 * ∑ v, ∑ j, (⟪Ψ, hop c v j Ψ⟫_ℂ).re)) ≤ t * (xy hL).E Nh := by linarith
    by_contra hc
    push_neg at hc
    nlinarith [mul_lt_mul_of_pos_left hc ht]
  exact ⟨gd, bdn, Qbad, Qcard, hopge⟩

/-- One colouring in the mean of a hop. -/
theorem hop_piece (hL : 3 ≤ L) (x : H) (v : Site L) (j : Fin 3) (κ : Site L → Fin 3) :
    (if κ v = 1 ∧ κ (v + step j) = 2 then ⟪Q c (κ ∘ Equiv.swap v (v + step j)) x, hop c v j (Q c κ x)⟫_ℂ else 0).re
      ≤ if κ v = 1 ∧ κ (v + step j) = 2 then ‖Q c κ x‖ * ‖Q c (κ ∘ Equiv.swap v (v + step j)) x‖ else 0 := by
  by_cases h : κ v = 1 ∧ κ (v + step j) = 2
  · rw [if_pos h, if_pos h]; exact hop_le hL he x v j κ
  · rw [if_neg h, if_neg h]; exact le_rfl

omit he in
theorem en_sum (hL : 3 ≤ L) (x : H) : ∑ B, en (xy hL).H (rv (hB c x B)) = -(2 * ∑ v : Site L, ∑ j : Fin 3, ∑ κ : Site L → Fin 3,
    if κ v = 1 ∧ κ (v + step j) = 2 then ‖Q c κ x‖ * ‖Q c (κ ∘ Equiv.swap v (v + step j)) x‖ else 0) := by
  have sw : ∑ B, ∑ v, ∑ j, K (hB c x B) v (v + step j) = ∑ v, ∑ j, ∑ B, K (hB c x B) v (v + step j) := by
    rw [sum_comm]; exact sum_congr rfl fun v _ => sum_comm
  have e : ∀ B, en (xy hL).H (rv (hB c x B)) = -(2 * ∑ v, ∑ j, K (hB c x B) v (v + step j)) := en_hB hL x
  rw [sum_congr rfl fun B _ => e B, sum_neg_distrib, ← mul_sum, sw]
  exact congrArg (fun r : ℝ => -(2 * r)) (sum_congr rfl fun v _ => sum_congr rfl fun j _ => K_sum x (ne_step hL v j))

omit he in
theorem eq_of_sums {ι : Type*} (s : Finset ι) {f g : ι → ℝ} (h : ∀ i ∈ s, f i ≤ g i) (hs : ∑ i ∈ s, g i ≤ ∑ i ∈ s, f i) : ∀ i ∈ s, f i = g i :=
  (sum_eq_sum_iff_of_le h).mp (le_antisymm (sum_le_sum h) hs)

omit he in
/-- The comparison states with a bad site are zero. -/
theorem hB_bad {Ψ : H} (Qbad : ∀ κ : Site L → Fin 3, (∃ v, κ v = 0) → Q c κ Ψ = 0) {B : Finset (Site L)} (hB' : B ≠ ∅) (S : Finset (Site L)) :
    Q c (mk B S) Ψ = 0 := by
  obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr hB'
  exact Qbad _ ⟨v, (mk0 B S v).mpr hv⟩

theorem cmp_one {Ψ : H} (hn : ‖Ψ‖ = 1) (Qbad : ∀ κ : Site L → Fin 3, (∃ v, κ v = 0) → Q c κ Ψ = 0) : ∑ S, ‖Q c (mk ∅ S) Ψ‖ ^ 2 = 1 := by
  have h3 := parseval he Ψ
  rw [hn, one_pow, colour_sum, sum_eq_single_of_mem ∅ (mem_univ _) fun B _ hB' => sum_eq_zero fun S _ => by rw [hB_bad Qbad hB' S]; simp] at h3
  rw [h3]; exact sum_congr rfl fun S _ => by rw [if_pos (disjoint_empty_right S)]

omit he in
theorem cmp_en (hL : 3 ≤ L) {Ψ : H} (Qbad : ∀ κ : Site L → Fin 3, (∃ v, κ v = 0) → Q c κ Ψ = 0) :
    ∑ B, en (xy hL).H (rv (hB c Ψ B)) = en (xy hL).H (rv (hB c Ψ ∅)) := by
  refine sum_eq_single_of_mem ∅ (mem_univ _) fun B _ hB' => ?_
  have h : rv (hB c Ψ B) = 0 := hc_ext fun S => by
    rw [rv_ap, hB, hB_bad Qbad hB' S, norm_zero, ite_self]; simp
  rw [h, en, map_zero, inner_zero_left]; rfl

/-- **The comparison state of a ground state is the ground state of the bosons**, and every hop sends one part of the state to another. -/
theorem ground_eqn (hL : 3 ≤ L) {J U K t : ℝ} (ht : 0 < t) (hJ : 6 * t < J) (hU : 6 * t < U) (hK : 0 ≤ K) {Nh Ne : ℕ}
    (hN : Nh + Ne = 4 * Fintype.card (Site L)) (h2 : Nh ≤ Fintype.card (Site L)) (hev : Even Nh) {Ψ : H}
    (hΨ : IsGround c (ham c J U K t) Ne Ψ) : ∃ u : Finset (Site L) → ℝ, (∀ S, u S = ‖Q c (mk ∅ S) Ψ‖) ∧ (∀ S, #S ≠ Nh → u S = 0) ∧ (∀ S, #S = Nh → u S ≠ 0) ∧
      (xy hL).GS Nh (rv u) ∧ ∀ (v : Site L) (j : Fin 3) (κ : Site L → Fin 3), κ v = 1 ∧ κ (v + step j) = 2 →
      (‖Q c κ Ψ‖ : ℂ) • Q c (κ ∘ Equiv.swap v (v + step j)) Ψ = (‖Q c (κ ∘ Equiv.swap v (v + step j)) Ψ‖ : ℂ) • hop c v j (Q c κ Ψ) := by
  obtain ⟨-, -, Qbad, Qcard, hopge⟩ := ground_good he hL ht hJ hU hK hN h2 hev hΨ
  have uone := cmp_one he hΨ.norm Qbad
  have ensum := (cmp_en hL Qbad).symm.trans (en_sum hL Ψ)
  have uv : ∀ S, hB c Ψ ∅ S = ‖Q c (mk ∅ S) Ψ‖ := fun S => if_pos (disjoint_empty_right S)
  rw [← sum_congr rfl fun S _ => congrArg (· ^ 2) (uv S)] at uone
  have usupp : ∀ S, #S ≠ Nh → hB c Ψ ∅ S = 0 := fun S hS => by
    rw [uv, Qcard _ (by rwa [(mk_cl (disjoint_empty_right S)).2]), norm_zero]
  have u1 : ∀ S, 0 ≤ hB c Ψ ∅ S := hB_nonneg Ψ ∅
  generalize hB c Ψ ∅ = u at uone ensum uv usupp u1
  have rn : ‖rv u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, ← uone]
    exact sum_congr rfl fun S _ => by rw [rv_ap, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have rm : rv u ∈ hs (Tor 3 L) Nh := fun S hS => by rw [rv_ap, usupp S hS]; rfl
  have le1 : ∀ (v : Site L) (j : Fin 3), (⟪Ψ, hop c v j Ψ⟫_ℂ).re ≤ ∑ κ : Site L → Fin 3,
      if κ v = 1 ∧ κ (v + step j) = 2 then ‖Q c κ Ψ‖ * ‖Q c (κ ∘ Equiv.swap v (v + step j)) Ψ‖ else 0 := fun v j => by
    rw [hop_split he (ne_step hL v j), Complex.re_sum]; exact sum_le_sum fun κ _ => hop_piece he hL Ψ v j κ
  have le2 := sum_le_sum fun (v : Site L) (_ : v ∈ univ) => sum_le_sum fun (j : Fin 3) (_ : j ∈ univ) => le1 v j
  have low := (xy hL).E_le h2 _ rm
  rw [rn, mul_one] at low
  have gs : (xy hL).GS Nh (rv u) := gs_of _ h2 rm ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp rn)
    (fun S => by rw [rv_ap]; exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact u1 S⟩) (by linarith)
  have u0 : ∀ S, #S = Nh → u S ≠ 0 := fun S hS h3 => by
    have := (xy hL).ne_zero h2 gs.mem (norm_ne_zero_iff.mp (by rw [gs.norm]; exact one_ne_zero)) gs.eig hS
    rw [rv_ap, h3] at this; exact this (by norm_num)
  refine ⟨u, uv, usupp, u0, gs, fun v j κ hκ => ?_⟩
  have s1 := eq_of_sums univ (fun (v : Site L) _ => sum_le_sum fun (j : Fin 3) (_ : j ∈ univ) => le1 v j) (by linarith) v (mem_univ _)
  have s2 := eq_of_sums univ (fun (j : Fin 3) _ => le1 v j) s1.ge j (mem_univ _)
  rw [hop_split he (ne_step hL v j), Complex.re_sum] at s2
  have s3 := eq_of_sums univ (fun (κ : Site L → Fin 3) _ => hop_piece he hL Ψ v j κ) s2.ge κ (mem_univ _)
  rw [if_pos hκ, if_pos hκ] at s3
  exact cs_eq (norm_hop_le he (ne_step hL v j) _) s3.ge

omit he in
theorem holes_card (hL : 3 ≤ L) {σ : Bd L} {v : Site L} {j : Fin 3} (h : bdr σ v ≠ bdr σ (v + step j)) : #(holes (σ + bd v j)) = #(holes σ) :=
  (congrArg Finset.card (holes_turn hL h)).trans (Finset.card_smul_finset _ _)

/-- The coefficient of a picture after a hop. -/
theorem co_move (hL : 3 ≤ L) {Ψ : H} {u : Finset (Site L) → ℝ} (uv : ∀ S, u S = ‖Q c (mk ∅ S) Ψ‖)
    (eqn : ∀ (v : Site L) (j : Fin 3) (κ : Site L → Fin 3), κ v = 1 ∧ κ (v + step j) = 2 →
      (‖Q c κ Ψ‖ : ℂ) • Q c (κ ∘ Equiv.swap v (v + step j)) Ψ = (‖Q c (κ ∘ Equiv.swap v (v + step j)) Ψ‖ : ℂ) • hop c v j (Q c κ Ψ))
    {σ : Bd L} {v : Site L} {j : Fin 3} (h : bdr σ v = 1 ∧ bdr σ (v + step j) = 0) :
    (u (holes σ) : ℂ) • star (PX c (pic (σ + bd v j))) Ψ = (u (holes (σ + bd v j)) : ℂ) • star (PX c (pic σ)) Ψ := by
  have coQ : ∀ σ : Bd L, star (PX c (pic σ)) (Q c (mk ∅ (holes σ)) Ψ) = star (PX c (pic σ)) Ψ := fun σ => by
    have := star_PX_Q he σ (mk ∅ (holes σ))
    rw [if_pos rfl] at this
    exact congrArg (fun Z : H →L[ℂ] H => Z Ψ) this
  have m1 : v ∈ holes σ := mem_holes.mpr h.1
  have m2 : v + step j ∉ holes σ := fun hh => by have := mem_holes.mp hh; rw [h.2] at this; exact absurd this (by decide)
  have h3 := eqn v j (mk ∅ (holes σ)) ⟨(mk1 _ _ _).mpr ⟨notMem_empty _, m1⟩, (mk2 _ _ _).mpr ⟨notMem_empty _, m2⟩⟩
  have h4 : mk ∅ (holes (σ + bd v j)) = mk ∅ (holes σ) ∘ Equiv.swap v (v + step j) :=
    (congrArg (mk ∅) (holes_turn hL (by rw [h.1, h.2]; decide))).trans (mk_swap _ _ _)
  have h6 := coQ (σ + bd v j)
  have h7 := uv (holes (σ + bd v j))
  have h8 := star_PX_hop he hL h
  rw [h4] at h6 h7
  rw [uv (holes σ), h7]
  generalize star (PX c (pic (σ + bd v j))) = Z at h6 h8 ⊢
  generalize Q c (mk ∅ (holes σ) ∘ Equiv.swap v (v + step j)) Ψ = a at h3 h6 ⊢
  have h5 := congrArg (fun y : H => Z y) h3
  simp only [map_smul] at h5
  rw [h6, ← ContinuousLinearMap.mul_apply Z, h8, coQ] at h5
  exact h5

/-- **All coefficients are the coefficients of the bosons times one vector.** -/
theorem co_const (hL : 3 ≤ L) {Nh : ℕ} (h1 : 1 ≤ Nh) (h2 : Nh < Fintype.card (Site L)) (hev : Even Nh) {Ψ : H} {u : Finset (Site L) → ℝ}
    (uv : ∀ S, u S = ‖Q c (mk ∅ S) Ψ‖) (us : ∀ S, #S ≠ Nh → u S = 0) (u0 : ∀ S, #S = Nh → u S ≠ 0)
    (eqn : ∀ (v : Site L) (j : Fin 3) (κ : Site L → Fin 3), κ v = 1 ∧ κ (v + step j) = 2 →
      (‖Q c κ Ψ‖ : ℂ) • Q c (κ ∘ Equiv.swap v (v + step j)) Ψ = (‖Q c (κ ∘ Equiv.swap v (v + step j)) Ψ‖ : ℂ) • hop c v j (Q c κ Ψ)) :
    ∃ χ₀ : H, ∀ σ : Bd L, star (PX c (pic σ)) Ψ = (u (holes σ) : ℂ) • χ₀ := by
  have one : ∀ (σ : Bd L) (v : Site L) (j : Fin 3), bdr σ v = 1 ∧ bdr σ (v + step j) = 0 →
      ((u (holes (σ + bd v j)) : ℂ))⁻¹ • star (PX c (pic (σ + bd v j))) Ψ = ((u (holes σ) : ℂ))⁻¹ • star (PX c (pic σ)) Ψ := fun σ v j h => by
    have h3 := co_move he hL uv eqn h
    have h5 := holes_card hL (σ := σ) (v := v) (j := j) (by rw [h.1, h.2]; decide)
    by_cases hc : #(holes σ) = Nh
    · have p1 : (u (holes σ) : ℂ) ≠ 0 := by exact_mod_cast u0 _ hc
      have p2 : (u (holes (σ + bd v j)) : ℂ) ≠ 0 := by exact_mod_cast u0 _ (h5.trans hc)
      generalize (u (holes (σ + bd v j)) : ℂ) = r at h3 p2 ⊢
      generalize (u (holes σ) : ℂ) = q at h3 p1 ⊢
      rw [inv_smul_eq_iff₀ p2, smul_comm, ← h3, inv_smul_smul₀ p1]
    · have z1 := us _ hc
      have z2 := us (holes (σ + bd v j)) fun e => hc (h5.symm.trans e)
      rw [z1, z2]; simp
  have χm : ∀ (σ : Bd L) (v : Site L) (j : Fin 3), bdr σ v ≠ bdr σ (v + step j) →
      (fun σ : Bd L => ((u (holes σ) : ℂ))⁻¹ • star (PX c (pic σ)) Ψ) (σ + bd v j) = (fun σ : Bd L => ((u (holes σ) : ℂ))⁻¹ • star (PX c (pic σ)) Ψ) σ := by
    intro σ v j h
    beta_reduce
    have hv := ne_step hL v j
    rcases zm (bdr σ v) with a | a
    · have b : bdr σ (v + step j) = 1 := (zm_ne _).mp fun e => h (a.trans e.symm)
      have h3 := one (σ + bd v j) v j (by
        rw [bdr_add, bdr_add, bdr_bd, bdr_bd, if_pos rfl, if_neg hv, if_neg hv.symm, if_pos rfl, a, b]; decide)
      have e : σ + bd v j + bd v j = σ := by
        rw [add_assoc, show bd v j + bd v j = 0 from funext fun _ => zm_self _, add_zero]
      rw [e] at h3
      exact h3.symm
    · exact one σ v j ⟨a, (zm_ne1 _).mp fun e => h (a.trans e.symm)⟩
  obtain ⟨S₀, -, hS₀⟩ := exists_subset_card_eq (s := (univ : Finset (Site L))) (n := Nh) (by simpa using h2.le)
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ : Bd L, #(holes σ) = Nh := by
    obtain ⟨σ, hσ⟩ := exists_bdr (fun v => if v ∈ S₀ then (1 : ZMod 2) else 0) (by
      rw [sum_ite_mem, univ_inter, sum_const, hS₀, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff]; exact hev.two_dvd)
    refine ⟨σ, ?_⟩
    rw [show holes σ = S₀ by ext v; rw [mem_holes, hσ]; by_cases h : v ∈ S₀ <;> simp [h], hS₀]
  refine ⟨((u (holes σ₀) : ℂ))⁻¹ • star (PX c (pic σ₀)) Ψ, fun σ => ?_⟩
  by_cases hc : #(holes σ) = Nh
  · have h3 := connected (χ := fun σ : Bd L => ((u (holes σ) : ℂ))⁻¹ • star (PX c (pic σ)) Ψ) hL χm (hc.trans hσ₀.symm) (by omega) (by omega)
    beta_reduce at h3
    rw [← h3, smul_inv_smul₀ (by exact_mod_cast u0 _ hc)]
  · have h3 := star_PX_Q he σ (mk ∅ (holes σ))
    rw [if_pos rfl] at h3
    have h4 := us _ hc
    have h5 : Q c (mk ∅ (holes σ)) Ψ = 0 := norm_eq_zero.mp ((uv _).symm.trans h4)
    rw [h4, ← h3, ContinuousLinearMap.mul_apply, h5, map_zero]; simp

/-- The pictures with the same holes `S` share the weight of the boson configuration `S`. -/
theorem fib {Nh : ℕ} {Ψ χ₀ : H} (gd : ∀ v, good c v Ψ = Ψ) (bdn : ∀ v j, bond c v j Ψ = Ψ) {u : Finset (Site L) → ℝ}
    (uv : ∀ S, u S = ‖Q c (mk ∅ S) Ψ‖) (u0 : ∀ S, #S = Nh → u S ≠ 0) (coe : ∀ σ : Bd L, star (PX c (pic σ)) Ψ = (u (holes σ) : ℂ) • χ₀)
    {S : Finset (Site L)} (hS : #S = Nh) : ∑ σ ∈ univ.filter (fun σ : Bd L => holes σ = S), ‖χ₀‖ ^ 2 = 1 := by
  set y := Q c (mk ∅ S) Ψ with hy
  have cmg : ∀ v, good c v y = y := fun v => by
    rw [hy, ← ContinuousLinearMap.mul_apply, (comm_Q he (Z := good c v) (fun w k => by
      rw [good_col he]; exact (col_comm he _ _ _ _).add_left (col_comm he _ _ _ _)) _).eq, ContinuousLinearMap.mul_apply, gd]
  have cmb : ∀ v j, bond c v j y = y := fun v j => by
    rw [hy, ← ContinuousLinearMap.mul_apply, (comm_Q he (Z := bond c v j) (fun w k => (num_comm_col he _ w k).add_left (num_comm_col he _ w k)) _).eq,
      ContinuousLinearMap.mul_apply, bdn]
  have h3 : ‖y‖ ^ 2 = ∑ σ : Bd L, ‖star (PX c (pic σ)) y‖ ^ 2 := by
    have h5 : ⟪y, ∑ σ : Bd L, PX c (pic σ) (star (PX c (pic σ)) y)⟫_ℂ = ⟪y, y⟫_ℂ := by rw [sigma_sum he cmg cmb]
    rw [← re_self, ← h5, inner_sum, Complex.re_sum]
    exact sum_congr rfl fun σ _ => by rw [← star_inner, re_self]
  have h4 : ∀ σ : Bd L, ‖star (PX c (pic σ)) y‖ ^ 2 = if holes σ = S then u S ^ 2 * ‖χ₀‖ ^ 2 else 0 := fun σ => by
    have h6 := congrArg (fun Z : H →L[ℂ] H => Z Ψ) (star_PX_Q he σ (mk ∅ S))
    beta_reduce at h6
    rw [ContinuousLinearMap.mul_apply, ← hy] at h6
    by_cases e : holes σ = S
    · rw [if_pos (by rw [e]), coe, e] at h6
      rw [if_pos e, h6, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · rw [if_neg (fun h5 => e (by
        have := congrArg (fun κ => Cl κ 1) h5
        beta_reduce at this
        rw [(mk_cl (disjoint_empty_right _)).2, (mk_cl (disjoint_empty_right _)).2] at this
        exact this.symm))] at h6
      rw [if_neg e, h6]; simp
  rw [sum_congr rfl fun σ _ => h4 σ, ← sum_filter, ← mul_sum, hy, ← uv] at h3
  have h7 : u S ^ 2 ≠ 0 := pow_ne_zero 2 (u0 S hS)
  exact mul_left_cancel₀ h7 (h3.symm.trans (mul_one _).symm)

/-- The image of a good state under `pairOut`. -/
theorem pairOut_sum (hL : 3 ≤ L) {Ψ : H} (gd : ∀ v, good c v Ψ = Ψ) (bdn : ∀ v j, bond c v j Ψ = Ψ) (v : Site L) (j : Fin 3) :
    pairOut c v j Ψ = ∑ σ : Bd L, if bdr σ v = 0 ∧ bdr σ (v + step j) = 0 then PX c (pic (σ + bd v j)) (star (PX c (pic σ)) Ψ) else 0 := by
  have h1 : pairOut c v j Ψ = ∑ σ : Bd L, pairOut c v j (PX c (pic σ) (star (PX c (pic σ)) Ψ)) := by rw [← map_sum, sigma_sum he gd bdn]
  refine h1.trans (sum_congr rfl fun σ _ => ?_)
  have h2 := congrArg (fun Z : H →L[ℂ] H => Z (star (PX c (pic σ)) Ψ)) (pairOut_pic he hL σ v j)
  beta_reduce at h2
  rw [ContinuousLinearMap.mul_apply] at h2
  rw [h2]; split_ifs <;> rfl

omit he in
/-- Turning two disjoint bonds moves two holes from the ends of one to the ends of the other. -/
theorem holes_two (hL : 3 ≤ L) {σ : Bd L} {v v' : Site L} {j j' : Fin 3} (n1 : v ≠ v') (n2 : v ≠ v' + step j') (n3 : v + step j ≠ v') (n4 : v + step j ≠ v' + step j')
    (c1 : bdr σ v = 0 ∧ bdr σ (v + step j) = 0) (c2 : bdr σ v' = 1 ∧ bdr σ (v' + step j') = 1) :
    holes (σ + bd v j + bd v' j') = (Equiv.swap v' v * Equiv.swap (v' + step j') (v + step j)) • holes σ := by
  have hvw := ne_step hL v j
  have hvw' := ne_step hL v' j'
  ext z
  rw [mul_smul, mem_sw, mem_sw, mem_holes, mem_holes, bdr_add, bdr_add, bdr_bd, bdr_bd]
  by_cases e1 : z = v'
  · rw [e1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne n2 hvw, if_neg (Ne.symm n1), if_neg (Ne.symm n3), if_pos rfl, if_neg hvw', c1.1, c2.1]; decide
  by_cases e2 : z = v
  · rw [e2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hvw' (Ne.symm n3), if_pos rfl, if_neg hvw, if_neg n1, if_neg n2, c1.1, c2.1]; decide
  rw [Equiv.swap_apply_of_ne_of_ne e1 e2, if_neg e1, if_neg e2]
  by_cases e3 : z = v' + step j'
  · rw [e3, Equiv.swap_apply_left, if_neg (Ne.symm n4), if_pos rfl, c1.2, c2.2]; decide
  by_cases e4 : z = v + step j
  · rw [e4, Equiv.swap_apply_right, if_pos rfl, if_neg n4, c1.2, c2.2]; decide
  rw [Equiv.swap_apply_of_ne_of_ne e3 e4, if_neg e3, if_neg e4]; simp

/-- One term of the correlation. -/
theorem corr_term (hL : 3 ≤ L) {Ψ χ₀ : H} {u : Finset (Site L) → ℝ} (coe : ∀ σ : Bd L, star (PX c (pic σ)) Ψ = (u (holes σ) : ℂ) • χ₀)
    {v v' : Site L} {j j' : Fin 3} (n1 : v ≠ v') (n2 : v ≠ v' + step j') (n3 : v + step j ≠ v') (n4 : v + step j ≠ v' + step j') (σ : Bd L) :
    (⟪(if bdr σ v = 0 ∧ bdr σ (v + step j) = 0 then PX c (pic (σ + bd v j)) (star (PX c (pic σ)) Ψ) else 0),
      ∑ τ : Bd L, if bdr τ v' = 0 ∧ bdr τ (v' + step j') = 0 then PX c (pic (τ + bd v' j')) (star (PX c (pic τ)) Ψ) else 0⟫_ℂ).re
    = (if v' ∈ holes σ ∧ v' + step j' ∈ holes σ ∧ v ∉ holes σ ∧ v + step j ∉ holes σ then
        u (holes σ) * u ((Equiv.swap v' v * Equiv.swap (v' + step j') (v + step j)) • holes σ) else 0) * ‖χ₀‖ ^ 2 := by
  have hvw' := ne_step hL v' j'
  have two : ∀ D : Bd L, D + D = 0 := fun D => funext fun _ => zm_self _
  have nh : ∀ z, z ∉ holes σ ↔ bdr σ z = 0 := fun z => (not_congr mem_holes).trans (zm_ne1 _)
  by_cases c1 : bdr σ v = 0 ∧ bdr σ (v + step j) = 0
  · rw [if_pos c1, inner_sum]
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = σ + bd v j + bd v' j' := ⟨_, rfl⟩
    have τe : τ + bd v' j' = σ + bd v j := by rw [hτ, add_assoc, two, add_zero]
    have bv' : bdr τ v' = bdr σ v' + 1 := by
      rw [hτ, bdr_add, bdr_add, bdr_bd, bdr_bd, if_neg (Ne.symm n1), if_neg (Ne.symm n3), if_pos rfl, if_neg hvw']; ring
    have bw' : bdr τ (v' + step j') = bdr σ (v' + step j') + 1 := by
      rw [hτ, bdr_add, bdr_add, bdr_bd, bdr_bd, if_neg (Ne.symm n2), if_neg (Ne.symm n4), if_neg hvw'.symm, if_pos rfl]; ring
    have cc : (bdr τ v' = 0 ∧ bdr τ (v' + step j') = 0) ↔ (bdr σ v' = 1 ∧ bdr σ (v' + step j') = 1) := by rw [bv', bw', zm_add1, zm_add1]
    rw [sum_eq_single_of_mem τ (mem_univ _)]
    · by_cases c2 : bdr σ v' = 1 ∧ bdr σ (v' + step j') = 1
      · have hh : holes τ = (Equiv.swap v' v * Equiv.swap (v' + step j') (v + step j)) • holes σ :=
          (congrArg holes hτ).trans (holes_two hL n1 n2 n3 n4 c1 c2)
        rw [if_pos (cc.mpr c2), if_pos ⟨mem_holes.mpr c2.1, mem_holes.mpr c2.2, (nh _).mpr c1.1, (nh _).mpr c1.2⟩, τe, PX_inner he, if_pos rfl, coe σ, coe τ, hh,
          inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, re_self]
      · rw [if_neg fun h => c2 (cc.mp h), inner_zero_right, if_neg fun h => c2 ⟨mem_holes.mp h.1, mem_holes.mp h.2.1⟩, zero_mul]; rfl
    · intro ρ _ hρ
      by_cases c3 : bdr ρ v' = 0 ∧ bdr ρ (v' + step j') = 0
      · rw [if_pos c3, PX_inner he, if_neg]
        intro e
        apply hρ
        rw [hτ, e, add_assoc, two, add_zero]
      · rw [if_neg c3, inner_zero_right]
  · rw [if_neg c1, inner_zero_left, if_neg fun h => c1 ⟨(nh _).mp h.2.2.1, (nh _).mp h.2.2.2⟩, zero_mul]; rfl

/-- **All ground states.** -/
theorem ground_corr (hL : 3 ≤ L) {J U K t : ℝ} (ht : 0 < t) (hJ : 6 * t < J) (hU : 6 * t < U) (hK : 0 ≤ K) {Nh Ne : ℕ}
    (hN : Nh + Ne = 4 * Fintype.card (Site L)) (h1 : 1 ≤ Nh) (h2 : Nh < Fintype.card (Site L)) (hev : Even Nh) {Ψ : H}
    (hΨ : IsGround c (ham c J U K t) Ne Ψ) : ∃ f, (xy hL).GS Nh f ∧ ∀ (v : Site L) (j : Fin 3) (v' : Site L) (j' : Fin 3),
      Disjoint ({v, v + step j} : Finset (Site L)) {v', v' + step j'} →
      (⟪Ψ, star (pairOut c v j) (pairOut c v' j' Ψ)⟫_ℂ).re = GG (fun S => (f S).re) v' (v' + step j') v (v + step j) := by
  obtain ⟨gd, bdn, -, -, -⟩ := ground_good he hL ht hJ hU hK hN h2.le hev hΨ
  obtain ⟨u, uv, us, u0, gs, eqn⟩ := ground_eqn he hL ht hJ hU hK hN h2.le hev hΨ
  obtain ⟨χ₀, coe⟩ := co_const he hL h1 h2 hev uv us u0 eqn
  refine ⟨rv u, gs, ?_⟩
  intro v j v' j' hd
  simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton, not_or] at hd
  obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hd
  rw [inner_star, pairOut_sum he hL gd bdn v j, pairOut_sum he hL gd bdn v' j', sum_inner, Complex.re_sum,
    sum_congr rfl fun σ _ => corr_term he hL coe n1 n2 n3 n4 σ, GG, sum_filter,
    ← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun σ : Bd L => holes σ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun S _ => ?_
  have e1 : ∑ σ ∈ univ.filter (fun σ : Bd L => holes σ = S), (if v' ∈ holes σ ∧ v' + step j' ∈ holes σ ∧ v ∉ holes σ ∧ v + step j ∉ holes σ then
      u (holes σ) * u ((Equiv.swap v' v * Equiv.swap (v' + step j') (v + step j)) • holes σ) else 0) * ‖χ₀‖ ^ 2
      = (if v' ∈ S ∧ v' + step j' ∈ S ∧ v ∉ S ∧ v + step j ∉ S then u S * u ((Equiv.swap v' v * Equiv.swap (v' + step j') (v + step j)) • S) else 0)
        * ∑ σ ∈ univ.filter (fun σ : Bd L => holes σ = S), ‖χ₀‖ ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun σ hσ => by rw [(mem_filter.mp hσ).2]
  rw [e1]
  simp only [rv_ap, Complex.ofReal_re]
  by_cases hS : #S = Nh
  · rw [fib he gd bdn uv u0 coe hS, mul_one]
  · rw [us S hS]; simp
end

end Doped
