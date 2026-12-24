/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Repulsion.Near

/-!
# The five-site block with repulsion satisfies the hypotheses of the general theorem
`five`: there is `E₀` such that the block `κV E₀` satisfies (P1), (P2), and `J₀ ≥ 13`, `0 ≤ an ≤ 1/4`.
-/

open Matrix Finset GD EF MeasureTheory
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

set_option maxRecDepth 100000

noncomputable section

namespace RB
open OpIneq (kf)

theorem oz_c (s : Bool) (f : ℕ → ℤ) : oz s (fun i => ((f i : ℤ) : ℚ)) = fun i => ((ozZ s f i : ℤ) : ℚ) := by
  funext i; unfold oz ozZ sb; simp only [az_c]; push_cast; rfl
theorem oo_sv (s : Bool) (d : ℕ) (f : ℕ → ℤ) : oo ωV s *ᵥ sv d f = sv d (ozZ s f) := by
  unfold sv Vi; rw [mulVec_smul, oo_Ve, oz_c]
theorem ooN (s : Bool) : ‖(oo ωV s : Mat Orb5)‖ ≤ 104 := by
  refine (EF.PB.oo_norm ωV s).trans (le_of_eq ?_)
  unfold EF.PB.qq; simp only [sum_orb, ωV_oT, Fintype.sum_bool, Fin.sum_univ_five, cz] <;> norm_num [Matrix.cons_val]
theorem sup_num {RT k N d m : ℕ} (hs : supOK RT k = true) (hk : ∀ i : Fin 1024, ky i.val = k → pc i.val = m) (S : Finset Orb5) (h : sv d (vk RT N) S ≠ 0) : S.card = m :=
  Vi_num (vk_sup hs N) hk S fun e => h (by unfold sv; rw [Pi.smul_apply, e, smul_zero])

section corr
variable {E₀ : ℝ} {f₁ f₂ : Finset Orb5 → ℂ}
set_option maxHeartbeats 1000000 in
/-- **The evolution of one removed electron**, for `f = f₁` (`m = 4`) and `f = f₂` (`m = 6`). -/
theorem corr (H : Pre E₀ (39 / 500) f₁ f₂) (hE : |E₀ - Et| ≤ (2 ^ 30)⁻¹) {f w : Finset Orb5 → ℂ} {m : ℕ} (hf : ∀ S, f S ≠ 0 → S.card = m + 1) (hf1 : star f ⬝ᵥ f = 1) (hm : m = 3 ∨ m = 5) (hw : nm (f - w) ≤ 1 / 10 ^ 8)
    {RT k : ℕ} {cs : List ℕ} {L : List (ℕ × ℤ)} {F : ℕ → ℤ} (hs : supOK RT k = true) (hc : codesOK k cs = true) (hb : bOK RT cs L = true) (hk : ∀ i : Fin 1024, ky i.val = k → pc i.val = m) (hL : L.length ≤ 75)
    (hF : oo ωV false *ᵥ w = sv 40 F) (hFs : ∀ i < 1024, ky i ≠ k → F i = 0) (hd : dOK RT cs F L = true) (p : Finset Orb5 → ℂ) {u : ℝ} (hu : 0 ≤ u) :
    |(star p ⬝ᵥ (ee (kk (κV E₀)) (-u) *ᵥ (oo ωV false *ᵥ f))).re - (L.map fun q => (star p ⬝ᵥ sv 34 (vk RT q.1)).re * Real.exp (-((q.2 : ℝ) / 2 ^ 34 * u))).sum|
      ≤ nm p * (1 / 5000) * Real.exp (-(39 / 500 * u) / 2) ∧ ∀ p : Finset Orb5 → ℂ, |(star p ⬝ᵥ (ee (kk (κV E₀)) (-u) *ᵥ (oo ωV false *ᵥ f))).re| ≤ nm p * 104 * Real.exp (-(39 / 500 * u) / 2) := by
  have hH : (kk (κV E₀) : Mat Orb5)ᴴ = kk (κV E₀) := κV_herm E₀ _ _ car_a
  obtain ⟨P, hP⟩ : ∃ P, P = kb f₁ f₁ + kb f₂ f₂ := ⟨_, rfl⟩
  have PH' : Pᴴ = P := by rw [hP, conjTranspose_add, kb_H, kb_H]
  have PP : P * P = P := by rw [hP, add_mul, mul_add, mul_add, kb_kb, kb_kb, kb_kb, kb_kb, H.u₁, H.u₂, H.o₁₂, H.o₂₁]; simp
  have kP : kk (κV E₀) * P = 0 := by
    have z0 : ∀ v : Finset Orb5 → ℂ, kb 0 v = 0 := fun v => by unfold kb; ext i j; simp [vecMulVec_apply]
    rw [hP, mul_add, mul_kb, mul_kb, H.k₁, H.k₂, z0, z0, add_zero]
  have qH : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, PH']
  have qq' : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, one_mul, mul_sub, mul_one, PP, sub_self, sub_zero]
  have hq : kk (κV E₀) * (1 - P) = kk (κV E₀) := by rw [mul_sub, mul_one, kP, sub_zero]
  have hg : ((39 / 500 : ℝ) : ℂ) • (1 - P) ≤ kk (κV E₀) := by rw [hP]; exact H.gap
  have qy : ∀ {y : Finset Orb5 → ℂ}, star f₁ ⬝ᵥ y = 0 → star f₂ ⬝ᵥ y = 0 → (1 - P) *ᵥ y = y := fun {y} h1 h2 => by
    rw [sub_mulVec, one_mulVec, hP, add_mulVec, kb_vec, kb_vec, h1, h2]; simp
  have y0 : (1 - P) *ᵥ (oo ωV false *ᵥ f) = oo ωV false *ᵥ f := qy (EF.num_zero (EF.PB.Num_oo ωV false) H.n₁ hf (by rcases hm with rfl | rfl <;> norm_num)) (EF.num_zero (EF.PB.Num_oo ωV false) H.n₂ hf (by rcases hm with rfl | rfl <;> norm_num))
  let b : Fin L.length → Finset Orb5 → ℂ := fun j => sv 34 (vk RT L[j.1].1)
  let e : Fin L.length → ℝ := fun j => (L[j.1].2 : ℝ) / 2 ^ 34
  have bf : ∀ j : Fin L.length, _ := fun j => b_facts hs hc hb (List.getElem_mem j.2)
  have b0 : ∀ j ∈ (univ : Finset (Fin L.length)), (1 - P) *ᵥ b j = b j := fun j _ => qy (num_ne H.n₁ (sup_num hs hk) (by rcases hm with rfl | rfl <;> norm_num)) (num_ne H.n₂ (sup_num hs hk) (by rcases hm with rfl | rfl <;> norm_num))
  have r0 : ∑ j ∈ (univ : Finset (Fin L.length)), nm (kk (κV E₀) *ᵥ b j - (e j : ℂ) • b j) ≤ 75 * ((2 ^ 24)⁻¹ + 2 ^ 5 * (2 ^ 30)⁻¹) := by
    have h1 : ∀ j ∈ (univ : Finset (Fin L.length)), nm (kk (κV E₀) *ᵥ b j - (e j : ℂ) • b j) ≤ (2 ^ 24)⁻¹ + 2 ^ 5 * (2 ^ 30)⁻¹ := fun j _ => by
      obtain ⟨a1, a2, -⟩ := bf j
      have h2 : kk (κV E₀) *ᵥ b j - (e j : ℂ) • b j = (kk (kf blockV) *ᵥ sv 34 (vk RT L[j.1].1) - ((Et + (L[j.1].2 : ℝ) / 2 ^ 34 : ℝ) : ℂ) • sv 34 (vk RT L[j.1].1)) - ((E₀ - Et : ℝ) : ℂ) • sv 34 (vk RT L[j.1].1) := by
        show kk (κV E₀) *ᵥ sv 34 (vk RT L[j.1].1) - (((L[j.1].2 : ℝ) / 2 ^ 34 : ℝ) : ℂ) • sv 34 (vk RT L[j.1].1) = _
        rw [kk_κV, sub_mulVec, smul_mulVec, one_mulVec]; push_cast; module
      rw [h2]
      refine (nm_sub _ _).trans (add_le_add a1 ?_)
      rw [nm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul a2 hE (abs_nonneg _) (by positivity)
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (by positivity)
  have d0 : nm (oo ωV false *ᵥ f - ∑ j, b j) ≤ 104 * (1 / 10 ^ 8) + (2 ^ 16)⁻¹ := by
    have h1 : oo ωV false *ᵥ f - ∑ j, b j = oo ωV false *ᵥ (f - w) + sv 40 fun i => F i - 64 * (L.map fun q => vk RT q.1 i).sum := by
      have h2 : (fun i => F i - 64 * (L.map fun q => vk RT q.1 i).sum) = fun i => 1 * F i + ∑ j : Fin L.length, -64 * vk RT L[j.1].1 i := by
        funext i; rw [← Fin.sum_univ_fun_getElem L fun q => vk RT q.1 i, mul_sum, one_mul, sub_eq_add_neg, ← sum_neg_distrib]
        congr 1; exact sum_congr rfl fun j _ => by ring
      rw [h2, mulVec_sub, hF]; unfold sv
      rw [Vi_lin]
      have h3 : ∑ j, b j = (((2 ^ 40 : ℝ)⁻¹ : ℝ) : ℂ) • ∑ j : Fin L.length, (64 : ℂ) • Vi (vk RT L[j.1].1) := by
        rw [smul_sum]; refine sum_congr rfl fun j _ => ?_
        show (((2 ^ 34 : ℝ)⁻¹ : ℝ) : ℂ) • _ = _
        rw [smul_smul]; congr 1; push_cast; norm_num
      rw [h3, smul_add, ← smul_sum]
      have h4 : ∑ j : Fin L.length, ((-64 : ℤ) : ℂ) • Vi (vk RT L[j.1].1) = -∑ j : Fin L.length, (64 : ℂ) • Vi (vk RT L[j.1].1) := by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => by push_cast; rw [neg_smul]
      rw [h4, ← smul_sum]; push_cast; module
    rw [h1]
    refine (nm_add _ _).trans (add_le_add ?_ ?_)
    · refine (nm_mul _ _).trans (mul_le_mul (ooN false) hw (nm_nonneg _) (by norm_num))
    · have h5 : ∀ i < 1024, ky i ≠ k → F i - 64 * (L.map fun q => vk RT q.1 i).sum = 0 := fun i hi hki => by
        rw [hFs i hi hki, List.map_congr_left (g := fun _ => (0 : ℤ)) fun q _ => vk_sup hs q.1 i hi hki]; simp
      have h6 : nm (sv 40 fun i => F i - 64 * (L.map fun q => vk RT q.1 i).sum) ^ 2 ≤ ((2 ^ 16 : ℝ)⁻¹) ^ 2 := by
        rw [sv_nm hc h5, div_le_iff₀ (by positivity)]
        have h7 : (((cs.map fun i => sq1 (F i - 64 * (L.map fun q => vk RT q.1 i).sum)).sum : ℤ) : ℝ) ≤ 2 ^ 48 := by exact_mod_cast of_decide_eq_true hd
        refine h7.trans (le_of_eq ?_); norm_num
      exact (abs_le_of_sq_le_sq' h6 (by positivity)).2
  have key := evo hH qH qq' hq (by norm_num : (0 : ℝ) < 39 / 500) hg univ b0 (e := e) (fun j _ => (bf j).2.2) y0 r0 d0 p hu
  rw [← Fin.sum_univ_fun_getElem L fun q => (star p ⬝ᵥ sv 34 (vk RT q.1)).re * Real.exp (-((q.2 : ℝ) / 2 ^ 34 * u))]
  refine ⟨key.trans ?_, fun p => ?_⟩
  swap
  · have h1 : nm f = 1 := by have := nm_sq f; rw [hf1, Complex.one_re] at this; nlinarith [nm_nonneg f]
    have h2 : nm (oo ωV false *ᵥ f) ≤ 104 := by have := (nm_mul (oo ωV false) f).trans (mul_le_mul_of_nonneg_right (ooN false) (nm_nonneg f)); rwa [h1, mul_one] at this
    refine (ev_dec hH qH qq' hq hg y0 p hu).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (nm_nonneg p)) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (mul_nonneg (nm_nonneg p) (by norm_num))
  have h1 : (104 * (1 / 10 ^ 8) + (2 ^ 16)⁻¹ + 2 / (39 / 500) * (75 * ((2 ^ 24)⁻¹ + 2 ^ 5 * (2 ^ 30)⁻¹)) : ℝ) ≤ 1 / 5000 := by norm_num
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (nm_nonneg p)) (Real.exp_pos _).le
end corr

/-- Trial vector against state in the other factor. -/
theorem split {Y : Mat Orb5} (hY : ‖Y‖ ≤ 104) {f w x : Finset Orb5 → ℂ} (e : nm (f - w) ≤ 1 / 10 ^ 8) (nw : nm w ≤ 1001 / 1000) {c ex : ℝ} (h0 : 0 ≤ ex) (h1 : |(star (Y *ᵥ w) ⬝ᵥ x).re - c| ≤ nm (Y *ᵥ w) * (1 / 5000) * ex)
    (h2 : |(star (Y *ᵥ (f - w)) ⬝ᵥ x).re| ≤ nm (Y *ᵥ (f - w)) * 104 * ex) : |(star (Y *ᵥ f) ⬝ᵥ x).re - c| ≤ 1 / 40 * ex := by
  have e1 : (star (Y *ᵥ f) ⬝ᵥ x).re - c = ((star (Y *ᵥ w) ⬝ᵥ x).re - c) + (star (Y *ᵥ (f - w)) ⬝ᵥ x).re := by
    rw [mulVec_sub, star_sub, sub_dotProduct, Complex.sub_re]; ring
  have a1 : nm (Y *ᵥ w) ≤ 104 * (1001 / 1000) := (nm_mul _ _).trans (mul_le_mul hY nw (nm_nonneg _) (by norm_num))
  have a2 : nm (Y *ᵥ (f - w)) ≤ 104 * (1 / 10 ^ 8) := (nm_mul _ _).trans (mul_le_mul hY e (nm_nonneg _) (by norm_num))
  have b1 : nm (Y *ᵥ w) * (1 / 5000) * ex ≤ 104 * (1001 / 1000) * (1 / 5000) * ex := by gcongr
  have b2 : nm (Y *ᵥ (f - w)) * 104 * ex ≤ 104 * (1 / 10 ^ 8) * 104 * ex := by gcongr
  rw [e1]
  refine (abs_add_le _ _).trans ((add_le_add (h1.trans b1) (h2.trans b2)).trans ?_)
  rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) h0
theorem list_coef {L : List (ℕ × ℤ)} {C : List ℤ} {g : ℕ × ℤ → ℤ} (hC : L.map g = C) {G : ℕ × ℤ → ℝ} (s : ℝ) (hG : ∀ q ∈ L, G q = (g q : ℝ) / 2 ^ 74) (u : ℝ) :
    ((C.zip (L.map (·.2))).map fun a => s * (a.1 : ℝ) / 2 ^ 74 * Real.exp (-((a.2 : ℝ) / 2 ^ 34 * u))).sum = s * (L.map fun q => G q * Real.exp (-((q.2 : ℝ) / 2 ^ 34 * u))).sum := by
  rw [← hC, List.zip_map', List.map_map, sum_mul_list]; congr 1
  refine List.map_congr_left fun q hq => ?_
  rw [hG q hq]; simp only [Function.comp]; ring

theorem neg_sum {β : Type} (L : List β) (G X : β → ℝ) : (L.map fun q => -G q * X q).sum = -(L.map fun q => G q * X q).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem Srange : ∀ k ∈ range 36, ∀ x : ℕ → ℝ, 0 ≤ secQ k x := fun k hk x => by
  have := mem_range.1 hk
  interval_cases k
  exacts [S0 x, S1 x, S2 x, S3 x, S4 x, S5 x, S6 x, S7 x, S8 x, S9 x, S10 x, S11 x, S12 x, S13 x, S14 x, S15 x, S16 x, S17 x, S18 x, S19 x, S20 x, S21 x, S22 x, S23 x, S24 x, S25 x, S26 x, S27 x, S28 x, S29 x, S30 x,
    S31 x, S32 x, S33 x, S34 x, S35 x]
theorem Et_val : Et = -1218994984428 / 2 ^ 34 := by unfold Et EN; norm_num
/-- The energy of a trial vector is below the threshold. -/
theorem ray_lt {w : Finset Orb5 → ℂ} (h1 : nm (kk (kf blockV) *ᵥ w - (Et : ℂ) • w) ≤ (2 ^ 31)⁻¹) (h2 : |nm w ^ 2 - 1| ≤ (2 ^ 36)⁻¹) :
    (star w ⬝ᵥ (kk (kf blockV) *ᵥ w)).re < -567 / 8 * (star w ⬝ᵥ w).re := by
  have e1 : star w ⬝ᵥ (kk (kf blockV) *ᵥ w) = star w ⬝ᵥ (kk (kf blockV) *ᵥ w - (Et : ℂ) • w) + (Et : ℂ) * (star w ⬝ᵥ w) := by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
  have e2 := (abs_le.1 (nm_cs_re w (kk (kf blockV) *ᵥ w - (Et : ℂ) • w))).2
  rw [e1, Complex.add_re, Complex.re_ofReal_mul, ← nm_sq]
  have hEt : Et ≤ -7095 / 100 := by rw [Et_val]; norm_num
  have h5 := mul_le_mul_of_nonneg_right hEt (sq_nonneg (nm w))
  obtain ⟨a1, a2⟩ := abs_le.1 h2
  have w0 := nm_nonneg w
  have w2 : nm w ≤ 2 := by nlinarith
  have e3 := mul_le_mul w2 h1 (nm_nonneg _) (by norm_num)
  have n1 : (2 : ℝ) * (2 ^ 31)⁻¹ ≤ 1 / 10 ^ 8 := by norm_num
  have n2 : (99 / 100 : ℝ) ≤ 1 - (2 ^ 36)⁻¹ := by norm_num
  linarith

theorem ky_pc2 : ∀ i : Fin 1024, (ky i.val = 20 → pc i.val = 5) ∧ (ky i.val = 13 → pc i.val = 3) := by decide +kernel
theorem cr_neg : ((Cr.zip (Bp.map (·.2))).map (·.1)).sum ≤ -2 ^ 74 := by decide +kernel
theorem len_ok : Bp.length = 75 ∧ Bm.length = 40 ∧ (Cp.zip (Bp.map (·.2)) ++ (Cm.map (-·)).zip (Bm.map (·.2))).length = 115 := by decide +kernel
theorem pos_r : ∀ a ∈ Cr.zip (Bp.map (·.2)), 0 < a.2 := by decide +kernel
theorem pos_x : ∀ a ∈ Cp.zip (Bp.map (·.2)) ++ (Cm.map (-·)).zip (Bm.map (·.2)), 0 < a.2 := by decide +kernel
theorem all_range {k : ℕ} {f : ℕ → ℤ} (h : (List.range 1024).all (fun i => decide (ky i = k) || decide (f i = 0)) = true) : ∀ i < 1024, ky i ≠ k → f i = 0 := fun i hi hk => by
  have h1 := List.all_eq_true.1 h i (List.mem_range.2 hi)
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1; exact h1.resolve_left hk

set_option maxHeartbeats 2000000 in
/-- **The five-site block with the same repulsion on every site binds one pair and is an easy-plane block.** -/
theorem five : ∃ (E₀ : ℝ) (B : PB (κV E₀) ωV), 13 ≤ B.J0 ∧ 0 ≤ B.an ∧ B.an ≤ 1 / 4 := by
  obtain ⟨hH, R, hR, ph, -⟩ := blockV_mirror.data
  have hK : (kk (kf blockV) : Mat Orb5)ᴴ = kk (kf blockV) := hH _ _ car_a
  obtain ⟨w₁, hw₁⟩ : ∃ w, w = sv 40 (vk R14 W1) := ⟨_, rfl⟩
  obtain ⟨w₂, hw₂⟩ : ∃ w, w = sv 40 (vk R21 W2) := ⟨_, rfl⟩
  obtain ⟨p1, p2⟩ := w_facts sp14 co14 w1ok; obtain ⟨q1, q2⟩ := w_facts sp21 co21 w2ok
  rw [← hw₁] at p1 p2; rw [← hw₂] at q1 q2
  have c1 : ∀ S, w₁ S ≠ 0 → S.card = 4 := by rw [hw₁]; exact sup_num sp14 fun i => (ky_pc i).1
  have c2 : ∀ S, w₂ S ≠ 0 → S.card = 4 + 2 := by rw [hw₂]; exact sup_num sp21 fun i => (ky_pc i).2.1
  have re1 : ∀ S, conj (w₁ S) = w₁ S := by rw [hw₁]; exact sv_real _ _
  have re2 : ∀ S, conj (w₂ S) = w₂ S := by rw [hw₂]; exact sv_real _ _
  obtain ⟨E₀, f₁, f₂, lt, -, r₁, r₂, n₁, n₂, u₁, u₂, k₁, k₂, s₁, s₂, gap⟩ := exists_pair_sign hR ph hH (n₀ := 4) (by simp [Orb5]) (v₁ := tv 14) (v₂ := tv 21) (Ve_real _) (Ve_real _) tv_num.1 tv_num.2
    (C := 1 / 8) (μ := -567 / 8) (whole Srange) re1 re2 c1 c2 (ray_lt p1 p2) (ray_lt q1 q2)
  -- the trial vectors are near the states
  have nr : ∀ {f f' w : Finset Orb5 → ℂ} {m m' : ℕ}, m ≠ m' → (∀ S, conj (f S) = f S) → (∀ S, conj (w S) = w S) → (∀ S, f S ≠ 0 → S.card = m) → (∀ S, f' S ≠ 0 → S.card = m') → (∀ S, w S ≠ 0 → S.card = m) → star f ⬝ᵥ f = 1 →
      kk (kf blockV) *ᵥ f = (E₀ : ℂ) • f → 0 < (star f ⬝ᵥ w).re → nm (kk (kf blockV) *ᵥ w - (Et : ℂ) • w) ≤ (2 ^ 31)⁻¹ → |nm w ^ 2 - 1| ≤ (2 ^ 36)⁻¹ →
      (∀ χ, star f ⬝ᵥ χ = 0 → star f' ⬝ᵥ χ = 0 → -567 / 8 * (star χ ⬝ᵥ χ).re ≤ (star χ ⬝ᵥ (kk (kf blockV) *ᵥ χ)).re) → nm (f - w) ≤ 1 / 10 ^ 8 ∧ |E₀ - Et| ≤ (2 ^ 30)⁻¹ :=
    fun {f f' w m m'} hmm rf rw' nf nf' nw uf kf' sf h1 h2 hgap => by
      have hc := (dot_real rf rw').symm
      have g1 := hgap (w - (((star f ⬝ᵥ w).re : ℝ) : ℂ) • f) (by rw [dotProduct_sub, dotProduct_smul, uf, ← hc]; simp)
        (num_ne nf' (fun S hS => by
          by_contra e
          have a1 : w S = 0 := by by_contra h; exact e (nw S h)
          have a2 : f S = 0 := by by_contra h; exact e (nf S h)
          exact hS (by simp [a1, a2])) (Ne.symm hmm))
      obtain ⟨b1, b2, b3⟩ := near hK uf kf' hc sf g1 h1 h2 (G := 39 / 500) (by norm_num) (by rw [Et_val]; norm_num)
      refine ⟨b1.trans (by norm_num), ?_⟩
      have c3 : (1 / 2 : ℝ) ≤ (star f ⬝ᵥ w).re := by norm_num at b3; nlinarith
      have h5 := mul_le_mul_of_nonneg_left c3 (abs_nonneg (E₀ - Et))
      have h6 : |E₀ - Et| * (1 / 2) ≤ (2 ^ 31)⁻¹ := h5.trans b2
      norm_num at h6 ⊢; linarith
  obtain ⟨e₁, hE⟩ := nr (by norm_num) r₁ re1 n₁ n₂ c1 u₁ k₁ s₁ p1 p2 gap
  obtain ⟨e₂, -⟩ := nr (by norm_num) r₂ re2 n₂ n₁ c2 u₂ k₂ s₂ q1 q2 fun χ a b => gap χ b a
  have o₁ : star f₁ ⬝ᵥ f₂ = 0 := num_ne n₁ n₂ (by norm_num)
  have hgE : (39 / 500 : ℝ) ≤ -567 / 8 - E₀ := by
    have h1 := (abs_le.1 hE).2
    have h2 : Et ≤ -709548 / 10000 := by rw [Et_val]; norm_num
    have h3 : ((2 : ℝ) ^ 30)⁻¹ ≤ 1 / 1000000 := by norm_num
    linarith
  have H : Pre E₀ (39 / 500) f₁ f₂ := ⟨by norm_num, r₁, r₂, n₁, n₂, u₁, u₂, by rw [kk_κV, sub_mulVec, k₁, smul_mulVec, one_mulVec, sub_self], by rw [kk_κV, sub_mulVec, k₂, smul_mulVec, one_mulVec, sub_self], by
    rw [kk_κV]; exact gap_op hK u₁ u₂ o₁ k₁ k₂ gap hgE⟩
  have F2 : oo ωV false *ᵥ w₂ = sv 40 (ozZ false (vk R21 W2)) := by rw [hw₂, oo_sv]
  have F1 : oo ωV false *ᵥ w₁ = sv 40 (ozZ false (vk R14 W1)) := by rw [hw₁, oo_sv]
  have cor2 := fun p {u : ℝ} (hu : 0 ≤ u) => corr H hE (m := 5) n₂ u₂ (Or.inr rfl) e₂ sp20 co20 kBp (fun i => (ky_pc2 i).1) len_ok.1.le F2 (all_range q2sup) dBp p hu
  have cor1 := fun p {u : ℝ} (hu : 0 ≤ u) => corr H hE (m := 3) n₁ u₁ (Or.inl rfl) e₁ sp13 co13 kBm (fun i => (ky_pc2 i).2) (len_ok.2.1.le.trans (by norm_num)) F1 (all_range q1sup) dBm p hu
  -- norms
  have nmu : ∀ {f : Finset Orb5 → ℂ}, star f ⬝ᵥ f = 1 → nm f = 1 := fun {f} h => by have := nm_sq f; rw [h, Complex.one_re] at this; nlinarith [nm_nonneg f]
  have nw : ∀ {w : Finset Orb5 → ℂ}, |nm w ^ 2 - 1| ≤ (2 ^ 36)⁻¹ → nm w ≤ 1001 / 1000 := fun {w} h => by have := (abs_le.1 h).2; norm_num at this; nlinarith [nm_nonneg w]
  have nw1 := nw p2; have nw2 := nw q2
  have aN : ‖(oo ωV true : Mat Orb5)ᴴ‖ ≤ 104 := by rw [Matrix.l2_opNorm_conjTranspose]; exact ooN true
  -- the coefficients
  have cfr : ∀ q ∈ Bp, (star ((oo ωV true)ᴴ *ᵥ w₁) ⬝ᵥ sv 34 (vk R20 q.1)).re = (((cs14.map fun i => vk R14 W1 i * ozZ true (vk R20 q.1) i).sum : ℤ) : ℝ) / 2 ^ 74 := fun q _ => by
    rw [← dot_H, oo_sv, hw₁, sv_dot, Complex.ofReal_re, sum_cs co14 fun i hi hk => by rw [vk_sup sp14 W1 i hi hk, zero_mul], ← pow_add]
  have cfp : ∀ q ∈ Bp, (star (oo ωV false *ᵥ w₂) ⬝ᵥ sv 34 (vk R20 q.1)).re = (((cs20.map fun i => ozZ false (vk R21 W2) i * vk R20 q.1 i).sum : ℤ) : ℝ) / 2 ^ 74 := fun q _ => by
    rw [F2, sv_dot, Complex.ofReal_re, sum_cs co20 fun i hi hk => by rw [all_range q2sup i hi hk, zero_mul], ← pow_add]
  have cfm : ∀ q ∈ Bm, (star (oo ωV false *ᵥ w₁) ⬝ᵥ sv 34 (vk R13 q.1)).re = (((cs13.map fun i => ozZ false (vk R14 W1) i * vk R13 q.1 i).sum : ℤ) : ℝ) / 2 ^ 74 := fun q _ => by
    rw [F1, sv_dot, Complex.ofReal_re, sum_cs co13 fun i hi hk => by rw [all_range q1sup i hi hk, zero_mul], ← pow_add]
  -- the pair amplitude
  have hρ : ∀ u : ℝ, 0 ≤ u → |(star f₁ ⬝ᵥ ((oo ωV true * ee (kk (κV E₀)) (-u) * oo ωV false) *ᵥ f₂)).re - ((Cr.zip (Bp.map (·.2))).map fun a => 1 * (a.1 : ℝ) / 2 ^ 74 * Real.exp (-((a.2 : ℝ) / 2 ^ 34 * u))).sum|
      ≤ 1 / 40 * Real.exp (-(39 / 500 * u) / 2) := fun u hu => by
    rw [list_coef cr 1 cfr u, one_mul, mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dot_H]
    exact split aN e₁ nw1 (Real.exp_pos _).le (cor2 _ hu).1 ((cor2 0 hu).2 _)
  have n0 : Wc H (oo ωV true) (oo ωV false) 0 ≠ 0 := fun h0 => by
    have h1 := hρ 0 le_rfl
    unfold Wc at h0
    rw [h0, Complex.zero_re, zero_sub, abs_neg] at h1
    simp only [mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one, one_mul] at h1
    have h2 : ((Cr.zip (Bp.map (·.2))).map fun a => (a.1 : ℝ) / 2 ^ 74).sum = ((((Cr.zip (Bp.map (·.2))).map (·.1)).sum : ℤ) : ℝ) / 2 ^ 74 := by
      generalize Cr.zip (Bp.map (·.2)) = l
      induction l with
      | nil => simp
      | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, Int.cast_add, add_div]
    rw [h2] at h1
    have h3 : ((((Cr.zip (Bp.map (·.2))).map (·.1)).sum : ℤ) : ℝ) ≤ -2 ^ 74 := by exact_mod_cast cr_neg
    have h4 : ((((Cr.zip (Bp.map (·.2))).map (·.1)).sum : ℤ) : ℝ) / 2 ^ 74 ≤ -1 := by rw [div_le_iff₀ (by positivity)]; linarith
    have := (abs_le.1 h1).1; linarith
  -- the anisotropy
  have hξ : ∀ u : ℝ, 0 ≤ u → |((star f₂ ⬝ᵥ (((oo ωV false)ᴴ * ee (kk (κV E₀)) (-u) * oo ωV false) *ᵥ f₂)).re - (star f₁ ⬝ᵥ (((oo ωV false)ᴴ * ee (kk (κV E₀)) (-u) * oo ωV false) *ᵥ f₁)).re) / 2
      - ((Cp.zip (Bp.map (·.2)) ++ (Cm.map (-·)).zip (Bm.map (·.2))).map fun a => 1 / 2 * (a.1 : ℝ) / 2 ^ 74 * Real.exp (-((a.2 : ℝ) / 2 ^ 34 * u))).sum| ≤ 1 / 40 * Real.exp (-(39 / 500 * u) / 2) := fun u hu => by
    have cm' : Bm.map (fun q => -(cs13.map fun i => ozZ false (vk R14 W1) i * vk R13 q.1 i).sum) = Cm.map (-·) := by rw [← cm, List.map_map]; rfl
    rw [List.map_append, List.sum_append, list_coef cp (1 / 2) cfp u, list_coef cm' (1 / 2) (G := fun q => -(star (oo ωV false *ᵥ w₁) ⬝ᵥ sv 34 (vk R13 q.1)).re) (fun q hq => by rw [cfm q hq]; push_cast; ring) u]
    have h1 : ∀ f : Finset Orb5 → ℂ, star f ⬝ᵥ (((oo ωV false)ᴴ * ee (kk (κV E₀)) (-u) * oo ωV false) *ᵥ f) = star (oo ωV false *ᵥ f) ⬝ᵥ (ee (kk (κV E₀)) (-u) *ᵥ (oo ωV false *ᵥ f)) := fun f => by
      rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dot_H, conjTranspose_conjTranspose]
    have h2 : (Bm.map fun q => -(star (oo ωV false *ᵥ w₁) ⬝ᵥ sv 34 (vk R13 q.1)).re * Real.exp (-((q.2 : ℝ) / 2 ^ 34 * u))).sum = -(Bm.map fun q => (star (oo ωV false *ᵥ w₁) ⬝ᵥ sv 34 (vk R13 q.1)).re * Real.exp (-((q.2 : ℝ) / 2 ^ 34 * u))).sum := by
      exact neg_sum Bm (fun q => (star (oo ωV false *ᵥ w₁) ⬝ᵥ sv 34 (vk R13 q.1)).re) fun q => Real.exp (-((q.2 : ℝ) / 2 ^ 34 * u))
    rw [h1, h1, h2]
    have a2 := abs_le.1 (split (ooN false) e₂ nw2 (Real.exp_pos _).le (cor2 _ hu).1 ((cor2 0 hu).2 _))
    have a1 := abs_le.1 (split (ooN false) e₁ nw1 (Real.exp_pos _).le (cor1 _ hu).1 ((cor1 0 hu).2 _))
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  obtain ⟨B, hB⟩ : ∃ B : PB (κV E₀) ωV, B = blk5 H n0 := ⟨_, rfl⟩
  have iρ := (list_int pos_r 1 (F := B.rho true false) (B.rho_sqi true false) (by norm_num : (0 : ℝ) < 39 / 500) fun u hu => by
    have := hρ u hu; rw [hB]; unfold PB.rho; rw [abs_of_nonneg hu]; exact this).1
  have iξ := (list_int pos_x (1 / 2) (F := B.xi false false) (B.xi_sqi false false) (by norm_num : (0 : ℝ) < 39 / 500) fun u hu => by
    have := hξ u hu; rw [hB]; unfold PB.xi PB.mup PB.mum; rw [abs_of_nonneg hu]; exact this).2
  have hJ := J0_ge B
  have hxi : ∀ u, B.xi true false u = 0 ∧ B.xi false true u = 0 ∧ B.xi false false u = B.xi true true u := by rw [hB]; exact xi_comp H n0
  have han := an_eq B hxi
  have hx2 : ∫ u in Set.Ioi (0 : ℝ), B.xi true true u ^ 2 = ∫ u in Set.Ioi (0 : ℝ), B.xi false false u ^ 2 := by simp only [(hxi _).2.2]
  have qr' : (2 : ℝ) ^ 114 * 668 ≤ 100 * (flS (Cr.zip (Bp.map (·.2))) : ℝ) := by exact_mod_cast qr
  have qx' : (1000 : ℝ) * ((flS (Cp.zip (Bp.map (·.2)) ++ (Cm.map (-·)).zip (Bm.map (·.2))) : ℝ) + 20000) ≤ 2 ^ 114 * 4 * 94 := by exact_mod_cast qx
  rw [len_ok.2.2] at iξ
  have j1 : (3331 / 1000 : ℝ) ≤ ∫ u in Set.Ioi (0 : ℝ), B.rho true false u ^ 2 := by
    refine le_trans ?_ iρ
    have : (668 / 100 : ℝ) ≤ 1 ^ 2 * (flS (Cr.zip (Bp.map (·.2))) : ℝ) / 2 ^ 114 := by rw [le_div_iff₀ (by positivity)]; linarith
    norm_num at this ⊢; linarith
  have j2 : ∫ u in Set.Ioi (0 : ℝ), B.xi false false u ^ 2 ≤ 2041 / 10000 := by
    refine iξ.trans ?_
    have : (1 / 2 : ℝ) ^ 2 * ((flS (Cp.zip (Bp.map (·.2)) ++ (Cm.map (-·)).zip (Bm.map (·.2))) : ℝ) + ((115 : ℕ) : ℝ) * ((115 : ℕ) : ℝ)) / 2 ^ 114 ≤ 94 / 1000 := by
      rw [div_le_iff₀ (by positivity)]; push_cast; linarith
    norm_num at this ⊢; linarith
  have j3 : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), B.xi true true u ^ 2 := integral_nonneg fun u => sq_nonneg _
  have J : 13324 / 1000 ≤ B.J0 := by linarith
  have J' : 0 < B.J0 := by linarith
  refine ⟨E₀, B, by linarith, ?_, ?_⟩
  · rw [han]; exact div_nonneg (by linarith) J'.le
  · rw [han, div_le_iff₀ J', hx2]; linarith
end RB
#print axioms RB.five
