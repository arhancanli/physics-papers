/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Dressing.Dress

/-!
# Theorem C: the word `D_x` is an operator of the block `x`, up to `O(λ²)`, uniformly in the volume and the phases

`duhamel`: `e^{tH} F e^{-tH} - e^{t k_x} F e^{-t k_x} = O(λ)` for a letter `F` of the block `x`.  `Dw_one`: `‖D_x - D⁰_x‖ ≤ C λ²`, `D⁰_x` the same double time integral with `k_x` instead of `H`.
`Dw_loc`: `D⁰_x` is even and local at `x`.  `Dw_dressed`: `‖e^{λV} D_x e^{-λV} - D⁰_x‖ ≤ C λ²`.
-/

open Matrix Finset MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section duh
variable {n : Type} [Fintype n] [DecidableEq n]

theorem eeD' (H : Matrix n n ℂ) (t : ℝ) : HasDerivAt (fun s => ee H (-s)) (-(ee H (-t) * H)) t := by
  exact ((eeD H (-t)).scomp (h := fun s : ℝ => -s) t (hasDerivAt_neg t)).congr_deriv (by rw [neg_one_smul])

/-- Duhamel, for `t ≥ 0`. -/
theorem duh0 (H k F : Matrix n n ℂ) {t C : ℝ} (ht : 0 ≤ t) (h : ∀ s r, 0 ≤ s → s ≤ t → 0 ≤ r → r ≤ t → ‖At H s (ad (H - k) (At k r F))‖ ≤ C) : ‖At H t F - At k t F‖ ≤ C * t := by
  let φ : ℝ → Matrix n n ℂ := fun s => (ee H s * ee k (t - s)) * F * (ee k (s - t) * ee H (-s))
  have d1 : ∀ s, HasDerivAt (fun s => ee k (t - s)) (-(ee k (t - s) * k)) s := fun s => by
    exact ((eeD k (t - s)).scomp (h := fun s : ℝ => t - s) s ((hasDerivAt_id s).const_sub t)).congr_deriv (by rw [neg_one_smul])
  have d2 : ∀ s, HasDerivAt (fun s => ee k (s - t)) (ee k (s - t) * k) s := fun s => by
    exact ((eeD k (s - t)).scomp (h := fun s : ℝ => s - t) s ((hasDerivAt_id s).sub_const t)).congr_deriv (by rw [one_smul])
  have hφ : ∀ s, HasDerivAt φ (At H s (ad (H - k) (At k (t - s) F))) s := fun s => by
    have h1 := ((((eeD H s).mul (d1 s)).mul_const F).mul ((d2 s).mul (eeD' H s)))
    refine h1.congr_deriv ?_
    try simp only [Pi.mul_apply]
    unfold At ad; rw [neg_sub, ee_comm k (t - s), ee_comm H (-s)]; noncomm_ring
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ) (a := 0) (b := t) (C := C) (fun s _ => (hφ s).hasDerivWithinAt)
    (fun s hs => h s (t - s) hs.1 hs.2.le (by linarith [hs.2]) (by linarith [hs.1])) t ⟨ht, le_refl _⟩
  have e1 : φ t = At H t F := by show (ee H t * ee k (t - t)) * F * (ee k (t - t) * ee H (-t)) = _; rw [sub_self, ee_zero, mul_one, one_mul]; rfl
  have e2 : φ 0 = At k t F := by show (ee H 0 * ee k (t - 0)) * F * (ee k (0 - t) * ee H (-0)) = _; rw [neg_zero, ee_zero, mul_one, one_mul, sub_zero, zero_sub]; rfl
  rwa [e1, e2, sub_zero] at h1

theorem ee_neg' (H : Matrix n n ℂ) (s : ℝ) : ee (-H) s = ee H (-s) := by unfold ee; rw [Complex.ofReal_neg, smul_neg, neg_smul]
theorem At_negH (H F : Matrix n n ℂ) (s : ℝ) : At (-H) s F = At H (-s) F := by unfold At; rw [ee_neg', ee_neg', neg_neg]

/-- Duhamel, both signs. -/
theorem duh (H k F : Matrix n n ℂ) {t ℓ C : ℝ} (ht : |t| ≤ ℓ) (h : ∀ s r, |s| ≤ ℓ → |r| ≤ ℓ → ‖At H s (ad (H - k) (At k r F))‖ ≤ C) : ‖At H t F - At k t F‖ ≤ C * ℓ := by
  have ℓ0 : 0 ≤ ℓ := (abs_nonneg t).trans ht
  have C0 : 0 ≤ C := (norm_nonneg _).trans (h 0 0 (by rwa [abs_zero]) (by rwa [abs_zero]))
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht
    exact (duh0 H k F h0 fun s r s0 s1 r0 r1 => h s r (by rw [abs_of_nonneg s0]; linarith) (by rw [abs_of_nonneg r0]; linarith)).trans (mul_le_mul_of_nonneg_left ht C0)
  · rw [abs_of_nonpos h0] at ht
    have h1 := duh0 (-H) (-k) F (t := -t) (C := C) (by linarith) fun s r s0 s1 r0 r1 => by
      have e : ad (-H - -k) (At (-k) r F) = -ad (H - k) (At k (-r) F) := by rw [At_negH]; unfold ad; noncomm_ring
      rw [e, At_neg, norm_neg, At_negH]
      exact h (-s) (-r) (by rw [abs_neg, abs_of_nonneg s0]; linarith) (by rw [abs_neg, abs_of_nonneg r0]; linarith)
    rw [At_negH, At_negH, neg_neg] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left ht C0)
end duh

section odd
variable {Λ A : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A] [LinearOrder A]

/-- `F` is an odd operator of the points in `Z`. -/
def OdL (Z : Finset Λ) (F : Mat (Λ ×ₗ A)) : Prop :=
  (∀ G : Mat (Λ ×ₗ A), (∀ x ∈ Z, ∀ α : A, Commute (a (toLex (x, α))) G ∧ Commute (a (toLex (x, α)))ᴴ G) → Commute F G) ∧ F * P = -(P * F)

theorem OdL.toO {Z : Finset Λ} {F : Mat (Λ ×ₗ A)} (h : OdL Z F) : LocO Z F := fun Z' G hd hG => h.1 G fun x hx α => by
  have := Loc_letter hG (disjoint_left.1 hd hx) α; exact ⟨this.1.symm, this.2.symm⟩
theorem OdL.mul {Z : Finset Λ} {F F' : Mat (Λ ×ₗ A)} (h : OdL Z F) (h' : OdL Z F') : Loc Z (F * F') := ⟨fun G hG => (h.1 G hG).mul_left (h'.1 G hG), comm_of_anti h.2 h'.2⟩
theorem OdL.conj {Z : Finset Λ} {F E E' : Mat (Λ ×ₗ A)} (h : OdL Z F) (hE : Loc Z E) (hE' : Loc Z E') : OdL Z (E * F * E') :=
  ⟨fun G hG => ((hE.1 G hG).mul_left (h.1 G hG)).mul_left (hE'.1 G hG), by
    calc E * F * E' * P = E * F * (E' * P) := by rw [mul_assoc]
      _ = E * (F * P) * E' := by rw [hE'.2.eq]; simp only [mul_assoc]
      _ = -(E * P * F * E') := by rw [h.2]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(P * (E * F * E')) := by rw [hE.2.eq]; simp only [mul_assoc]⟩
theorem Loc.ee {Z : Finset Λ} {H : Mat (Λ ×ₗ A)} (h : Loc Z H) (t : ℝ) : Loc Z (EF.ee H t) := ⟨fun G hG => ((h.1 G hG).smul_left _).exp_left, (h.2.smul_left _).exp_left⟩
theorem OdL.At {Z : Finset Λ} {F H : Mat (Λ ×ₗ A)} (h : OdL Z F) (hH : Loc Z H) (t : ℝ) : OdL Z (EF.At H t F) := h.conj (hH.ee t) (hH.ee (-t))

theorem Loc_int {Z : Finset Λ} {f : ℝ × ℝ → Mat (Λ ×ₗ A)} (hf : Continuous f) (h : ∀ p, Loc Z (f p)) (ℓ : ℝ) : Loc Z (∫ p in Tri ℓ, f p) := by
  have h1 := tri_int hf ℓ
  have key : ∀ G : Mat (Λ ×ₗ A), (∀ p, Commute (f p) G) → Commute (∫ p in Tri ℓ, f p) G := fun G hG => by
    show (∫ p in Tri ℓ, f p) * G = G * ∫ p in Tri ℓ, f p
    rw [← integral_const_mul_of_integrable h1, ← integral_mul_const_of_integrable h1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => (hG p).eq)
  exact ⟨fun G hG => key G fun p => (h p).1 G hG, key P fun p => (h p).2⟩

/-- `time_bound` for both signs of the time. -/
theorem tbd {ι : Type} [Fintype ι] {Y : ι → Finset Λ} {y : ι → Mat (Λ ×ₗ A)} (hy : ∀ i, Loc (Y i) (y i)) {ν Θ : ℝ} (hν0 : 0 ≤ ν)
    (hν : ∀ z, ∑ i, (if z ∈ Y i then ‖y i‖ * Real.exp (Θ * (((Y i).card : ℝ) - 1)) else 0) ≤ ν) {t : ℝ} (h2 : 2 * ν * |t| ≤ Θ) {F : Mat (Λ ×ₗ A)} {c : ℝ} (h : QO Θ F c) :
    ‖At (∑ i, y i) t F‖ ≤ c := by
  have Θ0 : 0 ≤ Θ := le_trans (by positivity) h2
  have bd : ∀ s : ℝ, 2 * ν * s ≤ Θ → QO (2 * ν * s) F c := fun s hs => by
    obtain ⟨κ, i1, Z, u, h1, h3, h4⟩ := h
    exact ⟨κ, i1, Z, u, h1, h3, (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))) (norm_nonneg _)).trans h4⟩
  rcases lt_trichotomy t 0 with h' | h' | h'
  · rw [abs_of_neg h'] at h2
    have h3 := time_bound (Y := Y) (y := fun i => -y i) (fun i => (hy i).neg) hν0 (fun z => by simp only [norm_neg]; exact hν z) (by linarith : 0 < -t) h2 (bd _ h2)
    rwa [sum_neg_distrib, At_negH, neg_neg] at h3
  · rw [h', At_zero]; exact QO_norm Θ0 h
  · rw [abs_of_pos h'] at h2; exact time_bound hy hν0 hν h' h2 (bd _ h2)
end odd

section one
variable {Λ A B : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A] [LinearOrder A] [Fintype B] {k pr : Λ → Mat (Λ ×ₗ A)} {T : B → Mat (Λ ×ₗ A)} {p q : B → Λ} {g τ κ₁ D c : ℝ}
  {y : B → Mat (Λ ×ₗ A)}

/-- The weight used for times up to `ℓ`. -/
def Th (κ₁ ℓ : ℝ) : ℝ := 2 * (κ₁ + 1) * ℓ

theorem time_H (S : Sys k pr T p q g τ κ₁ D) {lam ℓ : ℝ} (l0 : 0 ≤ lam) (hℓ : 0 ≤ ℓ) (l1 : lam * (D * (τ * Real.exp (Th κ₁ ℓ))) ≤ 1) {t : ℝ} (ht : |t| ≤ ℓ) {F : Mat (Λ ×ₗ A)} {c : ℝ} (h : QO (Th κ₁ ℓ) F c) :
    ‖At (∑ x, k x + (lam : ℂ) • ∑ b, T b) t F‖ ≤ c := by
  have κ0 := S.κ0
  have τ0 := S.τ0
  have Θ0 : 0 ≤ Th κ₁ ℓ := by unfold Th; positivity
  have e : ∑ x, k x + (lam : ℂ) • ∑ b, T b = ∑ i : Λ ⊕ B, Sum.elim k (fun b => (lam : ℂ) • T b) i := by rw [Fintype.sum_sum_type, smul_sum]; rfl
  rw [e]
  refine tbd (Y := Sum.elim (fun x => {x}) fun b => {p b, q b}) (ν := κ₁ + 1) ?_ (by linarith) (fun z => ?_) (by unfold Th; exact mul_le_mul_of_nonneg_left ht (by linarith)) h
  · rintro (x | b); exacts [S.kloc x, (S.tloc b).smul _]
  · rw [Fintype.sum_sum_type]
    refine add_le_add ?_ ?_
    · calc _ ≤ ∑ x : Λ, (if z = x then κ₁ else 0) := sum_le_sum fun x _ => by
            show (if z ∈ ({x} : Finset Λ) then ‖k x‖ * Real.exp (Th κ₁ ℓ * ((({x} : Finset Λ).card : ℝ) - 1)) else 0) ≤ _
            by_cases h : z = x
            · rw [ite_eq_left (mem_singleton.2 h), ite_eq_left h, card_singleton, Nat.cast_one, sub_self, mul_zero, Real.exp_zero, mul_one]; exact S.kn x
            · rw [ite_eq_right fun h' => h (mem_singleton.1 h'), ite_eq_right h]
        _ = κ₁ := by rw [sum_ite_eq, ite_eq_left (mem_univ _)]
    · calc _ ≤ ∑ b, (if z ∈ ({p b, q b} : Finset Λ) then (1 : ℝ) else 0) * (lam * (τ * Real.exp (Th κ₁ ℓ))) := sum_le_sum fun b _ => by
            show (if z ∈ ({p b, q b} : Finset Λ) then ‖(lam : ℂ) • T b‖ * Real.exp (Th κ₁ ℓ * ((({p b, q b} : Finset Λ).card : ℝ) - 1)) else 0) ≤ _
            split_ifs
            · rw [one_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg l0, mul_assoc]
              refine mul_le_mul_of_nonneg_left (mul_le_mul (S.tn b) (Real.exp_le_exp.2 (mul_le_of_le_one_right Θ0 ?_)) (Real.exp_pos _).le τ0) l0
              linarith [two_card (p := p) (q := q) b]
            · rw [zero_mul]
        _ ≤ D * (lam * (τ * Real.exp (Th κ₁ ℓ))) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (S.deg z) (by positivity)
        _ ≤ 1 := by linarith

theorem time_k (S : Sys k pr T p q g τ κ₁ D) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {t : ℝ} (ht : |t| ≤ ℓ) (x : Λ) {F : Mat (Λ ×ₗ A)} (hF : LocO {x} F) : ‖At (k x) t F‖ ≤ ‖F‖ * Real.exp (Th κ₁ ℓ) := by
  have κ0 := S.κ0
  have hb : ∀ z : Λ, ∑ _i : Unit, (if z ∈ ({x} : Finset Λ) then ‖k x‖ * Real.exp (Th κ₁ ℓ * ((({x} : Finset Λ).card : ℝ) - 1)) else 0) ≤ κ₁ + 1 := fun z => by
    simp only [univ_unique, sum_singleton, card_singleton, Nat.cast_one, sub_self, mul_zero, Real.exp_zero, mul_one]
    split_ifs
    · linarith [S.kn x]
    · linarith
  have h := tbd (ι := Unit) (Y := fun _ => {x}) (y := fun _ => k x) (fun _ => S.kloc x) (ν := κ₁ + 1) (Θ := Th κ₁ ℓ) (by linarith) hb (t := t)
    (by unfold Th; exact mul_le_mul_of_nonneg_left ht (by linarith)) (QO_one hF (Th κ₁ ℓ))
  simpa using h

/-- The constant of `duhamel`. -/
def cD (κ₁ τ D ℓ : ℝ) : ℝ := D * (2 * τ * Real.exp (Th κ₁ ℓ) * Real.exp (Th κ₁ ℓ * 2)) * ℓ

/-- **A letter at an imaginary time stays in its block, up to `O(λ)`.** -/
theorem duhamel (S : Sys k pr T p q g τ κ₁ D) {lam ℓ : ℝ} (l0 : 0 ≤ lam) (hℓ : 0 ≤ ℓ) (l1 : lam * (D * (τ * Real.exp (Th κ₁ ℓ))) ≤ 1) {t : ℝ} (ht : |t| ≤ ℓ) (x : Λ) {F : Mat (Λ ×ₗ A)} (hF : OdL {x} F) :
    ‖At (∑ x, k x + (lam : ℂ) • ∑ b, T b) t F - At (k x) t F‖ ≤ cD κ₁ τ D ℓ * ‖F‖ * lam := by
  have κ0 := S.κ0
  have τ0 := S.τ0
  have Θ0 : 0 ≤ Th κ₁ ℓ := by unfold Th; positivity
  have h1 := duh (∑ x, k x + (lam : ℂ) • ∑ b, T b) (k x) F (t := t) (ℓ := ℓ) (C := D * (lam * (2 * τ * (‖F‖ * Real.exp (Th κ₁ ℓ))) * Real.exp (Th κ₁ ℓ * 2))) ht fun s r hs hr => by
    refine time_H S l0 hℓ l1 hs ?_
    have hb := hF.At (S.kloc x) r
    have hn := time_k S hℓ hr x hF.toO
    set G := At (k x) r F with hG
    refine ⟨B, inferInstance, fun b => {p b, q b}, fun b => if x ∈ ({p b, q b} : Finset Λ) then (lam : ℂ) • ad (T b) G else 0, fun b => ?_, ?_, ?_⟩
    · show LocO _ (if _ then _ else _)
      split_ifs with hx
      · have g1 : LocO {p b, q b} G := hb.toO.mono (singleton_subset_iff.2 hx)
        exact ((((S.tloc b).toO).mul g1).sub (g1.mul (S.tloc b).toO)).smul _
      · exact LocO_zero _
    · have a1 : ∑ z, k z + (lam : ℂ) • ∑ b, T b - k x = ∑ z ∈ univ.erase x, k z + (lam : ℂ) • ∑ b, T b := by rw [← add_sum_erase _ _ (mem_univ x)]; abel
      have a2 : ad (∑ z ∈ univ.erase x, k z) G = 0 := by
        rw [ad_sumL]; exact sum_eq_zero fun z hz => sub_eq_zero.2 (hb.toO {z} _ (disjoint_singleton.2 (ne_of_mem_erase hz).symm) (S.kloc z)).symm.eq
      have a3 : ∀ X Y : Mat (Λ ×ₗ A), ad (X + Y) G = ad X G + ad Y G := fun X Y => by unfold ad; noncomm_ring
      rw [a1, a3, a2, zero_add, smul_sum, ad_sumL]
      refine sum_congr rfl fun b _ => ?_
      have a4 : ad ((lam : ℂ) • T b) G = (lam : ℂ) • ad (T b) G := by unfold ad; rw [smul_mul_assoc, mul_smul_comm, smul_sub]
      rw [a4]
      show _ = if x ∈ ({p b, q b} : Finset Λ) then (lam : ℂ) • ad (T b) G else 0
      split_ifs with hx
      · rfl
      · have : ad (T b) G = 0 := sub_eq_zero.2 (hb.toO _ _ (disjoint_singleton_left.2 hx) (S.tloc b)).symm.eq
        rw [this, smul_zero]
    · calc _ ≤ ∑ b, (if x ∈ ({p b, q b} : Finset Λ) then (1 : ℝ) else 0) * (lam * (2 * τ * (‖F‖ * Real.exp (Th κ₁ ℓ))) * Real.exp (Th κ₁ ℓ * 2)) := sum_le_sum fun b _ => by
            show ‖if _ then _ else _‖ * _ ≤ _
            split_ifs
            · rw [one_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg l0]
              refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ l0) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (two_card b) Θ0)) (Real.exp_pos _).le (by positivity)
              unfold ad
              calc _ ≤ ‖T b * G‖ + ‖G * T b‖ := norm_sub_le _ _
                _ ≤ ‖T b‖ * ‖G‖ + ‖G‖ * ‖T b‖ := add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
                _ = 2 * (‖T b‖ * ‖G‖) := by ring
                _ ≤ 2 * (τ * (‖F‖ * Real.exp (Th κ₁ ℓ))) := mul_le_mul_of_nonneg_left (mul_le_mul (S.tn b) hn (norm_nonneg _) τ0) (by norm_num)
                _ = _ := by ring
            · rw [norm_zero, zero_mul, zero_mul]
        _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (S.deg x) (by positivity)
  refine h1.trans (le_of_eq ?_)
  unfold cD; ring

variable {J : Type} [Fintype J]

/-- The constant of `Dw_one`. -/
def cOne (κ₁ τ D ℓ ρ₀ q₀ : ℝ) (J : Type) [Fintype J] : ℝ :=
  Fintype.card J * (Fintype.card J * (ρ₀ * ((q₀ * Real.exp (Th κ₁ ℓ)) * (cD κ₁ τ D ℓ * q₀) + (cD κ₁ τ D ℓ * q₀) * (q₀ * Real.exp (Th κ₁ ℓ))) * volume.real (Tri ℓ)))
/-- The constant of `Dw_zero_norm`. -/
def cZer (κ₁ ℓ ρ₀ q₀ : ℝ) (J : Type) [Fintype J] : ℝ :=
  Fintype.card J * (Fintype.card J * (ρ₀ * ((q₀ * Real.exp (Th κ₁ ℓ)) * (q₀ * Real.exp (Th κ₁ ℓ))) * volume.real (Tri ℓ)))

theorem dw_le {n : Type} [Fintype n] [DecidableEq n] {ℓ ρ₀ M lam : ℝ} (l0 : 0 ≤ lam) (hρ : 0 ≤ ρ₀) {f : J → J → ℝ × ℝ → Matrix n n ℂ} {r : J → J → ℝ → ℝ} (hr : ∀ i j, ∀ u ∈ Set.Icc (-ℓ) ℓ, |r i j u| ≤ ρ₀)
    (hf : ∀ i j, ∀ t t' : ℝ, |t| ≤ ℓ → |t'| ≤ ℓ → ‖f i j (t, t')‖ ≤ M) :
    ‖(lam : ℂ) • ∑ i, ∑ j, ∫ p in Tri ℓ, r i j (p.1 - p.2) • f i j p‖ ≤ Fintype.card J * (Fintype.card J * (ρ₀ * M * volume.real (Tri ℓ))) * lam := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg l0, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ l0
  have key : ∀ i j, ‖∫ p in Tri ℓ, r i j (p.1 - p.2) • f i j p‖ ≤ ρ₀ * M * volume.real (Tri ℓ) := fun i j => by
    refine norm_setIntegral_le_of_norm_le_const (tri_lt_top ℓ) fun p hp => ?_
    obtain ⟨a1, a2, a3⟩ := hp
    rw [norm_smul]
    exact mul_le_mul (hr i j _ ⟨by linarith, by linarith⟩) (hf i j p.1 p.2 (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)) (norm_nonneg _) hρ
  calc _ ≤ ∑ _i : J, ∑ _j : J, ρ₀ * M * volume.real (Tri ℓ) := (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun j _ => key i j))
    _ = _ := by rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]

variable {o : J → Mat (Λ ×ₗ A)} {r : J → J → ℝ → ℝ} {ℓ ρ₀ q₀ lam : ℝ}

/-- `D⁰_x` is even and belongs to the block `x`. -/
theorem Dw_loc (S : Sys k pr T p q g τ κ₁ D) {x : Λ} (ho : ∀ j, OdL {x} (o j)) (hr : ∀ i j, Continuous (r i j)) : Loc {x} (Dw (k x) ℓ lam r o) := by
  unfold Dw
  refine (Loc.sum _ fun i => Loc.sum _ fun j => Loc_int (dw_cont (k x) hr (o i) (o j) i j) (fun p => ?_) ℓ).smul _
  rw [rsm]; exact (((ho i).At (S.kloc x) _).mul ((ho j).At (S.kloc x) _)).smul _

theorem Dw_zero_norm (S : Sys k pr T p q g τ κ₁ D) {x : Λ} (ho : ∀ j, OdL {x} (o j)) (l0 : 0 ≤ lam) (hℓ : 0 ≤ ℓ) (hρ : 0 ≤ ρ₀) (hq : ∀ j, ‖o j‖ ≤ q₀) (hb : ∀ i j, ∀ u ∈ Set.Icc (-ℓ) ℓ, |r i j u| ≤ ρ₀) :
    ‖Dw (k x) ℓ lam r o‖ ≤ cZer κ₁ ℓ ρ₀ q₀ J * lam := by
  unfold Dw
  have key : ∀ j t, |t| ≤ ℓ → ‖At (k x) t (o j)‖ ≤ q₀ * Real.exp (Th κ₁ ℓ) := fun j t ht => (time_k S hℓ ht x (ho j).toO).trans (mul_le_mul_of_nonneg_right (hq j) (Real.exp_pos _).le)
  exact dw_le (f := fun i j p => At (k x) p.1 (o i) * At (k x) p.2 (o j)) l0 hρ hb fun i j t t' ht ht' =>
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (key i t ht) (key j t' ht') (norm_nonneg _) ((norm_nonneg _).trans (key i t ht)))

/-- **Theorem C.** -/
theorem Dw_one (S : Sys k pr T p q g τ κ₁ D) {x : Λ} (ho : ∀ j, OdL {x} (o j)) (l0 : 0 ≤ lam) (hℓ : 0 ≤ ℓ) (l1 : lam * (D * (τ * Real.exp (Th κ₁ ℓ))) ≤ 1) (hρ : 0 ≤ ρ₀) (hq : ∀ j, ‖o j‖ ≤ q₀)
    (hr : ∀ i j, Continuous (r i j)) (hb : ∀ i j, ∀ u ∈ Set.Icc (-ℓ) ℓ, |r i j u| ≤ ρ₀) :
    ‖Dw (∑ x, k x + (lam : ℂ) • ∑ b, T b) ℓ lam r o - Dw (k x) ℓ lam r o‖ ≤ cOne κ₁ τ D ℓ ρ₀ q₀ J * lam ^ 2 := by
  have κ0 := S.κ0
  have τ0 := S.τ0
  have D0 := S.D0
  have Θ0 : 0 ≤ Th κ₁ ℓ := by unfold Th; positivity
  have cD0 : 0 ≤ cD κ₁ τ D ℓ := by unfold cD; positivity
  set H := ∑ x, k x + (lam : ℂ) • ∑ b, T b with hH
  have e : Dw H ℓ lam r o - Dw (k x) ℓ lam r o = (lam : ℂ) • ∑ i, ∑ j, ∫ p in Tri ℓ, r i j (p.1 - p.2) • (At H p.1 (o i) * At H p.2 (o j) - At (k x) p.1 (o i) * At (k x) p.2 (o j)) := by
    unfold Dw; rw [← smul_sub, ← sum_sub_distrib]; congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← integral_sub (tri_int (dw_cont H hr (o i) (o j) i j) ℓ) (tri_int (dw_cont (k x) hr (o i) (o j) i j) ℓ)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => (smul_sub _ _ _).symm)
  have n1 : ∀ j t, |t| ≤ ℓ → ‖At H t (o j)‖ ≤ q₀ * Real.exp (Th κ₁ ℓ) := fun j t ht => by
    have h1 := time_H S l0 hℓ l1 ht (QO_one (ho j).toO (Th κ₁ ℓ))
    rw [card_singleton, Nat.cast_one, mul_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hq j) (Real.exp_pos _).le)
  have n2 : ∀ j t, |t| ≤ ℓ → ‖At (k x) t (o j)‖ ≤ q₀ * Real.exp (Th κ₁ ℓ) := fun j t ht => (time_k S hℓ ht x (ho j).toO).trans (mul_le_mul_of_nonneg_right (hq j) (Real.exp_pos _).le)
  have n3 : ∀ j t, |t| ≤ ℓ → ‖At H t (o j) - At (k x) t (o j)‖ ≤ cD κ₁ τ D ℓ * q₀ * lam := fun j t ht =>
    (duhamel S l0 hℓ l1 ht x (ho j)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hq j) cD0) l0)
  rw [e]
  refine (dw_le (M := ((q₀ * Real.exp (Th κ₁ ℓ)) * (cD κ₁ τ D ℓ * q₀) + (cD κ₁ τ D ℓ * q₀) * (q₀ * Real.exp (Th κ₁ ℓ))) * lam)
    (f := fun i j p => At H p.1 (o i) * At H p.2 (o j) - At (k x) p.1 (o i) * At (k x) p.2 (o j)) l0 hρ hb fun i j t t' ht ht' => ?_).trans (le_of_eq ?_)
  · show ‖At H t (o i) * At H t' (o j) - At (k x) t (o i) * At (k x) t' (o j)‖ ≤ _
    have e2 : At H t (o i) * At H t' (o j) - At (k x) t (o i) * At (k x) t' (o j) = At H t (o i) * (At H t' (o j) - At (k x) t' (o j)) + (At H t (o i) - At (k x) t (o i)) * At (k x) t' (o j) := by noncomm_ring
    have q1 : 0 ≤ q₀ * Real.exp (Th κ₁ ℓ) := (norm_nonneg _).trans (n1 i t ht)
    have q2 : 0 ≤ cD κ₁ τ D ℓ * q₀ * lam := (norm_nonneg _).trans (n3 i t ht)
    rw [e2]
    calc _ ≤ ‖At H t (o i)‖ * ‖At H t' (o j) - At (k x) t' (o j)‖ + ‖At H t (o i) - At (k x) t (o i)‖ * ‖At (k x) t' (o j)‖ :=
          (norm_add_le _ _).trans (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _))
      _ ≤ (q₀ * Real.exp (Th κ₁ ℓ)) * (cD κ₁ τ D ℓ * q₀ * lam) + (cD κ₁ τ D ℓ * q₀ * lam) * (q₀ * Real.exp (Th κ₁ ℓ)) :=
          add_le_add (mul_le_mul (n1 i t ht) (n3 j t' ht') (norm_nonneg _) q1) (mul_le_mul (n3 i t ht) (n2 j t' ht') (norm_nonneg _) q2)
      _ = _ := by ring
  · unfold cOne; ring

/-- **Theorem C in the dressed frame.** -/
theorem Dw_dressed (S : Sys k pr T p q g τ κ₁ D) (h : Gen k pr T p q c y) (hc : 0 ≤ c) {x : Λ} (ho : ∀ j, OdL {x} (o j)) (l0 : 0 ≤ lam) (hℓ : 0 ≤ ℓ)
    (l1 : lam * (D * (τ * Real.exp (Th κ₁ ℓ))) ≤ 1) (hρ : 0 ≤ ρ₀) (hq : ∀ j, ‖o j‖ ≤ q₀) (hr : ∀ i j, Continuous (r i j)) (hb : ∀ i j, ∀ u ∈ Set.Icc (-ℓ) ℓ, |r i j u| ≤ ρ₀) :
    ‖At (Vv y) lam (Dw (∑ x, k x + (lam : ℂ) • ∑ b, T b) ℓ lam r o) - Dw (k x) ℓ lam r o‖ ≤ (cOne κ₁ τ D ℓ ρ₀ q₀ J + D * (4 * c) * cZer κ₁ ℓ ρ₀ q₀ J) * lam ^ 2 := by
  have D0 := S.D0
  have h1 := Dw_one S ho l0 hℓ l1 hρ hq hr hb
  have h2 := At_near S h hc (Dw_loc (ℓ := ℓ) (lam := lam) S ho hr).toO l0
  have h3 := Dw_zero_norm S ho l0 hℓ hρ hq hb
  set X := Dw (∑ x, k x + (lam : ℂ) • ∑ b, T b) ℓ lam r o
  set X0 := Dw (k x) ℓ lam r o
  have e : At (Vv y) lam X - X0 = At (Vv y) lam (X - X0) + (At (Vv y) lam X0 - X0) := by rw [At_sub]; abel
  rw [e]
  calc _ ≤ ‖At (Vv y) lam (X - X0)‖ + ‖At (Vv y) lam X0 - X0‖ := norm_add_le _ _
    _ ≤ cOne κ₁ τ D ℓ ρ₀ q₀ J * lam ^ 2 + D * (4 * c) * (cZer κ₁ ℓ ρ₀ q₀ J * lam) * lam :=
        add_le_add ((At_uni_norm (Vv_H y) _ _).trans h1) (h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) l0))
    _ = _ := by ring
end one
end EF
