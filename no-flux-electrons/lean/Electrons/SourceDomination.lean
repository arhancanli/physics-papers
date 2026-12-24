/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.SourceForm

/-!
# Gaussian domination with sources, for every block operator: one reflection and the final inequality
-/

open Matrix Finset
open scoped ComplexConjugate

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section final
variable {Λ A U B : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A] [LinearOrder A] [Fintype U] [Fintype B]
  {m : U → Bool → A} {g : U → ℝ} {w : U → U → ℝ} {p q' : B → Λ} {s : B → ℝ}

/-- `Ω = ∑_{kl} w_kl² / (g_k g_l)`. -/
def Om (g : U → ℝ) (w : U → U → ℝ) : ℝ := ∑ k, ∑ l, w k l ^ 2 / (g k * g l)

omit [Fintype U] in
theorem zz_congr [Fintype U] {Λ' 𝒰 : Type} [Fintype Λ'] [LinearOrder Λ'] [Fintype 𝒰] [LinearOrder 𝒰] (K : Cut p q' s) (xl yl : B → Λ') (ε : 𝒰 ≃ B × U × Bool)
    (ρ : Mat (Λ' ×ₗ A)) {d d' : B → ℂ × ℂ} (h : ∀ i, K.C.side i = -1 → d i = d' i) :
    zz g w K xl yl ε m ρ d = zz g w K xl yl ε m ρ d' := by
  unfold zz
  congr 3
  refine sum_congr rfl fun i _ => ?_
  unfold lh; split_ifs with hs
  · rw [h i hs]
  · rfl

/-- **One reflection.**  `|SS(d)|² ≤ exp (Ω ∑_{cut} |h|²) |SS(d_l)| |SS(d_r)|`; the reflected values are real and non-negative. -/
theorem refl_src [Nonempty A] (hg : ∀ k, 0 < g k) (hw : ∀ k l, w l k = -w k l) (hm : ∀ k l, m k false ≠ m l true) {R : Matrix A A ℝ}
    (hR : ∀ k τ β, R (m k τ) β = if β = m k (!τ) then -1 else 0) (hRo : R * Rᵀ = 1) {κ : FreeAlgebra ℝ (A × A)} (hph : PHsym R κ)
    (K : Cut p q' s) {d : B → ℂ × ℂ} (hd : ∀ i, Complex.normSq (d i).1 = 1) :
    Complex.normSq (SS m g w p q' s κ d) ≤ Real.exp (Om g w * ∑ i, if K.C.side i = 0 then Complex.normSq (d i).2 else 0)
      * (‖SS m g w p q' s κ (K.C.dL (1, 0) fl d)‖ * ‖SS m g w p q' s κ (K.C.dR (1, 0) fl d)‖)
    ∧ ∃ x : ℝ, 0 ≤ x ∧ SS m g w p q' s κ (K.C.dL (1, 0) fl d) = (x : ℂ) := by
  obtain ⟨Λ', i1, i2, W, hW⟩ := exists_fb (A := A) K.R K.e K.he hRo
  have hxy : ∀ i, ∃ x y : Λ', (K.C.side i = 0 → W.ι x = if K.R.left (p i) = true then p i else q' i) ∧
      (K.C.side i = -1 → W.ι x = p i ∧ W.ι y = q' i) := by
    intro i
    rcases K.C.tri i with hs | hs | hs
    · obtain ⟨x, hx⟩ := (hW _).1 (K.sl i hs).1
      obtain ⟨y, hy⟩ := (hW _).1 (K.sl i hs).2
      exact ⟨x, y, fun h => absurd (hs.symm.trans h) (by decide), fun _ => ⟨hx, hy⟩⟩
    · by_cases hl : K.R.left (p i) = true
      · obtain ⟨x, hx⟩ := (hW _).1 hl
        exact ⟨x, x, fun _ => by rw [ite_eq_left hl, hx], fun h => absurd (hs.symm.trans h) (by decide)⟩
      · obtain ⟨x, hx⟩ := (hW (q' i)).1 (by rw [(K.sz i hs).1]; exact K.R.r_left hl)
        exact ⟨x, x, fun _ => by rw [ite_eq_right hl, hx], fun h => absurd (hs.symm.trans h) (by decide)⟩
    · have hs' : K.C.side (K.C.θ i) = -1 := by rw [K.C.side_θ, hs]
      obtain ⟨x, _⟩ := (hW _).1 (K.sl _ hs').1
      exact ⟨x, x, fun h => absurd (hs.symm.trans h) (by decide), fun h => absurd (hs.symm.trans h) (by decide)⟩
  choose xl yl hx0 hxl using hxy
  obtain ⟨ρ, hρ⟩ := rho_fold W K.he hph K.R.left_r K.R.rr hW
  let ε : Fin (Fintype.card (B × U × Bool)) ≃ B × U × Bool := (Fintype.equivFin (B × U × Bool)).symm
  have htw : ∀ i (v : ℂ × ℂ), Complex.normSq v.1 = 1 → K.C.tw fl i (K.C.tw fl (K.C.θ i) v) = v ∧ Complex.normSq (K.C.tw fl i v).1 = 1 :=
    fun i v hv => by
      unfold BRefl.tw; rw [K.C.rev_θ]; split_ifs
      · exact ⟨fl_fl hv, fl_unit hv⟩
      · exact ⟨rfl, hv⟩
  have hside : ∀ i, K.C.side i = -1 → K.C.side (K.C.θ i) = 1 := fun i h => by rw [K.C.side_θ, h]; decide
  have adL : ∀ i, Complex.normSq (K.C.dL (1, 0) fl d i).1 = 1 := fun i => by
    unfold BRefl.dL; split_ifs
    · exact hd i
    · exact (htw i _ (hd _)).2
    · simp
  have adR : ∀ i, Complex.normSq (K.C.dR (1, 0) fl d i).1 = 1 := fun i => by
    unfold BRefl.dR; split_ifs
    · exact hd i
    · exact (htw i _ (hd _)).2
    · simp
  have M := master g w K xl yl ε hm W hR hx0 hxl hρ hd
  have ML := master_sym g w K xl yl ε hm W hR hx0 hxl hρ adL (fun i h => BRefl.dL_0 h) (zz g w K xl yl ε m ρ d)
    (zz_congr K xl yl ε ρ fun i h => BRefl.dL_l h)
    (zz_congr K xl yl ε ρ fun i h => by rw [BRefl.dL_r (hside i h), K.C.θθ]; exact (htw i _ (hd i)).1)
  have MR := master_sym g w K xl yl ε hm W hR hx0 hxl hρ adR (fun i h => BRefl.dR_0 h) (zz g w K xl yl ε m ρ fun i => K.C.tw fl i (d (K.C.θ i)))
    (zz_congr K xl yl ε ρ fun i h => BRefl.dR_l h)
    (zz_congr K xl yl ε ρ fun i h => by rw [BRefl.dR_r (hside i h)])
  have pos : ∀ z : Finset (Fin (Fintype.card (B × U × Bool))) → ℂ, 0 ≤ ∑ ζ, (∏ u ∈ ζ, g (ε u).2.1) * Complex.normSq (z ζ) := fun z =>
    sum_nonneg fun ζ _ => mul_nonneg (prod_nonneg fun u _ => (hg _).le) (Complex.normSq_nonneg _)
  refine ⟨?_, _, pos _, ML⟩
  rw [ML, MR, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (pos _), Real.norm_of_nonneg (pos _), M]
  have vv1 : ∀ i, vv K i (d i) = d i ∨ vv K i (d i) = fl (d i) := fun i => by unfold vv; split_ifs <;> simp
  have hvu : ∀ i, Complex.normSq (vv K i (d i)).1 = 1 := fun i => by
    rcases vv1 i with h | h <;> rw [h]
    · exact hd i
    · exact fl_unit (hd i)
  have hvh : ∀ i, Complex.normSq (vv K i (d i)).2 = Complex.normSq (d i).2 := fun i => by
    rcases vv1 i with h | h <;> rw [h]
    simp only [fl, Complex.normSq_neg, Complex.normSq_mul, map_pow, Complex.normSq_conj, hd i, one_pow, mul_one]
  have key := refl_bound (g := fun u => g (ε u).2.1) (fun u => hg _) (φ := phu K ε d) (fun u => by
      have h1 : (vv K (ε u).1 (d (ε u).1)).1 * conj (vv K (ε u).1 (d (ε u).1)).1 = 1 := by rw [Complex.mul_conj, hvu]; rfl
      unfold phu ph; split_ifs
      · exact h1
      · rw [Complex.conj_conj, mul_comm]; exact h1
      · simp) (Vk_anti w ε hw (k1 K d)) (zz g w K xl yl ε m ρ d) (zz g w K xl yl ε m ρ fun i => K.C.tw fl i (d (K.C.θ i)))
  refine key.trans (le_of_eq ?_)
  congr 2
  classical
  have h1 : ∑ u, ∑ v, Complex.normSq (Vk w ε (k1 K d) u v) / (g (ε u).2.1 * g (ε v).2.1)
      = ∑ j : B × U × Bool, ∑ j' : B × U × Bool, (if j.1 = j'.1 ∧ j.2.2 = j'.2.2 then Complex.normSq (k1 K d j.1 j.2.2) * (w j.2.1 j'.2.1 ^ 2 / (g j.2.1 * g j'.2.1)) else 0) := by
    rw [← Equiv.sum_comp ε]
    refine sum_congr rfl fun u _ => ?_
    rw [← Equiv.sum_comp ε]
    refine sum_congr rfl fun v _ => ?_
    unfold Vk; simp only [of_apply]
    split_ifs
    · rw [Complex.normSq_mul, Complex.normSq_ofReal, mul_div_assoc, sq]
    · rw [map_zero, zero_div]
  rw [h1, collapse (fun j j' => Complex.normSq (k1 K d j.1 j.2.2) * (w j.2.1 j'.2.1 ^ 2 / (g j.2.1 * g j'.2.1)))]
  have h2 : ∀ i, ∑ τ, ∑ k, ∑ l, Complex.normSq (k1 K d i τ) * (w k l ^ 2 / (g k * g l))
      = 2 * (Om g w * if K.C.side i = 0 then Complex.normSq (d i).2 else 0) := fun i => by
    have h3 : ∀ τ, ∑ k, ∑ l, Complex.normSq (k1 K d i τ) * (w k l ^ 2 / (g k * g l)) = Complex.normSq (k1 K d i τ) * Om g w := fun τ => by
      unfold Om; rw [mul_sum]; exact sum_congr rfl fun k _ => by rw [mul_sum]
    simp only [h3]
    rw [Fintype.sum_bool]
    unfold k1
    by_cases hs : K.C.side i = 0
    · simp only [hs, ite_true, Bool.false_eq_true, ite_false, Complex.normSq_neg, Complex.normSq_conj, hvh]; ring
    · simp only [hs, ite_false, map_zero, zero_mul, mul_zero, add_zero]
  rw [sum_congr rfl fun i _ => h2 i, ← mul_sum, ← mul_sum]; ring

/-- **Gaussian domination with sources** (finite-dimensional form): for every block operator `κ` with the particle-hole symmetry `R`, all weights `g > 0`,
all antisymmetric `w`, all phases `u_b` and all complex sources `h_b`. -/
theorem source_domination [Nonempty A] (hg : ∀ k, 0 < g k) (hw : ∀ k l, w l k = -w k l) (hm : ∀ k l, m k false ≠ m l true) {R : Matrix A A ℝ}
    (hR : ∀ k τ β, R (m k τ) β = if β = m k (!τ) then -1 else 0) (hRo : R * Rᵀ = 1) {κ : FreeAlgebra ℝ (A × A)} (hph : PHsym R κ)
    {ι : Type} (K : ι → Cut p q' s) (cov : ∀ i, ∃ k, (K k).C.side i = 0) {d : B → ℂ × ℂ} (hd : ∀ i, Complex.normSq (d i).1 = 1) :
    ‖SS m g w p q' s κ d‖ ≤ Real.exp (Om g w / 2 * ∑ i, Complex.normSq (d i).2) * ‖SS m g w p q' s κ fun _ => (1, 0)‖ := by
  have key := fewest_mul (fun k => (K k).C) ((1, 0) : ℂ × ℂ) fl (fun v => Complex.normSq v.1 = 1) (by simp) fl_zero (fun v hv => fl_unit hv)
    (fun v hv => fl_fl hv) cov (fun d => ‖SS m g w p q' s κ d‖ * Real.exp (-(Om g w / 2 * ∑ i, Complex.normSq (d i).2)))
    (fun d => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (fun k d hd => by
      have h1 := (refl_src hg hw hm hR hRo hph (K k) hd).1
      rw [Complex.normSq_eq_norm_sq] at h1
      set S0 := ∑ i, if (K k).C.side i = 0 then Complex.normSq (d i).2 else 0
      have htw : ∀ i (v : ℂ × ℂ), Complex.normSq v.1 = 1 → Complex.normSq ((K k).C.tw fl i v).2 = Complex.normSq v.2 := fun i v hv => by
        unfold BRefl.tw; split_ifs
        · simp only [fl, Complex.normSq_neg, Complex.normSq_mul, map_pow, Complex.normSq_conj, hv, one_pow, mul_one]
        · rfl
      have h2 : ∑ i, Complex.normSq ((K k).C.dL (1, 0) fl d i).2 + ∑ i, Complex.normSq ((K k).C.dR (1, 0) fl d i).2
          = 2 * ∑ i, Complex.normSq (d i).2 - 2 * S0 := by
        have h3 : ∑ i, Complex.normSq (d ((K k).C.θ i)).2 = ∑ i, Complex.normSq (d i).2 :=
          Equiv.sum_comp (Function.Involutive.toPerm (K k).C.θ (K k).C.θθ) fun i => Complex.normSq (d i).2
        have h4 : ∀ i, Complex.normSq ((K k).C.dL (1, 0) fl d i).2 + Complex.normSq ((K k).C.dR (1, 0) fl d i).2
            = Complex.normSq (d i).2 + Complex.normSq (d ((K k).C.θ i)).2 - 2 * (if (K k).C.side i = 0 then Complex.normSq (d i).2 else 0) := fun i => by
          rcases (K k).C.tri i with hs | hs | hs
          · rw [BRefl.dL_l hs, BRefl.dR_l hs, htw _ _ (hd _), ite_eq_right (by rw [hs]; decide)]; ring
          · rw [BRefl.dL_0 hs, BRefl.dR_0 hs, ite_eq_left hs, ((K k).sz i hs).2]; simp; ring
          · rw [BRefl.dL_r hs, BRefl.dR_r hs, htw _ _ (hd _), ite_eq_right (by rw [hs]; decide)]; ring
        rw [← sum_add_distrib, sum_congr rfl fun i _ => h4 i, sum_sub_distrib, sum_add_distrib, h3, ← mul_sum]; ring
      show (‖SS m g w p q' s κ d‖ * _) ^ 2 ≤ (‖_‖ * _) * (‖_‖ * _)
      calc _ = ‖SS m g w p q' s κ d‖ ^ 2 * Real.exp (-(Om g w * ∑ i, Complex.normSq (d i).2)) := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
        _ ≤ (Real.exp (Om g w * S0) * (‖SS m g w p q' s κ ((K k).C.dL (1, 0) fl d)‖ * ‖SS m g w p q' s κ ((K k).C.dR (1, 0) fl d)‖))
              * Real.exp (-(Om g w * ∑ i, Complex.normSq (d i).2)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = (‖SS m g w p q' s κ ((K k).C.dL (1, 0) fl d)‖ * ‖SS m g w p q' s κ ((K k).C.dR (1, 0) fl d)‖)
              * Real.exp (Om g w * S0 + -(Om g w * ∑ i, Complex.normSq (d i).2)) := by rw [Real.exp_add]; ring
        _ = (‖SS m g w p q' s κ ((K k).C.dL (1, 0) fl d)‖ * ‖SS m g w p q' s κ ((K k).C.dR (1, 0) fl d)‖)
              * Real.exp (-(Om g w / 2 * ∑ i, Complex.normSq ((K k).C.dL (1, 0) fl d i).2)
                + -(Om g w / 2 * ∑ i, Complex.normSq ((K k).C.dR (1, 0) fl d i).2)) := by
            congr 2; linear_combination (Om g w / 2) * h2
        _ = _ := by rw [Real.exp_add]; ring) d hd
  simp only [map_zero, sum_const_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at key
  calc _ = ‖SS m g w p q' s κ d‖ * Real.exp (-(Om g w / 2 * ∑ i, Complex.normSq (d i).2)) * Real.exp (Om g w / 2 * ∑ i, Complex.normSq (d i).2) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ _ := by rw [mul_comm (Real.exp _)]; exact mul_le_mul_of_nonneg_right key (Real.exp_pos _).le

/-- The reference value is real and non-negative (as soon as there is one pair of planes). -/
theorem SS_ref_nonneg [Nonempty A] (hg : ∀ k, 0 < g k) (hw : ∀ k l, w l k = -w k l) (hm : ∀ k l, m k false ≠ m l true) {R : Matrix A A ℝ}
    (hR : ∀ k τ β, R (m k τ) β = if β = m k (!τ) then -1 else 0) (hRo : R * Rᵀ = 1) {κ : FreeAlgebra ℝ (A × A)} (hph : PHsym R κ)
    (K : Cut p q' s) : ∃ x : ℝ, 0 ≤ x ∧ SS m g w p q' s κ (fun _ => (1, 0)) = (x : ℂ) := by
  have h := (refl_src hg hw hm hR hRo hph K (d := fun _ => (1, 0)) (fun _ => by simp)).2
  have h1 : K.C.dL ((1, 0) : ℂ × ℂ) fl (fun _ => (1, 0)) = fun _ => (1, 0) := by
    funext i; unfold BRefl.dL BRefl.tw; split_ifs <;> simp [fl_zero]
  rwa [h1] at h
end final
end EF
