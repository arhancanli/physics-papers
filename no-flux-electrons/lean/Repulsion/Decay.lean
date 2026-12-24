/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Repulsion.Symmetry

/-!
# Evolutions against sums of exponentials
`evo`: if `y ≈ ∑ b_k` and `H b_k ≈ e_k b_k`, then `⟨p, e^{-uH} y⟩` differs from `∑ ⟨p, b_k⟩ e^{-e_k u}` by at most `D e^{-g u / 2}`.
`int_low`, `int_up`: what this gives for `∫₀^∞ F²`.
-/

open Matrix Finset GD EF MeasureTheory
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace RB

section vec
variable {n : Type} [Fintype n] [DecidableEq n]
/-- The norm of a vector. -/
def nm (v : n → ℂ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖
theorem nm_nonneg (v : n → ℂ) : 0 ≤ nm v := norm_nonneg _
theorem nm_add (v w : n → ℂ) : nm (v + w) ≤ nm v + nm w := norm_add_le (WithLp.toLp 2 v : EuclideanSpace ℂ n) (WithLp.toLp 2 w)
theorem nm_sub (v w : n → ℂ) : nm (v - w) ≤ nm v + nm w := norm_sub_le (WithLp.toLp 2 v : EuclideanSpace ℂ n) (WithLp.toLp 2 w)
theorem nm_sum {ι : Type} (s : Finset ι) (f : ι → n → ℂ) : nm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nm]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha]; exact (nm_add _ _).trans (by linarith)
theorem nm_smul (c : ℂ) (v : n → ℂ) : nm (c • v) = ‖c‖ * nm v := norm_smul c (WithLp.toLp 2 v : EuclideanSpace ℂ n)
theorem nm_mul (X : Matrix n n ℂ) (v : n → ℂ) : nm (X *ᵥ v) ≤ ‖X‖ * nm v := Matrix.l2_opNorm_mulVec X (WithLp.toLp 2 v)
theorem nm_sq (v : n → ℂ) : nm v ^ 2 = (star v ⬝ᵥ v).re := by
  unfold nm; rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  show ‖v i‖ ^ 2 = (conj (v i) * v i).re
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
theorem nm_le {v : n → ℂ} {c : ℝ} (hc : 0 ≤ c) (h : (star v ⬝ᵥ v).re ≤ c ^ 2) : nm v ≤ c := by
  rw [← nm_sq] at h; exact (abs_le_of_sq_le_sq' h hc).2
theorem nm_cs (v w : n → ℂ) : ‖star v ⬝ᵥ w‖ ≤ nm v * nm w := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 v : EuclideanSpace ℂ n) (WithLp.toLp 2 w)
  rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
theorem nm_cs_re (v w : n → ℂ) : |(star v ⬝ᵥ w).re| ≤ nm v * nm w := (Complex.abs_re_le_norm _).trans (nm_cs v w)
end vec

section evo
variable {n : Type} [Fintype n] [DecidableEq n] {H q : Matrix n n ℂ} {g : ℝ}

/-- The evolution on the range of the projection above the gap. -/
theorem ev_dec (hH : Hᴴ = H) (hqH : qᴴ = q) (hqq : q * q = q) (hc : H * q = H) (hg : (g : ℂ) • q ≤ H) {y : n → ℂ} (hy : q *ᵥ y = y) (p : n → ℂ) {u : ℝ} (hu : 0 ≤ u) :
    |(star p ⬝ᵥ (ee H (-u) *ᵥ y)).re| ≤ nm p * nm y * Real.exp (-(g * u)) := by
  have h1 : ee H (-u) *ᵥ y = (ee H (-u) * q) *ᵥ y := by rw [← mulVec_mulVec, hy]
  rw [h1]
  refine (nm_cs_re _ _).trans ?_
  have h2 := (nm_mul (ee H (-u) * q) y).trans (mul_le_mul_of_nonneg_right (decay_gen hH hqH hqq hc hg hu) (nm_nonneg y))
  calc _ ≤ nm p * (Real.exp (-(g * u)) * nm y) := mul_le_mul_of_nonneg_left h2 (nm_nonneg p)
    _ = _ := by ring
/-- `u e^{-gu} ≤ (2/g) e^{-gu/2}`. -/
theorem u_exp {g u : ℝ} (hg : 0 < g) : u * Real.exp (-(g * u)) ≤ 2 / g * Real.exp (-(g * u) / 2) := by
  have h1 : g * u / 2 ≤ Real.exp (g * u / 2) := by linarith [Real.add_one_le_exp (g * u / 2)]
  have h2 : Real.exp (-(g * u)) = Real.exp (-(g * u) / 2) * Real.exp (-(g * u) / 2) := by rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (g * u / 2) * Real.exp (-(g * u) / 2) = 1 := by rw [← Real.exp_add]; rw [show g * u / 2 + -(g * u) / 2 = 0 by ring, Real.exp_zero]
  have h4 := Real.exp_pos (-(g * u) / 2)
  have h5 : u * Real.exp (-(g * u) / 2) ≤ 2 / g := by
    rw [le_div_iff₀ hg]
    have := mul_le_mul_of_nonneg_right h1 h4.le
    rw [h3] at this; nlinarith
  rw [h2, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h5 h4.le
/-- One approximate eigenvector. -/
theorem ev_one (hH : Hᴴ = H) (hqH : qᴴ = q) (hqq : q * q = q) (hc : H * q = H) (hg0 : 0 < g) (hg : (g : ℂ) • q ≤ H) {b : n → ℂ} (hb : q *ᵥ b = b) {e : ℝ} (he : g ≤ e) (p : n → ℂ) {u : ℝ} (hu : 0 ≤ u) :
    |(star p ⬝ᵥ (ee H (-u) *ᵥ b)).re - Real.exp (-(e * u)) * (star p ⬝ᵥ b).re| ≤ nm p * nm (H *ᵥ b - (e : ℂ) • b) * (2 / g) * Real.exp (-(g * u) / 2) := by
  obtain ⟨r, hr⟩ : ∃ r, r = H *ᵥ b - (e : ℂ) • b := ⟨_, rfl⟩
  have hqc : q * H = H := by have := congrArg conjTranspose hc; rwa [conjTranspose_mul, hH, hqH] at this
  have hrq : q *ᵥ r = r := by rw [hr, mulVec_sub, mulVec_mulVec, hqc, mulVec_smul, hb]
  let φ : ℝ → ℝ := fun s => Real.exp (-(e * (u - s))) * (star p ⬝ᵥ (ee H (-s) *ᵥ b)).re
  have hd : ∀ s, HasDerivAt φ (-(Real.exp (-(e * (u - s))) * (star p ⬝ᵥ (ee H (-s) *ᵥ r)).re)) s := fun s => by
    have h1 : HasDerivAt (fun s => Real.exp (-(e * (u - s)))) (Real.exp (-(e * (u - s))) * e) s := by
      have : HasDerivAt (fun s => -(e * (u - s))) e s := by
        have e2 : (fun s => -(e * (u - s))) = fun y => -e * (u - id y) := by funext y; simp only [id]; ring
        rw [e2]; exact (((hasDerivAt_id s).const_sub u).const_mul (-e)).congr_deriv (by ring)
      exact this.exp
    have h2 : HasDerivAt (fun s : ℝ => (star p ⬝ᵥ (ee H (-s) *ᵥ b)).re) (rf p b (-(H * ee H (-s)))) s := (rf p b).hasFDerivAt.comp_hasDerivAt s (ee_deriv H s)
    have h3 : rf p b (-(H * ee H (-s))) = -(star p ⬝ᵥ (ee H (-s) *ᵥ r)).re - e * (star p ⬝ᵥ (ee H (-s) *ᵥ b)).re := by
      have hcm : H * ee H (-s) = ee H (-s) * H := ((Commute.refl H).smul_right ((-s : ℝ) : ℂ)).exp_right.eq
      have hb' : H *ᵥ b = r + (e : ℂ) • b := by rw [hr]; abel
      rw [map_neg, hcm, rf_app, ← mulVec_mulVec, hb', mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]; ring
    have h4 := h1.mul h2
    rw [h3] at h4
    refine h4.congr_deriv ?_
    ring
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) u, ‖-(Real.exp (-(e * (u - s))) * (star p ⬝ᵥ (ee H (-s) *ᵥ r)).re)‖ ≤ nm p * nm r * Real.exp (-(g * u)) := fun s hs => by
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := ev_dec hH hqH hqq hc hg hrq p hs.1
    have h2 : Real.exp (-(e * (u - s))) ≤ Real.exp (-(g * (u - s))) := Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right he (sub_nonneg.2 hs.2); linarith)
    calc _ ≤ Real.exp (-(g * (u - s))) * (nm p * nm r * Real.exp (-(g * s))) := mul_le_mul h2 h1 (abs_nonneg _) (Real.exp_pos _).le
      _ = nm p * nm r * (Real.exp (-(g * (u - s))) * Real.exp (-(g * s))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have h1 := (convex_Icc (0 : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le (fun s _ => (hd s).hasDerivWithinAt) hbd (Set.left_mem_Icc.2 hu) (Set.right_mem_Icc.2 hu)
  have e1 : φ u = (star p ⬝ᵥ (ee H (-u) *ᵥ b)).re := by show Real.exp (-(e * (u - u))) * _ = _; rw [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul]
  have e0 : φ 0 = Real.exp (-(e * u)) * (star p ⬝ᵥ b).re := by show Real.exp (-(e * (u - 0))) * (star p ⬝ᵥ (ee H (-0) *ᵥ b)).re = _; rw [neg_zero, ee_zero, one_mulVec, sub_zero]
  rw [e1, e0, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_of_nonneg hu] at h1
  rw [← hr]
  refine h1.trans ?_
  have h2 := mul_le_mul_of_nonneg_left (u_exp (u := u) hg0) (mul_nonneg (nm_nonneg p) (nm_nonneg r))
  calc _ = nm p * nm r * (u * Real.exp (-(g * u))) := by ring
    _ ≤ _ := h2
    _ = _ := by ring
/-- **A sum of approximate eigenvectors.** -/
theorem evo (hH : Hᴴ = H) (hqH : qᴴ = q) (hqq : q * q = q) (hc : H * q = H) (hg0 : 0 < g) (hg : (g : ℂ) • q ≤ H) {ι : Type} (s : Finset ι) {b : ι → n → ℂ} (hb : ∀ i ∈ s, q *ᵥ b i = b i) {e : ι → ℝ}
    (he : ∀ i ∈ s, g ≤ e i) {y : n → ℂ} (hy : q *ᵥ y = y) {ρ δ : ℝ} (hρ : ∑ i ∈ s, nm (H *ᵥ b i - (e i : ℂ) • b i) ≤ ρ) (hδ : nm (y - ∑ i ∈ s, b i) ≤ δ) (p : n → ℂ) {u : ℝ} (hu : 0 ≤ u) :
    |(star p ⬝ᵥ (ee H (-u) *ᵥ y)).re - ∑ i ∈ s, (star p ⬝ᵥ b i).re * Real.exp (-(e i * u))| ≤ nm p * (δ + 2 / g * ρ) * Real.exp (-(g * u) / 2) := by
  have h1 : (star p ⬝ᵥ (ee H (-u) *ᵥ y)).re - ∑ i ∈ s, (star p ⬝ᵥ b i).re * Real.exp (-(e i * u))
      = (star p ⬝ᵥ (ee H (-u) *ᵥ (y - ∑ i ∈ s, b i))).re + ∑ i ∈ s, ((star p ⬝ᵥ (ee H (-u) *ᵥ b i)).re - Real.exp (-(e i * u)) * (star p ⬝ᵥ b i).re) := by
    rw [mulVec_sub, dotProduct_sub, Complex.sub_re, mulVec_sum, dotProduct_sum, Complex.re_sum, sum_sub_distrib]
    rw [sum_congr rfl fun i _ => mul_comm ((star p ⬝ᵥ b i).re) _]; ring
  have hy' : q *ᵥ (y - ∑ i ∈ s, b i) = y - ∑ i ∈ s, b i := by rw [mulVec_sub, hy, mulVec_sum, sum_congr rfl hb]
  have h2 := ev_dec hH hqH hqq hc hg hy' p hu
  have h3 : Real.exp (-(g * u)) ≤ Real.exp (-(g * u) / 2) := Real.exp_le_exp.2 (by have := mul_nonneg hg0.le hu; linarith)
  have h4 : |∑ i ∈ s, ((star p ⬝ᵥ (ee H (-u) *ᵥ b i)).re - Real.exp (-(e i * u)) * (star p ⬝ᵥ b i).re)| ≤ nm p * ρ * (2 / g) * Real.exp (-(g * u) / 2) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => ev_one hH hqH hqq hc hg0 hg (hb i hi) (he i hi) p hu).trans ?_)
    rw [← sum_mul, ← sum_mul, ← mul_sum]
    have := nm_nonneg p
    gcongr
  have h5 : nm p * nm (y - ∑ i ∈ s, b i) * Real.exp (-(g * u)) ≤ nm p * δ * Real.exp (-(g * u) / 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hδ (nm_nonneg p)) h3 (Real.exp_pos _).le (mul_nonneg (nm_nonneg p) ((nm_nonneg _).trans hδ))
  rw [h1]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ nm p * δ * Real.exp (-(g * u) / 2) + nm p * ρ * (2 / g) * Real.exp (-(g * u) / 2) := add_le_add (h2.trans h5) h4
    _ = _ := by ring
end evo

section int
variable {ι : Type} (s : Finset ι) (c e : ι → ℝ)
/-- `∑ c_i c_j / (e_i + e_j) = ∫₀^∞ (∑ c_i e^{-e_i u})² du`. -/
def Iq : ℝ := ∑ i ∈ s, ∑ j ∈ s, c i * c j / (e i + e j)
theorem sum_exp (he : ∀ i ∈ s, 0 < e i) : IntegrableOn (fun u : ℝ => (∑ i ∈ s, c i * Real.exp (-(e i * u))) ^ 2) (Set.Ioi 0) ∧ ∫ u in Set.Ioi (0 : ℝ), (∑ i ∈ s, c i * Real.exp (-(e i * u))) ^ 2 = Iq s c e := by
  have h1 : (fun u : ℝ => (∑ i ∈ s, c i * Real.exp (-(e i * u))) ^ 2) = fun u => ∑ i ∈ s, ∑ j ∈ s, c i * c j * Real.exp (-(e i + e j) * u) := funext fun u => by
    rw [sq, sum_mul_sum]; refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show -(e i + e j) * u = -(e i * u) + -(e j * u) by ring, Real.exp_add]; ring
  have i1 : ∀ i ∈ s, ∀ j ∈ s, IntegrableOn (fun u : ℝ => c i * c j * Real.exp (-(e i + e j) * u)) (Set.Ioi 0) := fun i hi j hj => (exp_neg_integrableOn_Ioi 0 (add_pos (he i hi) (he j hj))).const_mul _
  rw [h1]
  refine ⟨integrable_finset_sum _ fun i hi => integrable_finset_sum _ fun j hj => i1 i hi j hj, ?_⟩
  rw [integral_finset_sum _ fun i hi => integrable_finset_sum _ fun j hj => i1 i hi j hj]
  refine sum_congr rfl fun i hi => ?_
  rw [integral_finset_sum _ fun j hj => i1 i hi j hj]
  refine sum_congr rfl fun j hj => ?_
  have h2 := add_pos (he i hi) (he j hj)
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(e i + e j) < 0), mul_zero, Real.exp_zero]; field_simp
theorem tail_int {D g : ℝ} (hg : 0 < g) : IntegrableOn (fun u : ℝ => (D * Real.exp (-(g * u) / 2)) ^ 2) (Set.Ioi 0) ∧ ∫ u in Set.Ioi (0 : ℝ), (D * Real.exp (-(g * u) / 2)) ^ 2 = D ^ 2 / g := by
  have h1 : (fun u : ℝ => (D * Real.exp (-(g * u) / 2)) ^ 2) = fun u => D ^ 2 * Real.exp (-g * u) := funext fun u => by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [h1]
  refine ⟨(exp_neg_integrableOn_Ioi 0 hg).const_mul _, ?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -g < 0), mul_zero, Real.exp_zero]; field_simp
variable {F : ℝ → ℝ} (hF : IntegrableOn (fun u => F u ^ 2) (Set.Ioi 0)) (he : ∀ i ∈ s, 0 < e i) {D g : ℝ} (hg : 0 < g)
  (h : ∀ u : ℝ, 0 ≤ u → |F u - ∑ i ∈ s, c i * Real.exp (-(e i * u))| ≤ D * Real.exp (-(g * u) / 2))
include hF he hg h
theorem int_low : Iq s c e / 2 - D ^ 2 / g ≤ ∫ u in Set.Ioi (0 : ℝ), F u ^ 2 := by
  obtain ⟨a1, a2⟩ := sum_exp s c e he; obtain ⟨b1, b2⟩ := tail_int (D := D) hg
  rw [← a2, ← b2, ← integral_div, ← integral_sub (a1.div_const 2) b1]
  refine setIntegral_mono_on ((a1.div_const 2).sub b1) hF measurableSet_Ioi fun u hu => ?_
  have h1 := h u (le_of_lt hu)
  have h2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  nlinarith [sq_nonneg (2 * F u - ∑ i ∈ s, c i * Real.exp (-(e i * u)))]
theorem int_up : ∫ u in Set.Ioi (0 : ℝ), F u ^ 2 ≤ 2 * Iq s c e + 2 * (D ^ 2 / g) := by
  obtain ⟨a1, a2⟩ := sum_exp s c e he; obtain ⟨b1, b2⟩ := tail_int (D := D) hg
  rw [← a2, ← b2, ← integral_const_mul, ← integral_const_mul, ← integral_add (a1.const_mul 2) (b1.const_mul 2)]
  refine setIntegral_mono_on hF ((a1.const_mul 2).add (b1.const_mul 2)) measurableSet_Ioi fun u hu => ?_
  have h1 := h u (le_of_lt hu)
  have h2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  nlinarith [sq_nonneg (F u - 2 * ∑ i ∈ s, c i * Real.exp (-(e i * u)))]
end int
end RB
#print axioms RB.evo
#print axioms RB.int_low
#print axioms RB.int_up
