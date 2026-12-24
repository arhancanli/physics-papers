/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.Norm

/-!
# One reflection for vectors of the list space; the multiplicative form of "fewest bonds with data"
-/

open Matrix Finset
open scoped ComplexConjugate

noncomputable section

namespace EF

section refl
variable {𝒰 : Type} [Fintype 𝒰] [LinearOrder 𝒰]

theorem car_a : CARf (a : 𝒰 → Mat 𝒰) := ⟨a_a, fun i j => by rw [a_aH, sub_add_cancel]⟩

/-- Multiplication of a function of the set `ζ` by `∏_{u ∈ ζ} w u`. -/
def Dg (w : 𝒰 → ℂ) : Mat 𝒰 := diagonal fun ζ => ∏ u ∈ ζ, w u

theorem Dg_act (w : 𝒰 → ℂ) (ψ : Finset 𝒰 → ℂ) (ζ : Finset 𝒰) : (Dg w *ᵥ ψ) ζ = (∏ u ∈ ζ, w u) * ψ ζ := mulVec_diagonal _ _ _

theorem a_Dg (w : 𝒰 → ℂ) (u : 𝒰) : a u * Dg w = w u • (Dg w * a u) := by
  refine Matrix.ext_of_mulVec_single fun ξ => ?_
  generalize (Pi.single ξ (1 : ℂ) : Finset 𝒰 → ℂ) = ψ
  funext ζ
  rw [smul_mulVec, Pi.smul_apply, ← mulVec_mulVec, ← mulVec_mulVec, a_act, Dg_act, Dg_act, a_act, smul_eq_mul]
  split_ifs with h
  · rw [mul_zero, mul_zero]
  · rw [prod_insert h]; ring

theorem pa_Dg {w : 𝒰 → ℂ} {V V' : Matrix 𝒰 𝒰 ℂ} (h : ∀ i j, V' i j * (w i * w j) = V i j) : Dg w * pa a V = pa a V' * Dg w := by
  unfold pa
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have h1 : a j * a i * Dg w = (w i * w j) • (Dg w * (a j * a i)) := by
    rw [mul_assoc, a_Dg, mul_smul_comm, ← mul_assoc, a_Dg, smul_mul_assoc, smul_smul, mul_assoc]
  rw [smul_mul_assoc, h1, smul_smul, h, mul_smul_comm]

theorem cs {n : Type} [Fintype n] [DecidableEq n] (u w : n → ℂ) : Complex.normSq (star u ⬝ᵥ w) ≤ (ev u 1).re * (ev w 1).re := by
  rw [ev_one, ev_one, Complex.normSq_eq_norm_sq]
  have h1 : ‖star u ⬝ᵥ w‖ ≤ ∑ i, ‖u i‖ * ‖w i‖ :=
    (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i _ => by rw [norm_mul, Pi.star_apply, norm_star]))
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_))
  simp only [Complex.normSq_eq_norm_sq]

/-- **One reflection for the vectors `z_l`, `z_r` of the two halves**: the phases `φ` on the cut disappear, the sources `V` on the cut cost at most
`exp (1/2 ∑ |V_ij|² / (g_i g_j))`. -/
theorem refl_bound {g : 𝒰 → ℝ} (hg : ∀ u, 0 < g u) {φ : 𝒰 → ℂ} (hφ : ∀ u, φ u * conj (φ u) = 1) {V : Matrix 𝒰 𝒰 ℂ} (hV : Vᵀ = -V)
    (zl zr : Finset 𝒰 → ℂ) :
    Complex.normSq (∑ ζ : Finset 𝒰, (∏ u ∈ ζ, ((g u : ℂ) * φ u)) * ((NormedSpace.exp (pa a V) *ᵥ zl) ζ
        * conj ((NormedSpace.exp (pa a (Matrix.of fun i j => -(conj (φ i) * conj (φ j) * V i j))) *ᵥ zr) ζ)))
      ≤ Real.exp ((∑ i, ∑ j, Complex.normSq (V i j) / (g i * g j)) / 2)
        * ((∑ ζ : Finset 𝒰, (∏ u ∈ ζ, g u) * Complex.normSq (zl ζ)) * (∑ ζ : Finset 𝒰, (∏ u ∈ ζ, g u) * Complex.normSq (zr ζ))) := by
  have hr : ∀ u, ((Real.sqrt (g u) : ℝ) : ℂ) ≠ 0 := fun u => by exact_mod_cast (Real.sqrt_pos.2 (hg u)).ne'
  have hr2 : ∀ u, ((Real.sqrt (g u) : ℝ) : ℂ) * ((Real.sqrt (g u) : ℝ) : ℂ) = (g u : ℂ) := fun u => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hg u).le]
  have hφ0 : ∀ u, φ u ≠ 0 := fun u h => by have := hφ u; rw [h, zero_mul] at this; exact zero_ne_one this
  let w : 𝒰 → ℂ := fun u => ((Real.sqrt (g u) : ℝ) : ℂ) * φ u
  let w' : 𝒰 → ℂ := fun u => ((Real.sqrt (g u) : ℝ) : ℂ)
  have hw : ∀ u, w u ≠ 0 := fun u => mul_ne_zero (hr u) (hφ0 u)
  let V1 : Matrix 𝒰 𝒰 ℂ := Matrix.of fun i j => V i j / (w i * w j)
  have hV1 : V1ᵀ = -V1 := by
    ext i j
    have := congrFun (congrFun hV i) j
    rw [transpose_apply, Matrix.neg_apply] at this
    show V j i / (w j * w i) = -(V i j / (w i * w j))
    rw [this, mul_comm (w j), neg_div]
  set Q := pa a V1 with hQ
  have q1 : Dg w * NormedSpace.exp (pa a V) = NormedSpace.exp Q * Dg w :=
    exp_inter (pa_Dg fun i j => div_mul_cancel₀ _ (mul_ne_zero (hw i) (hw j)))
  have q2 : Dg w' * NormedSpace.exp (pa a (Matrix.of fun i j => -(conj (φ i) * conj (φ j) * V i j))) = NormedSpace.exp (-Q) * Dg w' := by
    have h1 : pa a (-V1) = -Q := by
      rw [hQ]; unfold pa
      rw [← smul_neg, ← sum_neg_distrib]; congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => by rw [Matrix.neg_apply, neg_smul]
    rw [← h1]
    refine exp_inter (pa_Dg fun i j => ?_)
    show -(V i j / (((Real.sqrt (g i) : ℝ) : ℂ) * φ i * (((Real.sqrt (g j) : ℝ) : ℂ) * φ j))) * (((Real.sqrt (g i) : ℝ) : ℂ) * ((Real.sqrt (g j) : ℝ) : ℂ))
      = -(conj (φ i) * conj (φ j) * V i j)
    have hi : conj (φ i) = (φ i)⁻¹ := eq_inv_of_mul_eq_one_right (hφ i)
    have hj : conj (φ j) = (φ j)⁻¹ := eq_inv_of_mul_eq_one_right (hφ j)
    have k1 := hr i; have k2 := hr j; have k3 := hφ0 i; have k4 := hφ0 j
    rw [hi, hj]; field_simp
  have hS : (∑ ζ : Finset 𝒰, (∏ u ∈ ζ, ((g u : ℂ) * φ u)) * ((NormedSpace.exp (pa a V) *ᵥ zl) ζ
        * conj ((NormedSpace.exp (pa a (Matrix.of fun i j => -(conj (φ i) * conj (φ j) * V i j))) *ᵥ zr) ζ)))
      = star (Dg w' *ᵥ zr) ⬝ᵥ ((NormedSpace.exp (-Qᴴ) * NormedSpace.exp Q) *ᵥ (Dg w *ᵥ zl)) := by
    have h1 : NormedSpace.exp (-Qᴴ) = (NormedSpace.exp (-Q))ᴴ := by rw [← Matrix.exp_conjTranspose, conjTranspose_neg]
    rw [h1, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, mulVec_mulVec, mulVec_mulVec, ← q1, ← q2, ← mulVec_mulVec, ← mulVec_mulVec]
    refine sum_congr rfl fun ζ _ => ?_
    rw [Pi.star_apply, Dg_act, Dg_act, RCLike.star_def, map_mul]
    have h2 : conj (∏ u ∈ ζ, w' u) * (∏ u ∈ ζ, w u) = ∏ u ∈ ζ, ((g u : ℂ) * φ u) := by
      rw [map_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun u _ => ?_
      show conj ((Real.sqrt (g u) : ℝ) : ℂ) * (((Real.sqrt (g u) : ℝ) : ℂ) * φ u) = _
      rw [Complex.conj_ofReal, ← mul_assoc, hr2]
    rw [← h2]; ring
  have n1 : (ev (Dg w *ᵥ zl) 1).re = ∑ ζ : Finset 𝒰, (∏ u ∈ ζ, g u) * Complex.normSq (zl ζ) := by
    rw [ev_one]
    refine sum_congr rfl fun ζ _ => ?_
    rw [Dg_act, Complex.normSq_mul, map_prod]
    congr 1
    refine prod_congr rfl fun u _ => ?_
    have h3 : Complex.normSq (φ u) = 1 := by have := hφ u; rw [Complex.mul_conj] at this; exact_mod_cast this
    show Complex.normSq (((Real.sqrt (g u) : ℝ) : ℂ) * φ u) = g u
    rw [Complex.normSq_mul, h3, mul_one, Complex.normSq_ofReal, Real.mul_self_sqrt (hg u).le]
  have n2 : (ev (Dg w' *ᵥ zr) 1).re = ∑ ζ : Finset 𝒰, (∏ u ∈ ζ, g u) * Complex.normSq (zr ζ) := by
    rw [ev_one]
    refine sum_congr rfl fun ζ _ => ?_
    rw [Dg_act, Complex.normSq_mul, map_prod]
    congr 1
    refine prod_congr rfl fun u _ => ?_
    show Complex.normSq ((Real.sqrt (g u) : ℝ) : ℂ) = g u
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (hg u).le]
  have hf : fro V1 = ∑ i, ∑ j, Complex.normSq (V i j) / (g i * g j) := by
    unfold fro
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have h3 : ∀ u, Complex.normSq (w u) = g u := fun u => by
      have h4 : Complex.normSq (φ u) = 1 := by have := hφ u; rw [Complex.mul_conj] at this; exact_mod_cast this
      show Complex.normSq (((Real.sqrt (g u) : ℝ) : ℂ) * φ u) = g u
      rw [Complex.normSq_mul, h4, mul_one, Complex.normSq_ofReal, Real.mul_self_sqrt (hg u).le]
    show Complex.normSq (V i j / (w i * w j)) = _
    rw [Complex.normSq_div, Complex.normSq_mul, h3, h3]
  rw [hS, ← hf, ← n1, ← n2]
  refine (cs _ _).trans ?_
  have key := pair_norm car_a _ V1 hV1 le_rfl (Dg w *ᵥ zl)
  calc _ ≤ (ev (Dg w' *ᵥ zr) 1).re * (Real.exp (fro V1 / 2) * (ev (Dg w *ᵥ zl) 1).re) := mul_le_mul_of_nonneg_left key (ev_one_nonneg _)
    _ = _ := by ring
end refl

/-- `fewest` for products: `E(d)² ≤ E(d_l) E(d_r)`. -/
theorem fewest_mul {B 𝒟 ι : Type} [Fintype B] (C : ι → BRefl B) (z : 𝒟) (fl : 𝒟 → 𝒟) (adm : 𝒟 → Prop) (hz : adm z) (hfz : fl z = z)
    (hfa : ∀ v, adm v → adm (fl v)) (hff : ∀ v, adm v → fl (fl v) = v) (cov : ∀ b, ∃ i, (C i).side b = 0) (E : (B → 𝒟) → ℝ) (hE : ∀ d, 0 ≤ E d)
    (half : ∀ i d, (∀ b, adm (d b)) → E d ^ 2 ≤ E ((C i).dL z fl d) * E ((C i).dR z fl d))
    (d : B → 𝒟) (hd : ∀ b, adm (d b)) : E d ≤ E (fun _ => z) := by
  classical
  let V : Finset 𝒟 := insert z (univ.image d ∪ univ.image fun b => fl (d b))
  have hV1 : ∀ v ∈ V, adm v := by
    intro v hv
    simp only [V, mem_insert, mem_union, mem_image, mem_univ, true_and] at hv
    rcases hv with rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact hz
    · exact hd b
    · exact hfa _ (hd b)
  have hV2 : ∀ v ∈ V, fl v ∈ V := by
    intro v hv
    simp only [V, mem_insert, mem_union, mem_image, mem_univ, true_and] at hv ⊢
    rcases hv with rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl hfz
    · exact Or.inr (Or.inr ⟨b, rfl⟩)
    · exact Or.inr (Or.inl ⟨b, (hff _ (hd b)).symm⟩)
  let T : Finset (B → 𝒟) := Fintype.piFinset fun _ => V
  have hT : ∀ d', d' ∈ T ↔ ∀ b, d' b ∈ V := fun d' => Fintype.mem_piFinset
  have hdT : d ∈ T := (hT d).2 fun b => by simp [V]
  have hzV : z ∈ V := mem_insert_self _ _
  have htw : ∀ i, ∀ d' ∈ T, ∀ b, (C i).tw fl b (d' ((C i).θ b)) ∈ V := by
    intro i d' h b; unfold BRefl.tw; split_ifs
    · exact hV2 _ ((hT _).1 h _)
    · exact (hT _).1 h _
  have hL : ∀ i, ∀ d' ∈ T, (C i).dL z fl d' ∈ T := fun i d' h => (hT _).2 fun b => by
    unfold BRefl.dL; split_ifs
    · exact (hT _).1 h b
    · exact htw i d' h b
    · exact hzV
  have hR : ∀ i, ∀ d' ∈ T, (C i).dR z fl d' ∈ T := fun i d' h => (hT _).2 fun b => by
    unfold BRefl.dR; split_ifs
    · exact (hT _).1 h b
    · exact htw i d' h b
    · exact hzV
  obtain ⟨m, hmT, hm⟩ := T.exists_max_image E ⟨d, hdT⟩
  rcases (hE m).eq_or_lt with h00 | hpos
  · exact (hm d hdT).trans (h00 ▸ hE _)
  obtain ⟨m', hm'T, hm'⟩ := (T.filter fun d' => E d' = E m).exists_min_image (nz z) ⟨m, mem_filter.2 ⟨hmT, rfl⟩⟩
  obtain ⟨h1, h2⟩ := mem_filter.1 hm'T
  have h0 : ∀ b, m' b = z := by
    by_contra hcon
    obtain ⟨b0, hb0⟩ := not_forall.1 hcon
    obtain ⟨i, hi⟩ := cov b0
    have k := half i m' (fun b => hV1 _ ((hT _).1 h1 b))
    have kL := hm _ (hL i m' h1)
    have kR := hm _ (hR i m' h1)
    rw [h2] at k
    have pL := hE ((C i).dL z fl m')
    have pR := hE ((C i).dR z fl m')
    have eL : E ((C i).dL z fl m') = E m := le_antisymm kL (by nlinarith)
    have eR : E ((C i).dR z fl m') = E m := le_antisymm kR (by nlinarith)
    have nL := hm' _ (mem_filter.2 ⟨hL i m' h1, eL⟩)
    have nR := hm' _ (mem_filter.2 ⟨hR i m' h1, eR⟩)
    have := (C i).count hfz m' b0 hi hb0
    omega
  have h6 : m' = fun _ => z := funext h0
  rw [← h6, h2]; exact hm d hdT
end EF
