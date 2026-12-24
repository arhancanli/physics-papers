/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.AllSources

/-!
# The word between the kernels: `P D⁰ P = λ (κ/2) S`

`sq_tri`: an even function of the time difference has twice the integral over the square than over the triangle.  `word_ker_gen`: if `P a_i e^{-uk} a_j P = r_ij(u) S` for `u ≥ 0`, then `P D⁰ P = (λ κ / 2) S`, `κ = kap ℓ r`.
-/

open Matrix Finset MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

namespace EF

theorem sq_tri {f : ℝ → ℝ} (hf : Continuous f) (he : ∀ u, f (-u) = f u) (ℓ : ℝ) : ∫ p in Sq ℓ, f (p.1 - p.2) = 2 * ∫ p in Tri ℓ, f (p.1 - p.2) := by
  have hS : MeasurableSet (Prod.swap ⁻¹' Tri ℓ : Set (ℝ × ℝ)) := measurable_swap (tri_meas ℓ)
  have hc : Continuous fun p : ℝ × ℝ => f (p.1 - p.2) := hf.comp (continuous_fst.sub continuous_snd)
  have h1 : ∫ p in Prod.swap ⁻¹' Tri ℓ, f (p.1 - p.2) = ∫ p in Tri ℓ, f (p.1 - p.2) := by
    have a1 : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) := Measure.measurePreserving_swap
    have a2 : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) := MeasurableEquiv.prodComm.measurableEmbedding
    rw [← a1.setIntegral_preimage_emb a2 (fun p : ℝ × ℝ => f (p.1 - p.2)) (Tri ℓ)]
    refine setIntegral_congr_fun hS fun p _ => ?_
    show f (p.1 - p.2) = f (p.2 - p.1)
    rw [← he, neg_sub]
  have h0 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ p.2 := by
    have h : (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      rw [Measure.volume_eq_prod, Measure.measure_prod_null (measurableSet_eq_fun measurable_fst measurable_snd)]
      refine Filter.Eventually.of_forall fun x => ?_
      have e : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
      show volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
      rw [e]; exact Real.volume_singleton
    exact compl_mem_ae_iff.2 h
  have h2 : (Sq ℓ : Set (ℝ × ℝ)) =ᵐ[volume] (Tri ℓ ∪ Prod.swap ⁻¹' Tri ℓ : Set (ℝ × ℝ)) := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [h0] with p hp
    constructor
    · rintro ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
      rcases lt_or_gt_of_ne hp with h | h
      · exact Or.inr ⟨a1, h, a4⟩
      · exact Or.inl ⟨a3, h, a2⟩
    · rintro (⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩)
      · exact ⟨⟨a1.trans a2, a3⟩, ⟨a1, a2.trans a3⟩⟩
      · exact ⟨⟨a1, a2.trans a3⟩, ⟨a1.trans a2, a3⟩⟩
  have i2 : IntegrableOn (fun p : ℝ × ℝ => f (p.1 - p.2)) (Prod.swap ⁻¹' Tri ℓ) := by
    refine (hc.continuousOn.integrableOn_compact ((isCompact_Icc (a := -(ℓ / 2)) (b := ℓ / 2)).prod (isCompact_Icc (a := -(ℓ / 2)) (b := ℓ / 2)))).mono_set ?_
    rintro p ⟨a1, a2, a3⟩
    exact ⟨⟨a1.le, (a2.trans a3).le⟩, ⟨(a1.trans a2).le, a3.le⟩⟩
  have dj : Disjoint (Tri ℓ) (Prod.swap ⁻¹' Tri ℓ) := Set.disjoint_left.2 fun p h h' => lt_asymm h.2.1 h'.2.1
  rw [setIntegral_congr_set h2, setIntegral_union dj hS (tri_int hc ℓ) i2, h1, two_mul]

section word
variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J]

theorem word_ker_gen {k p S : Matrix n n ℂ} (h1 : k * p = 0) (h2 : p * k = 0) {o : J → Matrix n n ℂ} {r : J → J → ℝ → ℝ} (hr : ∀ i j, Continuous (r i j)) (he : ∀ i j u, r i j (-u) = r i j u)
    (h : ∀ i j u, 0 ≤ u → p * (o i * ee k (-u) * o j) * p = (r i j u : ℂ) • S) (ℓ lam : ℝ) : p * Dw k ℓ lam r o * p = ((lam * kap ℓ r / 2 : ℝ) : ℂ) • S := by
  have hc : Commute k p := by show k * p = p * k; rw [h1, h2]
  have e0 : ∀ t, p * ee k t = p := fun t => by
    have h3 : p * NormedSpace.exp ((t : ℂ) • k) = NormedSpace.exp (0 : Matrix n n ℂ) * p := exp_inter (by rw [mul_smul_comm, h2, smul_zero, zero_mul])
    unfold ee; rw [h3, NormedSpace.exp_zero, one_mul]
  have e1 : ∀ t, ee k t * p = p := fun t => by
    have : Commute (ee k t) p := (hc.smul_left _).exp_left
    rw [this.eq, e0]
  have key : ∀ i j, p * (∫ q in Tri ℓ, r i j (q.1 - q.2) • (At k q.1 (o i) * At k q.2 (o j))) * p = (∫ q in Tri ℓ, r i j (q.1 - q.2) ^ 2) • S := fun i j => by
    have i1 := tri_int (dw_cont k hr (o i) (o j) i j) ℓ
    rw [← integral_const_mul_of_integrable i1, ← integral_mul_const_of_integrable (i1.const_mul _), ← integral_smul_const]
    refine setIntegral_congr_fun (tri_meas ℓ) fun q hq => ?_
    show p * (r i j (q.1 - q.2) • (At k q.1 (o i) * At k q.2 (o j))) * p = r i j (q.1 - q.2) ^ 2 • S
    have h3 := h i j (q.1 - q.2) (by linarith [hq.2.1])
    have h4 : p * (At k q.1 (o i) * At k q.2 (o j)) * p = p * (o i * ee k (-(q.1 - q.2)) * o j) * p := by
      have e2 : ee k (-(q.1 - q.2)) = ee k (-q.1) * ee k q.2 := by rw [ee_add]; congr 1; ring
      unfold At; rw [e2]
      calc _ = (p * ee k q.1) * o i * ee k (-q.1) * ee k q.2 * o j * (ee k (-q.2) * p) := by simp only [mul_assoc]
        _ = _ := by rw [e0, e1]; simp only [mul_assoc]
    rw [mul_smul_comm, smul_mul_assoc, h4, h3, sq, mul_smul, rsm (r i j (q.1 - q.2)) S]
  unfold Dw
  rw [mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]
  have e3 : ∑ i, p * (∑ j, ∫ q in Tri ℓ, r i j (q.1 - q.2) • (At k q.1 (o i) * At k q.2 (o j))) * p = (kap ℓ r / 2) • S := by
    have e4 : kap ℓ r / 2 = ∑ i, ∑ j, ∫ q in Tri ℓ, r i j (q.1 - q.2) ^ 2 := by
      unfold kap; rw [sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_div]
      refine sum_congr rfl fun j _ => ?_
      rw [sq_tri (f := fun u => r i j u ^ 2) ((hr i j).pow 2) (fun u => by rw [he]) ℓ]; ring
    rw [e4, sum_smul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, sum_mul, sum_smul]
    exact sum_congr rfl fun j _ => key i j
  rw [e3, rsm, smul_smul, ← Complex.ofReal_mul, mul_div_assoc]
end word
end EF
