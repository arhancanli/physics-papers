/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Pairs.Hopping
import Dressing.Torus
import Dressing.Kernel

/-!
# The dressing in the form used by the later files, for a block `B : PB κ ω` that binds one pair

`word_ker`, `dress_word`, `few_broken`, `dressing_pb`: `U = exp(λ W)`, `W = ∑_b (y_b - y_b*)`.
-/

open Matrix Finset MeasureTheory GD
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section one
variable {A J : Type} [Fintype A] [LinearOrder A] [Fintype J] {κ : FreeAlgebra ℝ (A × A)} {ω : J → A → ℝ} (B : PB κ ω)

/-- **The word between states of the kernel**: `p D⁰ p = (λ κ / 2) S⁻`. -/
theorem word_ker (ℓ lam : ℝ) : B.p * Dw (kk κ) ℓ lam B.rho (oo ω) * B.p = ((lam * kap ℓ B.rho / 2 : ℝ) : ℂ) • B.Sm :=
  word_ker_gen B.k_p B.p_k B.rho_cont B.rho_neg (fun i j u hu => by have := B.rho_op i j u; rwa [abs_of_nonneg hu] at this) ℓ lam

theorem rho_le' (i j : J) (u : ℝ) : |B.rho i j u| ≤ PB.qq ω ^ 2 := (B.rho_le i j u).trans (mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg B.g_pos.le (abs_nonneg u)))))

variable {Λ : Type} [Fintype Λ] [LinearOrder Λ]
theorem emB_At (x : Λ) (K F : Mat A) (t : ℝ) : (emB x (At K t F) : Mat (Λ ×ₗ A)) = At (emB x K) t (emB x F) := by unfold At; rw [map_mul, map_mul, emB_ee, emB_ee]

theorem emB_Dw (x : Λ) (K : Mat A) {o : J → Mat A} {r : J → J → ℝ → ℝ} (hr : ∀ i j, Continuous (r i j)) (ℓ lam : ℝ) :
    (emB x (Dw K ℓ lam r o) : Mat (Λ ×ₗ A)) = Dw (emB x K) ℓ lam r fun j => emB x (o j) := by
  let E : Mat A →L[ℝ] Mat (Λ ×ₗ A) := ⟨((emB x : Mat A →⋆ₐ[ℂ] Mat (Λ ×ₗ A)).toAlgHom.toLinearMap).restrictScalars ℝ, emB_cont x⟩
  unfold Dw
  rw [map_smul, map_sum]; congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  show E (∫ p in Tri ℓ, r i j (p.1 - p.2) • (At K p.1 (o i) * At K p.2 (o j))) = _
  rw [← E.integral_comp_comm (tri_int (dw_cont K hr (o i) (o j) i j) ℓ)]
  refine setIntegral_congr_fun (tri_meas ℓ) fun p _ => ?_
  show emB x (r i j (p.1 - p.2) • (At K p.1 (o i) * At K p.2 (o j))) = r i j (p.1 - p.2) • (At (emB x K) p.1 (emB x (o i)) * At (emB x K) p.2 (emB x (o j)))
  rw [rsm, rsm, map_smul, map_mul, emB_At, emB_At]

/-- The kernels of the blocks, on the lattice. -/
theorem ker_pb : Ker κ ω B.g (fun x : Λ => (emB x B.p : Mat (Λ ×ₗ A))) where
  loc x := emB_loc x B.Ev_p
  her x := by rw [← emB_H, B.p_H]
  idem x := by rw [← map_mul, B.p_sq]
  nz x h := by
    haveI : Nonempty Λ := ⟨x⟩
    have h1 : B.p = 0 := emB_inj x (by rw [h, map_zero])
    have h2 := B.p_fm
    rw [h1, zero_mulVec] at h2
    have h3 := B.unit_m
    rw [← h2, dotProduct_zero] at h3
    exact zero_ne_one h3
  ker x := by rw [← emB_blk, ← map_mul]; exact (congrArg _ B.k_p).trans (map_zero _)
  gap x ψ := by
    have h1 : (B.g : ℂ) • (1 - B.p) ≤ kk κ := B.gap
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (sub_nonneg.2 h1)
    rw [star_eq_conjTranspose] at hC
    have h2 := ev_sq_nonneg ψ (emB x C : Mat (Λ ×ₗ A))
    rw [← emB_H, ← map_mul, ← hC, map_sub, map_smul, map_sub, map_one, ev_sub, ev_smul, Complex.sub_re, Complex.re_ofReal_mul] at h2
    rw [← emB_blk]
    exact sub_nonneg.1 h2
  odd x j := by
    rw [← emB_orb ω x j, ← map_mul, ← map_mul]; exact (congrArg _ (B.p_odd_p (PB.Od_oo ω j))).trans (map_zero _)
end one

section lattice
variable {A J : Type} [Fintype A] [LinearOrder A] [Fintype J] {κ : FreeAlgebra ℝ (A × A)} {ω : J → A → ℝ} (B : PB κ ω)

theorem gen_pb {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)] (𝒜 : Bnd L → ℝ) :
    Gen (fun x : Blk L => blk (cB x) κ) (fun x => emB x B.p) (Tt ω 𝒜) (fun β => β.1) qt (Cy B) (yb B 𝒜) where
  loc β := yb_loc B 𝒜 β
  Py β := Pb_yb B 𝒜 β
  yP β := yb_Pb B 𝒜 β
  ky β := by have := kB_yb B 𝒜 β; unfold kB kk at this; rw [emB_blk, emB_blk] at this; exact this
  yk β := by have := yb_kB B 𝒜 β; unfold kB kk at this; rw [emB_blk, emB_blk] at this; exact this
  nor β := yb_norm B 𝒜 β

theorem kk_blk {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)] (x : Blk L) : (emB x (kk κ) : Mat (Blk L ×ₗ A)) = blk (cB x) κ := emB_blk x κ

/-- **The word**: the word `D_x` is a word of the block `x`, up to `O(λ²)`. -/
theorem dress_word (d : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) : ∃ lam₁ : ℝ, 0 < lam₁ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₁ →
    ∀ (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] (𝒜 : Bnd L → ℝ) (x : Blk L),
      ‖Dw (HA κ ω (fun _ => lam) 𝒜) ℓ lam B.rho (orb ω x) - emB x (Dw (kk κ) ℓ lam B.rho (oo ω))‖ ≤ C * lam ^ 2 := by
  obtain ⟨τ, κ₁, q₀, q0, hq, hS⟩ := sys_torus d B.herm ω B.g_pos
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |2 * d * (τ * Real.exp (Th κ₁ ℓ))| + 1 := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  refine ⟨1 / M, by positivity, |cOne κ₁ τ (2 * d) ℓ (PB.qq ω ^ 2) q₀ J|, abs_nonneg _, fun lam l0 l1 L _ 𝒜 x => ?_⟩
  have lM : lam * M ≤ 1 := (le_div_iff₀ M0).1 l1
  have S := hS L 𝒜 _ (ker_pb B)
  have L2 : lam * (2 * d * (τ * Real.exp (Th κ₁ ℓ))) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by rw [hM]; linarith [le_abs_self (2 * d * (τ * Real.exp (Th κ₁ ℓ)))]) l0.le).trans lM
  have h1 := Dw_one S (x := x) (ℓ := ℓ) (fun j => orb_od x j) l0.le hℓ.le L2 (sq_nonneg (PB.qq ω)) (fun j => hq _ x j) B.rho_cont fun i j u _ => rho_le' B i j u
  have e : (fun j => (emB x (oo ω j) : Mat (Blk L ×ₗ A))) = orb ω x := funext fun j => emB_orb ω x j
  rw [HA_sys, emB_Dw x _ B.rho_cont, e, kk_blk]
  exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))

theorem sys_herm {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)] (hκ : Herm κ) (𝒜 : Bnd L → ℝ) (lam : ℝ) : (HA κ ω (fun _ => lam) 𝒜).IsHermitian := by
  rw [← Hb_eq]; exact Hb_H hκ ω _ _

/-- **Broken pairs are rare**: broken pairs are rare in every ground state. -/
theorem few_broken [Nonempty A] (d : ℕ) : ∃ lam₂ : ℝ, 0 < lam₂ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₂ → ∀ (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] (𝒜 : Bnd L → ℝ) (E : ℝ)
    (ψ : Finset (Blk L ×ₗ A) → ℂ), XYT.IsLowest (HA κ ω (fun _ => lam) 𝒜) E → HA κ ω (fun _ => lam) 𝒜 *ᵥ ψ = (E : ℂ) • ψ → star ψ ⬝ᵥ ψ = 1 →
    ∀ x : Blk L, (star ψ ⬝ᵥ (emB x (1 - B.p) *ᵥ ψ)).re ≤ C * lam ^ 2 := by
  obtain ⟨τ, κ₁, q₀, q0, hq, hS⟩ := sys_torus d B.herm ω B.g_pos
  refine ⟨1, one_pos, (3 * (2 * d + 1) * τ / B.g) ^ 2, sq_nonneg _, fun lam l0 _ L _ 𝒜 E ψ hE hψ h1 x => ?_⟩
  have S := hS L 𝒜 _ (ker_pb B)
  have hlow := lowest_le (sys_herm (ω := ω) B.herm 𝒜 lam) hE
  rw [HA_sys] at hψ hlow
  have h2 := rare S ((ker_pb B).nz x) l0 hψ hlow
  have h3 : (ev ψ 1).re = 1 := by unfold ev; rw [one_mulVec, h1, Complex.one_re]
  rw [h3, mul_one, mul_pow] at h2
  have e : (emB x (1 - B.p) : Mat (Blk L ×ₗ A)) = 1 - emB x B.p := by rw [map_sub, map_one]
  rw [e]; exact h2

/-- **The dressing**: `U = exp(λ W)`; the remainder is a sum of even local terms, uniformly in the volume and the field. -/
theorem dressing_pb (d : ℕ) : ∃ lam₃ : ℝ, 0 < lam₃ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₃ → ∀ (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] (𝒜 : Bnd L → ℝ),
    ∃ U : Mat (Blk L ×ₗ A), U = NormedSpace.exp ((lam : ℂ) • WW B 𝒜) ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∃ (ι : Type) (_ : Fintype ι) (Z : ι → Finset (Blk L)) (t : ι → Mat (Blk L ×ₗ A)), (∀ i, Loc (Z i) (t i)) ∧ (∀ x, ∑ i, (if x ∈ Z i then (Z i).card * ‖t i‖ else 0) ≤ C) ∧
        Uᴴ * HA κ ω (fun _ => lam) 𝒜 * U = ∑ x, emB x (kk κ) + (lam : ℂ) • ∑ β, Gj B 𝒜 β + ((lam ^ 2 : ℝ) : ℂ) • ∑ β, ∑ β', V2 B 𝒜 β β' + ((lam ^ 3 : ℝ) : ℂ) • ∑ i, t i) ∧
      ∀ (x : Blk L) (X : Mat A), ‖Uᴴ * emB x X * U - emB x X‖ ≤ C * lam * ‖X‖ := by
  obtain ⟨τ, κ₁, q₀, q0, hq, hS⟩ := sys_torus d B.herm ω B.g_pos
  have c0 := Cy_nonneg B
  have D0 : (0 : ℝ) ≤ 2 * d := by positivity
  have N0 : 0 < cN (Cy B) (2 * d) := lt_of_lt_of_le (by norm_num) (cN_pos c0 D0)
  refine ⟨4 / cN (Cy B) (2 * d), by positivity, |cR (Cy B) τ (2 * d)| + 2 * d * (4 * Cy B), by positivity, fun lam l0 l1 L _ 𝒜 => ?_⟩
  have S := hS L 𝒜 _ (ker_pb B)
  have G := gen_pb B 𝒜
  set V : Mat (Blk L ×ₗ A) := Vv (yb B 𝒜) with hV
  have VW : V = -WW B 𝒜 := by rw [hV]; unfold Vv vb WW; rw [← sum_neg_distrib]; exact sum_congr rfl fun β _ => (neg_sub _ _).symm
  have VH : Vᴴ = -V := Vv_H _
  have eU : ee V (-lam) = NormedSpace.exp ((lam : ℂ) • WW B 𝒜) := by unfold ee; rw [VW, Complex.ofReal_neg, neg_smul, smul_neg, neg_neg]
  have eH : (ee V (-lam))ᴴ = ee V lam := by rw [ee_uni VH, neg_neg]
  obtain ⟨R, ⟨t, t1, t2, t3, t4⟩, hR⟩ := dress S G c0 l0 ((le_div_iff₀ N0).1 l1)
  refine ⟨ee V (-lam), eU, ?_, ?_, ⟨Finset (Blk L), inferInstance, fun Z => Z, t, t1, fun x => ?_, ?_⟩, fun x X => ?_⟩
  · rw [eH, ee_add, add_neg_cancel, ee_zero]
  · rw [eH, ee_add, neg_add_cancel, ee_zero]
  · refine le_trans ((sum_le_sum fun Z _ => ?_).trans (t4 x)) ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity)))
    split_ifs
    · rw [mul_comm, one_mul]; exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (norm_nonneg _)
    · exact le_refl _
  · have e1 : (ee V (-lam))ᴴ * HA κ ω (fun _ => lam) 𝒜 * ee V (-lam) = At V lam (∑ x : Blk L, blk (cB x) κ + (lam : ℂ) • ∑ β, Tt ω 𝒜 β) := by rw [eH, HA_sys]; rfl
    have e2 : ((lam ^ 2 / 2 : ℝ) : ℂ) • ad V (∑ β, Tt ω 𝒜 β + ∑ β, GrB (fun x : Blk L => emB x B.p) (Tt ω 𝒜) (fun β => β.1) qt β) = ((lam ^ 2 : ℝ) : ℂ) • ∑ β, ∑ β', V2 B 𝒜 β β' := by
      have e3 : ∑ β, ∑ β', V2 B 𝒜 β β' = (1 / 2 : ℂ) • ad V (∑ β, Tt ω 𝒜 β + ∑ β, GrB (fun x : Blk L => emB x B.p) (Tt ω 𝒜) (fun β => β.1) qt β) := by
        have e4 : ∀ X : Mat (Blk L ×ₗ A), ∑ β', (1 / 2 : ℂ) • (X * (yb B 𝒜 β' - (yb B 𝒜 β')ᴴ) - (yb B 𝒜 β' - (yb B 𝒜 β')ᴴ) * X) = (1 / 2 : ℂ) • ad V X := fun X => by
          rw [← smul_sum, sum_sub_distrib, ← mul_sum, ← sum_mul, VW]; congr 1
          unfold ad WW; rw [neg_mul, mul_neg]; abel
        rw [← sum_add_distrib, ad_sum, smul_sum]
        exact sum_congr rfl fun β _ => e4 _
      rw [e3, smul_smul]; congr 1; push_cast; ring
    have e5 : ∑ x : Blk L, (emB x (kk κ) : Mat (Blk L ×ₗ A)) = ∑ x : Blk L, blk (cB x) κ := sum_congr rfl fun x _ => kk_blk x
    rw [e1, hR, e2, ← t3, e5]; rfl
  · have h1 := At_near S G c0 (emB_locO x X) l0.le
    rw [emB_norm] at h1
    have e1 : (ee V (-lam))ᴴ * emB x X * ee V (-lam) = At V lam (emB x X) := by rw [eH]; rfl
    rw [e1]
    refine h1.trans ?_
    have : 0 ≤ |cR (Cy B) τ (2 * d)| * (lam * ‖X‖) := by positivity
    nlinarith
end lattice
end EF
