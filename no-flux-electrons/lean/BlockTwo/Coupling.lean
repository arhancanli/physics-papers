/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BlockTwo.Block
import BlockTwo.Integrals
import Pairs.Hopping

/-!
# Block (II): the pair is a singlet (`antiT`), so `tri : PB κT ωT`; `J₀ ≥ 33`

`lamT`: a signed renaming of the modes that leaves `k` unchanged multiplies all pair correlations by one number of modulus one (it acts on the kernel by phases).  Applied to the
rotation `c_up → c_dn, c_dn → -c_up` and to `c_up → -c_up` it gives the antisymmetry; the number is fixed by the correlation at time zero.
`res_low`: `∫₀^∞ ⟨v, e^{-uK} w⟩² du ≥ 2a ⟨v, (K + a)⁻¹ w⟩²`, a rational lower bound for `J₀`.
-/

open Matrix Finset GD MeasureTheory Filter Topology
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section res
variable {n : Type} [Fintype n] [DecidableEq n]
/-- `X ↦ Re ⟨v, X z⟩`. -/
def rf (v z : n → ℂ) : Matrix n n ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun X => (star v ⬝ᵥ (X *ᵥ z)).re
    map_add' := fun X Y => by rw [add_mulVec, dotProduct_add, Complex.add_re]
    map_smul' := fun c X => by rw [rsm, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]; rfl }
theorem rf_app (v z : n → ℂ) (X : Matrix n n ℂ) : rf v z X = (star v ⬝ᵥ (X *ᵥ z)).re := rfl
theorem res_low {K : Matrix n n ℂ} (hK : K.IsHermitian) (h0 : 0 ≤ K) {v w z : n → ℂ} {a : ℝ} (ha : 0 < a) (hz : (K + (a : ℂ) • 1) *ᵥ z = w)
    (hf : IntegrableOn (fun u : ℝ => (star v ⬝ᵥ (ee K (-u) *ᵥ w)).re ^ 2) (Set.Ioi 0)) :
    2 * a * (star v ⬝ᵥ z).re ^ 2 ≤ ∫ u in Set.Ioi (0 : ℝ), (star v ⬝ᵥ (ee K (-u) *ᵥ w)).re ^ 2 := by
  set Ka := K + (a : ℂ) • (1 : Matrix n n ℂ) with hKa
  set f : ℝ → ℝ := fun u => (star v ⬝ᵥ (ee K (-u) *ᵥ w)).re with hfd
  set r := (star v ⬝ᵥ z).re with hr
  have hKaH : Ka.IsHermitian := by
    unfold IsHermitian; rw [hKa, conjTranspose_add, conjTranspose_smul, hK.eq, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]
  have hE : (a : ℂ) • (1 : Matrix n n ℂ) ≤ Ka := by have := add_le_add_right h0 ((a : ℂ) • (1 : Matrix n n ℂ)); rwa [add_zero, add_comm] at this
  have e1 : ∀ u : ℝ, ee Ka (-u) = (Real.exp (-a * u) : ℂ) • ee K (-u) := fun u => by
    rw [hKa, ee_addC ((Commute.one_right K).smul_right _), ee_scal, mul_smul_comm, mul_one]; congr 3; ring
  have fc : Continuous f := (rf v w).continuous.comp ((ee_cont K).comp continuous_neg)
  have hd : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt (fun u : ℝ => rf v z (ee Ka (-u))) (-(Real.exp (-a * u) * f u)) u := fun u _ => by
    have hh : HasDerivAt (fun u : ℝ => rf v z (ee Ka (-u))) (rf v z (-(Ka * ee Ka (-u)))) u := (rf v z).hasFDerivAt.comp_hasDerivAt u (ee_deriv Ka u)
    have hc : Ka * ee Ka (-u) = ee Ka (-u) * Ka := ((Commute.refl Ka).smul_right ((-u : ℝ) : ℂ)).exp_right.eq
    have e2 : rf v z (-(Ka * ee Ka (-u))) = -(Real.exp (-a * u) * f u) := by
      rw [map_neg, hc, rf_app, ← mulVec_mulVec, hz, e1, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [← e2]; exact hh
  have hφ : IntegrableOn (fun u : ℝ => Real.exp (-(2 * a) * u)) (Set.Ioi 0) := exp_neg_integrableOn_Ioi 0 (by linarith)
  have hsq : ∀ u : ℝ, Real.exp (-a * u) ^ 2 = Real.exp (-(2 * a) * u) := fun u => by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hi : IntegrableOn (fun u : ℝ => Real.exp (-a * u) * f u) (Set.Ioi 0) := by
    refine (hf.add hφ).mono' ((by fun_prop : Continuous fun u : ℝ => Real.exp (-a * u) * f u).aestronglyMeasurable.restrict) (Eventually.of_forall fun u => ?_)
    show ‖Real.exp (-a * u) * f u‖ ≤ f u ^ 2 + Real.exp (-(2 * a) * u)
    rw [← hsq, Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [sq_nonneg (Real.exp (-a * u) - f u), sq_nonneg (Real.exp (-a * u) + f u), sq_nonneg (f u), sq_nonneg (Real.exp (-a * u))]
  have ht : Tendsto (fun u : ℝ => rf v z (ee Ka (-u))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun u hu => ((rf v z).le_opNorm _).trans (mul_le_mul_of_nonneg_left (exp_low hKaH hu hE) (norm_nonneg _))) ?_
    have h1 : Tendsto (fun u : ℝ => -(u * a)) atTop atBot := tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const ha)
    have := (Real.tendsto_exp_atBot.comp h1).const_mul ‖rf v z‖
    rwa [mul_zero] at this
  have h1 := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi.neg ht
  rw [neg_zero, ee_zero, rf_app, one_mulVec, integral_neg, zero_sub, neg_inj] at h1
  have h2 : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), (f u - 2 * a * r * Real.exp (-a * u)) ^ 2 := integral_nonneg fun u => sq_nonneg _
  have h3 : ∫ u in Set.Ioi (0 : ℝ), (f u - 2 * a * r * Real.exp (-a * u)) ^ 2
      = (∫ u in Set.Ioi (0 : ℝ), f u ^ 2) - 4 * a * r * (∫ u in Set.Ioi (0 : ℝ), Real.exp (-a * u) * f u) + (2 * a * r) ^ 2 * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(2 * a) * u) := by
    have e : (fun u : ℝ => (f u - 2 * a * r * Real.exp (-a * u)) ^ 2) = fun u => f u ^ 2 - 4 * a * r * (Real.exp (-a * u) * f u) + (2 * a * r) ^ 2 * Real.exp (-(2 * a) * u) := funext fun u => by
      rw [← hsq]; ring
    have a2 : ∫ u in Set.Ioi (0 : ℝ), (f u ^ 2 - 4 * a * r * (Real.exp (-a * u) * f u)) = (∫ u in Set.Ioi (0 : ℝ), f u ^ 2) - 4 * a * r * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-a * u) * f u := by
      rw [← integral_const_mul]; exact integral_sub hf (hi.const_mul _)
    have a1 : ∫ u in Set.Ioi (0 : ℝ), (f u ^ 2 - 4 * a * r * (Real.exp (-a * u) * f u) + (2 * a * r) ^ 2 * Real.exp (-(2 * a) * u))
        = (∫ u in Set.Ioi (0 : ℝ), (f u ^ 2 - 4 * a * r * (Real.exp (-a * u) * f u))) + (2 * a * r) ^ 2 * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(2 * a) * u) := by
      rw [← integral_const_mul ((2 * a * r) ^ 2)]; exact integral_add (hf.sub (hi.const_mul _)) (hφ.const_mul _)
    rw [e, a1, a2]
  rw [h3, h1, integral_exp_mul_Ioi (by linarith : -(2 * a) < 0), mul_zero, Real.exp_zero] at h2
  have h4 : (2 * a * r) ^ 2 * (-1 / -(2 * a)) = 2 * a * r ^ 2 := by field_simp
  rw [h4] at h2; linarith
end res

/-! ### Symmetries of a block as unitary matrices -/
section sym
variable {I : Type} [Fintype I] [LinearOrder I]
theorem mat_one {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} (h : ∀ ψ : n → ℂ, M *ᵥ ψ = ψ) : M = 1 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  rw [mulVec_single_one] at this
  rw [show M i j = M.col j i from rfl, this, Pi.single_apply, one_apply]
theorem conj_blk {U : Mat I} (h1 : Uᴴ * U = 1) (h2 : U * Uᴴ = 1) {c' : I → Mat I} (h : ∀ i, U * a i * Uᴴ = c' i) (κ : FreeAlgebra ℝ (I × I)) : U * blk a κ * Uᴴ = blk c' κ := by
  have h6 : ∀ X Y : Mat I, U * (X * Y) * Uᴴ = (U * X * Uᴴ) * (U * Y * Uᴴ) := fun X Y => by
    calc _ = U * X * 1 * Y * Uᴴ := by simp only [mul_one, mul_assoc]
      _ = _ := by rw [← h1]; simp only [mul_assoc]
  have h5 : ∀ i, U * (a i)ᴴ * Uᴴ = (c' i)ᴴ := fun i => by
    rw [← h i, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
  induction κ using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, h2]
  | grade1 p => unfold blk; rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, h6, h5, h]
  | mul X Y hX hY => rw [map_mul, map_mul, h6, hX, hY]
  | add X Y hX hY => rw [map_add, map_add, mul_add, add_mul, hX, hY]
theorem Nd_sum : (Nd : Mat I) = ∑ α, (a α)ᴴ * a α := by
  simp only [num_diag]
  ext S T; rw [Matrix.sum_apply]; unfold Nd; simp only [diagonal_apply]
  by_cases hST : S = T
  · subst hST; simp
  · simp [hST]
/-- Vectors with energy zero are in the range of the projection below the gap. -/
theorem ker_mem_gen {n : Type} [Fintype n] [DecidableEq n] {K p : Matrix n n ℂ} {g : ℝ} (hg : 0 < g) (hp : pᴴ = p) (hpp : p * p = p) (hgap : (g : ℂ) • (1 - p) ≤ K) {v : n → ℂ}
    (h : K *ᵥ v = 0) : p *ᵥ v = v := by
  have hqH : (1 - p)ᴴ = 1 - p := by rw [conjTranspose_sub, conjTranspose_one, hp]
  have hqq : (1 - p) * (1 - p) = 1 - p := by rw [sub_mul, one_mul, mul_sub, mul_one, hpp, sub_self, sub_zero]
  have h1 : ((g : ℂ) • (1 - p)).PosSemidef := by
    have h0 : (1 - p).PosSemidef := by
      have := posSemidef_conjTranspose_mul_self (1 - p); rwa [hqH, hqq] at this
    exact h0.smul (Complex.zero_le_real.2 hg.le)
  have h2 := (Matrix.le_iff.1 hgap).dotProduct_mulVec_nonneg v
  rw [sub_mulVec, h, zero_sub, dotProduct_neg] at h2
  have h4 : star v ⬝ᵥ (((g : ℂ) • (1 - p)) *ᵥ v) = 0 := le_antisymm (neg_nonneg.1 h2) (h1.dotProduct_mulVec_nonneg v)
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h4
  have h5 := (mul_eq_zero.1 h4).resolve_left (by exact_mod_cast hg.ne')
  rw [← hqq, ← mulVec_mulVec, dot_H, hqH] at h5
  have h6 := dotProduct_star_self_eq_zero.1 h5
  rw [sub_mulVec, one_mulVec] at h6
  exact (sub_eq_zero.1 h6).symm
end sym

/-! ### Block (II) -/
theorem gmm : star v2e ⬝ᵥ v2e = 1 := unit_g norm_fm
theorem gpp : star v4e ⬝ᵥ v4e = 1 := unit_g norm_fp
theorem gm_num (S : Finset Orb3) (h : v2e S ≠ 0) : S.card = 2 := num_fm S fun e => h (by show (nT : ℂ) * ((fmz (csN S) : ℚ) : ℂ) = 0; rw [e]; simp)
theorem gp_num (S : Finset Orb3) (h : v4e S ≠ 0) : S.card = 4 := num_fp S fun e => h (by show (nT : ℂ) * ((fpz (csN S) : ℚ) : ℂ) = 0; rw [e]; simp)
theorem gmp : star v2e ⬝ᵥ v4e = 0 := by have := num_zero (Num.one (I := Orb3)) gm_num gp_num (by norm_num); rwa [one_mulVec] at this
theorem gpm : star v4e ⬝ᵥ v2e = 0 := by have := num_zero (Num.one (I := Orb3)) gp_num gm_num (by norm_num); rwa [one_mulVec] at this
theorem k_gm : kk κT *ᵥ v2e = 0 := ker_g K_fm
theorem k_gp : kk κT *ᵥ v4e = 0 := ker_g K_fp
theorem kT_H : (kk κT)ᴴ = kk κT := κT_herm _ _ car_a

/-- Pair correlations of block (II). -/
def Wc (X Y : Mat Orb3) (u : ℝ) : ℂ := star v2e ⬝ᵥ ((X * ee (kk κT) (-u) * Y) *ᵥ v4e)
/-- **A signed renaming of the modes that leaves `k` unchanged acts on the kernel by phases.** -/
theorem lamT {φ : Orb3 → Orb3} {e : Orb3 → ℝ} (hφ : ∀ α, φ (φ α) = α) (he : ∀ α, e α * e α = 1) (hκ : blk (fun α => (e α : ℂ) • a (φ α)) κT = blk a κT) :
    ∃ lam : ℂ, ∀ {X Y X' Y' : Mat Orb3}, (∃ x y : Orb3 → ℝ, X = ∑ α, (x α : ℂ) • a α ∧ X' = ∑ α, (x α : ℂ) • ((e α : ℂ) • a (φ α)) ∧ Y = ∑ α, (y α : ℂ) • a α ∧ Y' = ∑ α, (y α : ℂ) • ((e α : ℂ) • a (φ α))) →
      ∀ u, Wc X Y u = lam * Wc X' Y' u ∧ (∀ f, f = v2e ∨ f = v4e → star f ⬝ᵥ ((Xᴴ * ee (kk κT) (-u) * Y) *ᵥ f) = star f ⬝ᵥ ((X'ᴴ * ee (kk κT) (-u) * Y') *ᵥ f)) := by
  let O : Matrix Orb3 Orb3 ℝ := Matrix.of fun α β => if β = φ α then e α else 0
  have hO : O * Oᵀ = 1 := by
    ext α β
    rw [mul_apply, sum_eq_single (φ α)]
    · by_cases h : α = β
      · subst h; simp [O, he]
      · have h1 : φ α ≠ φ β := fun e' => h (by rw [← hφ α, e', hφ])
        simp [O, h, h1]
    · intro γ _ hγ; simp [O, hγ]
    · intro h; exact absurd (mem_univ _) h
  have hOa : ∀ α, ∑ β, (O α β : ℂ) • (a β : Mat Orb3) = (e α : ℂ) • a (φ α) := fun α => by
    rw [sum_eq_single (φ α)]
    · simp [O]
    · intro β _ hβ; simp [O, hβ]
    · intro h; exact absurd (mem_univ _) h
  obtain ⟨U, u1, u2, u3⟩ := car_unitary hO
  have h1 : Uᴴ * U = 1 := mat_one fun ψ => by rw [← mulVec_mulVec]; exact u1 ψ
  have h2 : U * Uᴴ = 1 := mat_one fun ψ => by rw [← mulVec_mulVec]; exact u2 ψ
  have h3 : ∀ α, U * a α * Uᴴ = (e α : ℂ) • a (φ α) := fun α => by rw [u3 α, hOa, mul_assoc, h2, mul_one]
  have hk : U * kk κT = kk κT * U := by
    have h8 := conj_blk h1 h2 h3 κT
    rw [hκ] at h8
    calc U * kk κT = U * blk a κT * Uᴴ * U := by rw [mul_assoc _ Uᴴ U, h1, mul_one]; rfl
      _ = _ := by rw [h8]; rfl
  have hconj : ∀ X Y : Mat Orb3, U * (X * Y) * Uᴴ = (U * X * Uᴴ) * (U * Y * Uᴴ) := fun X Y => by
    calc _ = U * X * 1 * Y * Uᴴ := by simp only [mul_one, mul_assoc]
      _ = _ := by rw [← h1]; simp only [mul_assoc]
  have hN : U * Nd = Nd * U := by
    have h4 : U * Nd * Uᴴ = Nd := by
      rw [Nd_sum, mul_sum, sum_mul]
      have h5 : ∀ α, U * ((a α)ᴴ * a α) * Uᴴ = (a (φ α))ᴴ * a (φ α) := fun α => by
        have h6 : U * (a α)ᴴ * Uᴴ = (e α : ℂ) • (a (φ α))ᴴ := by
          have := congrArg conjTranspose (h3 α)
          rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal] at this
          rw [mul_assoc]; exact this
        rw [hconj, h6, h3, smul_mul_smul_comm, ← Complex.ofReal_mul, he, Complex.ofReal_one, one_smul]
      rw [sum_congr rfl fun α _ => h5 α]
      exact Equiv.sum_comp (⟨φ, φ, hφ, hφ⟩ : Orb3 ≃ Orb3) fun α => (a α : Mat Orb3)ᴴ * a α
    calc U * Nd = U * Nd * Uᴴ * U := by rw [mul_assoc _ Uᴴ U, h1, mul_one]
      _ = _ := by rw [h4]
  -- the action on the kernel
  have p_H : (kb v2e v2e + kb v4e v4e)ᴴ = kb v2e v2e + kb v4e v4e := by rw [conjTranspose_add, kb_H, kb_H]
  have p_sq : (kb v2e v2e + kb v4e v4e) * (kb v2e v2e + kb v4e v4e) = kb v2e v2e + kb v4e v4e := by
    rw [add_mul, mul_add, mul_add, kb_kb, kb_kb, kb_kb, kb_kb, gmm, gpp, gmp, gpm]; simp
  have hker : ∀ {f : Finset Orb3 → ℂ}, kk κT *ᵥ f = 0 → U *ᵥ f = (star v2e ⬝ᵥ (U *ᵥ f)) • v2e + (star v4e ⬝ᵥ (U *ᵥ f)) • v4e := fun {f} hf => by
    have h4 := ker_mem_gen (by norm_num : (0 : ℝ) < 1 / 28) p_H p_sq gapT (v := U *ᵥ f) (by rw [mulVec_mulVec, ← hk, ← mulVec_mulVec, hf, mulVec_zero])
    rw [add_mulVec, kb_vec, kb_vec] at h4; exact h4.symm
  have hU0 : Num 0 U := by unfold Num; rw [Complex.ofReal_zero, zero_smul, add_zero]; exact hN.symm
  have x1 := hker k_gm; have x2 := hker k_gp
  rw [num_zero hU0 gp_num gm_num (by norm_num), zero_smul, add_zero] at x1
  rw [num_zero hU0 gm_num gp_num (by norm_num), zero_smul, zero_add] at x2
  set z := star v2e ⬝ᵥ (U *ᵥ v2e); set w := star v4e ⬝ᵥ (U *ᵥ v4e)
  have unitU : ∀ {f : Finset Orb3 → ℂ}, star f ⬝ᵥ f = 1 → star (U *ᵥ f) ⬝ᵥ (U *ᵥ f) = 1 := fun {f} hf => by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, h1, vecMul_one, hf]
  have hz : conj z * z = 1 := by
    have := unitU gmm; rw [x1, star_smul, smul_dotProduct, dotProduct_smul, gmm, smul_eq_mul, smul_eq_mul, mul_one] at this; exact this
  have hw : conj w * w = 1 := by
    have := unitU gpp; rw [x2, star_smul, smul_dotProduct, dotProduct_smul, gpp, smul_eq_mul, smul_eq_mul, mul_one] at this; exact this
  have hE : ∀ t, U * ee (kk κT) t * Uᴴ = ee (kk κT) t := fun t => by
    have hc : Commute U (ee (kk κT) t) := (Commute.smul_right (show Commute U (kk κT) from hk) (t : ℂ)).exp_right
    rw [hc.eq, mul_assoc, h2, mul_one]
  have move : ∀ (f f' : Finset Orb3 → ℂ) (M : Mat Orb3), star f ⬝ᵥ (M *ᵥ f') = star (U *ᵥ f) ⬝ᵥ ((U * M * Uᴴ) *ᵥ (U *ᵥ f')) := fun f f' M => by
    have e1 : (U * M * Uᴴ) *ᵥ (U *ᵥ f') = U *ᵥ (M *ᵥ f') := by rw [mulVec_mulVec, mul_assoc _ Uᴴ U, h1, mul_one, ← mulVec_mulVec]
    rw [e1, dot_H U, mulVec_mulVec, h1, one_mulVec]
  refine ⟨conj z * w, fun {X Y X' Y'} hXY u => ?_⟩
  obtain ⟨x, y, eX, eX', eY, eY'⟩ := hXY
  have hX : U * X * Uᴴ = X' := by
    rw [eX, eX', mul_sum, sum_mul]; exact sum_congr rfl fun α _ => by rw [mul_smul_comm, smul_mul_assoc, h3]
  have hY : U * Y * Uᴴ = Y' := by
    rw [eY, eY', mul_sum, sum_mul]; exact sum_congr rfl fun α _ => by rw [mul_smul_comm, smul_mul_assoc, h3]
  have hXH : U * Xᴴ * Uᴴ = X'ᴴ := by rw [← hX, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
  constructor
  · unfold Wc
    rw [move, hconj, hconj, hX, hY, hE, x1, x2, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc] <;> rfl
  · rintro f (rfl | rfl)
    · rw [move, hconj, hconj, hXH, hY, hE, x1, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, RCLike.star_def, hz, one_mul]
    · rw [move, hconj, hconj, hXH, hY, hE, x2, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, RCLike.star_def, hw, one_mul]

/-- Sums over the modes. -/
theorem sum_orb {M : Type} [AddCommMonoid M] (F : Orb3 → M) : ∑ α, F α = ∑ i, ∑ s, F (oT i s) := by
  rw [← Equiv.sum_comp (toLex : Fin 3 × Bool ≃ Orb3) F]; exact Fintype.sum_prod_type (fun x : Fin 3 × Bool => F (toLex x))
/-- The rotation `c_up → c_dn`, `c_dn → - c_up`. -/
def φr (α : Orb3) : Orb3 := toLex ((ofLex α).1, !(ofLex α).2)
def er (α : Orb3) : ℝ := if (ofLex α).2 = true then 1 else -1
/-- The reflection `c_up → - c_up`. -/
def esg (α : Orb3) : ℝ := if (ofLex α).2 = true then -1 else 1
theorem rot_κ : blk (fun α => (er α : ℂ) • a (φr α)) κT = (blk a κT : Mat Orb3) := by
  have h0 : ∀ i j s, ((fun α => (er α : ℂ) • (a (φr α) : Mat Orb3)) (oT i s))ᴴ * (fun α => (er α : ℂ) • (a (φr α) : Mat Orb3)) (oT j s) = (a (oT i (!s)))ᴴ * a (oT j (!s)) := fun i j s => by
    show ((er (oT i s) : ℂ) • (a (oT i (!s)) : Mat Orb3))ᴴ * ((er (oT j s) : ℂ) • a (oT j (!s))) = _
    have : er (oT i s) * er (oT j s) = 1 := by unfold er oT; cases s <;> simp
    rw [conjTranspose_smul, smul_mul_smul_comm, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, this, Complex.ofReal_one, one_smul]
  rw [blk_κT, blk_κT]
  simp only [h0, Fintype.sum_bool, Bool.not_true, Bool.not_false]
  have hc : ∑ i : Fin 3, ((a (oT i false))ᴴ * a (oT i false) - (1 / 2 : ℝ) • (1 : Mat Orb3)) * ((a (oT i true))ᴴ * a (oT i true) - (1 / 2 : ℝ) • 1)
      = ∑ i : Fin 3, ((a (oT i true))ᴴ * a (oT i true) - (1 / 2 : ℝ) • (1 : Mat Orb3)) * ((a (oT i false))ᴴ * a (oT i false) - (1 / 2 : ℝ) • 1) := sum_congr rfl fun i _ =>
    (((num_commT car_a (oT_ne (i := i) (j := i) (s := false) (s' := true) (by simp))).sub_right ((Commute.one_right _).smul_right _)).sub_left ((Commute.one_left _).smul_left _)).eq
  have c1 : ∀ X Y : Mat Orb3, X + Y = Y + X := add_comm
  rw [hc, c1 ((a (oT 0 false))ᴴ * a (oT 1 false) + (a (oT 1 false))ᴴ * a (oT 0 false)), c1 ((a (oT 0 false))ᴴ * a (oT 2 false) + (a (oT 2 false))ᴴ * a (oT 0 false))]
theorem ref_κ : blk (fun α => (esg α : ℂ) • a α) κT = (blk a κT : Mat Orb3) := by
  have h0 : ∀ i j s, ((fun α => (esg α : ℂ) • (a α : Mat Orb3)) (oT i s))ᴴ * (fun α => (esg α : ℂ) • (a α : Mat Orb3)) (oT j s) = (a (oT i s))ᴴ * a (oT j s) := fun i j s => by
    show ((esg (oT i s) : ℂ) • (a (oT i s) : Mat Orb3))ᴴ * ((esg (oT j s) : ℂ) • a (oT j s)) = _
    have : esg (oT i s) * esg (oT j s) = 1 := by unfold esg oT; cases s <;> simp
    rw [conjTranspose_smul, smul_mul_smul_comm, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, this, Complex.ofReal_one, one_smul]
  rw [blk_κT, blk_κT]; simp only [h0]
theorem oo_ref (s : Bool) : ∑ α, (ωT s α : ℂ) • ((esg α : ℂ) • (a α : Mat Orb3)) = ((if s = true then -1 else 1 : ℝ) : ℂ) • oo ωT s := by
  unfold oo; rw [smul_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 2
  unfold ωT esg; obtain ⟨i, s'⟩ := α
  show (if s' = s then _ else (0 : ℝ)) * (if s' = true then (-1 : ℝ) else 1) = _ * if s' = s then _ else (0 : ℝ)
  by_cases h : s' = s
  · subst h; rw [if_pos rfl, mul_comm]
  · rw [if_neg h, zero_mul, mul_zero]
theorem oo_rot (s : Bool) : ∑ α, (ωT s α : ℂ) • ((er α : ℂ) • (a (φr α) : Mat Orb3)) = ((if s = true then 1 else -1 : ℝ) : ℂ) • oo ωT (!s) := by
  unfold oo; rw [sum_orb, sum_orb, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h1 : ∀ s' : Bool, φr (oT i s') = oT i (!s') := fun s' => rfl
  simp only [Fintype.sum_bool, h1, Bool.not_true, Bool.not_false]
  have h2 : ∀ s s' : Bool, ωT s (oT i s') = if s' = s then (if i = 0 then 2 else 1) else 0 := fun s s' => rfl
  have h3 : ∀ s', er (oT i s') = if s' = true then 1 else -1 := fun s' => rfl
  simp only [h2, h3]
  by_cases hi : i = 0 <;> cases s <;> simp [hi]

/-- The action of the contact orbital in the code. -/
def oz (s : Bool) (f : ℕ → ℚ) (i : ℕ) : ℚ := 2 * az (ps (oT 0 s)) f i + az (ps (oT 1 s)) f i + az (ps (oT 2 s)) f i
theorem oo_Ve (s : Bool) (f : ℕ → ℚ) : oo ωT s *ᵥ Ve f = Ve (oz s f) := by
  unfold oo; rw [sum_mulVec, sum_orb, Fin.sum_univ_three]
  simp only [Fintype.sum_bool, smul_mulVec, a_Ve]
  have h2 : ∀ (i : Fin 3) (s' : Bool), ωT s (oT i s') = if s' = s then (if i = 0 then 2 else 1) else 0 := fun i s' => rfl
  simp only [h2]
  funext S
  cases s <;> simp [Ve, oz]
theorem k_Ve (f : ℕ → ℚ) : kk κT *ᵥ Ve f = (1 / 224 : ℂ) • Ve fun i => ∑ j : Fin 64, (Kz i j.val : ℚ) * f j.val := by
  funext S; obtain ⟨i, rfl⟩ := eS.surjective S
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]; rw [sum_eS]
  simp only [k_code, Ve_eS]; push_cast; rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring
theorem W0_num : ∑ i : Fin 64, fmz i.val * oz true (oz false fpz) i.val = 17200 := by decide +kernel
theorem W0 : Wc (oo ωT true) (oo ωT false) 0 = 17200 / 6360 := by
  unfold Wc v2e v4e
  rw [neg_zero, ee_zero, mul_one, ← mulVec_mulVec, mulVec_smul, mulVec_smul, oo_Ve, oo_Ve, star_smul, smul_dotProduct, dotProduct_smul, Ve_dot, W0_num, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    RCLike.star_def, Complex.conj_ofReal, nT_sq]; push_cast; norm_num
theorem Wc_smul (x y : ℝ) (X Y : Mat Orb3) (u : ℝ) : Wc ((x : ℂ) • X) ((y : ℂ) • Y) u = ((x * y : ℝ) : ℂ) * Wc X Y u := by
  unfold Wc; rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.ofReal_mul]
/-- **The pair is a singlet**: the correlation is antisymmetric in the spins, at every time. -/
theorem antiT (i j : Bool) (u : ℝ) : Wc (oo ωT j) (oo ωT i) u = -Wc (oo ωT i) (oo ωT j) u := by
  obtain ⟨l1, h1⟩ := lamT (φ := φr) (e := er) (fun α => by unfold φr; simp) (fun α => by unfold er; split_ifs <;> norm_num) rot_κ
  obtain ⟨l2, h2⟩ := lamT (φ := id) (e := esg) (fun α => rfl) (fun α => by unfold esg; split_ifs <;> norm_num) ref_κ
  have hr : ∀ i j : Bool, ∀ u, Wc (oo ωT i) (oo ωT j) u = l1 * Wc (((if i = true then 1 else -1 : ℝ) : ℂ) • oo ωT (!i)) (((if j = true then 1 else -1 : ℝ) : ℂ) • oo ωT (!j)) u := fun i j u =>
    (h1 ⟨ωT i, ωT j, rfl, (oo_rot i).symm, rfl, (oo_rot j).symm⟩ u).1
  have hs : ∀ i j : Bool, ∀ u, Wc (oo ωT i) (oo ωT j) u = l2 * Wc (((if i = true then -1 else 1 : ℝ) : ℂ) • oo ωT i) (((if j = true then -1 else 1 : ℝ) : ℂ) • oo ωT j) u := fun i j u =>
    (h2 ⟨ωT i, ωT j, rfl, (oo_ref i).symm, rfl, (oo_ref j).symm⟩ u).1
  simp only [Wc_smul] at hr hs
  have a0 : Wc (oo ωT false) (oo ωT true) 0 = -Wc (oo ωT true) (oo ωT false) 0 := by
    have hc : ∀ s s' : Bool, (oo ωT s * oo ωT s' : Mat Orb3) = -(oo ωT s' * oo ωT s) := fun s s' => by
      unfold oo; rw [sum_mul_sum, sum_mul_sum, sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun α _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun β _ => by rw [smul_mul_smul_comm, smul_mul_smul_comm, a_a, smul_neg, mul_comm]
    unfold Wc; rw [neg_zero, ee_zero, mul_one, mul_one, hc, neg_mulVec, dotProduct_neg]
  have n0 : Wc (oo ωT true) (oo ωT false) 0 ≠ 0 := by rw [W0]; norm_num
  have v1 : l1 = 1 := by
    have := hr true false 0
    simp only [Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false, a0] at this
    have h3 : (l1 - 1) * Wc (oo ωT true) (oo ωT false) 0 = 0 := by push_cast at this; linear_combination -this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right n0)
  have v2 : l2 = -1 := by
    have := hs true false 0
    simp only [if_true, Bool.false_eq_true, if_false] at this
    have h3 : (l2 + 1) * Wc (oo ωT true) (oo ωT false) 0 = 0 := by push_cast at this; linear_combination this
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 h3).resolve_right n0)
  have d0 : ∀ s : Bool, Wc (oo ωT s) (oo ωT s) u = 0 := fun s => by
    have := hs s s u; rw [v2] at this
    have h4 : ((if s = true then -1 else 1 : ℝ) * (if s = true then -1 else 1)) = 1 := by cases s <;> norm_num
    rw [h4] at this; push_cast at this
    have h5 : (2 : ℂ) * Wc (oo ωT s) (oo ωT s) u = 0 := by linear_combination this
    exact (mul_eq_zero.1 h5).resolve_left two_ne_zero
  have tf := hr true false u
  rw [v1] at tf
  simp only [Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false] at tf
  push_cast at tf
  cases i <;> cases j
  · rw [d0, neg_zero]
  · linear_combination tf
  · linear_combination tf
  · rw [d0, neg_zero]

/-- **Block (II) of the paper satisfies (P1) and (P2)**: three orbitals with attraction `U = 1`, hopping of single electrons with `t = 31/224`. -/
def tri : PB κT ωT where
  R := RT3
  herm := κT_herm
  orth := RT3_orth
  ph := κT_ph
  fix := ωT_fix
  fm := v2e
  fp := v4e
  n₀ := 2
  n₀_even := even_two
  num_m := gm_num
  num_p := gp_num
  real_m S := by unfold v2e Ve; simp [Pi.smul_apply]
  real_p S := by unfold v4e Ve; simp [Pi.smul_apply]
  unit_m := gmm
  unit_p := gpp
  ker_m := k_gm
  ker_p := k_gp
  g := 1 / 28
  g_pos := by norm_num
  gap := gapT
  anti i j u _ := antiT i j u

/-! ### A lower bound for `J₀` -/
def zT : List ℚ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2325091 / 16656052, 0, 0, 1112 / 6727, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -10032 / 134323, 0, 0, 0, 0, 0, 0, 0, 0, 3370947 / 16656052, 0, 0, -4824 / 134323, 0, 0, 24 / 217, 0, 0, 2513013 / 16656052, 0, 0, 0, 0, 0, 2528 / 6727, 0, 0, 0, 0, 0, 6944069 / 16656052, 0, 0, 0, 0, 0, 0, 0]
def z3v (i : ℕ) : ℚ := zT.getD i 0
/-- `(224 k + 112) z = a_dn f₊`, exactly. -/
theorem zz_eq : ∀ i : Fin 64, ∑ j : Fin 64, (Kz i.val j.val : ℚ) * z3v j.val + 112 * z3v i.val = oz false fpz i.val := by decide +kernel
theorem zz_val : ∑ i : Fin 64, fmz i.val * oz true z3v i.val = (340773498 / 4164013) := by decide +kernel
theorem kT_nonneg : 0 ≤ kk κT := by
  have hp : ((kb v2e v2e + kb v4e v4e : Mat Orb3))ᴴ = kb v2e v2e + kb v4e v4e := by rw [conjTranspose_add, kb_H, kb_H]
  have h1 := (Matrix.le_iff.1 gapT)
  have h2 : (((1 / 28 : ℝ) : ℂ) • (1 - (kb v2e v2e + kb v4e v4e : Mat Orb3))).PosSemidef := by
    have h0 : (1 - (kb v2e v2e + kb v4e v4e : Mat Orb3)).PosSemidef := by
      have := posSemidef_conjTranspose_mul_self (1 - tri.p); rwa [tri.q_H, tri.q_sq] at this
    exact h0.smul (Complex.zero_le_real.2 (by norm_num))
  have := h1.add h2; rw [sub_add_cancel] at this
  exact Matrix.nonneg_iff_posSemidef.2 this
/-- `J₀` of two spins from one component. -/
theorem J0_ge {A : Type} [Fintype A] [LinearOrder A] {κ : FreeAlgebra ℝ (A × A)} {ω : Bool → A → ℝ} (B : PB κ ω) : 4 * ∫ u in Set.Ioi (0 : ℝ), B.rho true false u ^ 2 ≤ B.J0 := by
  unfold PB.J0
  simp only [Fintype.sum_bool]
  have e4 : ∫ u in Set.Ioi (0 : ℝ), B.rho false true u ^ 2 = ∫ u in Set.Ioi (0 : ℝ), B.rho true false u ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ => by show B.rho false true u ^ 2 = B.rho true false u ^ 2; rw [B.rho_anti true false u, neg_sq]
  have n1 : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), B.rho true true u ^ 2 := integral_nonneg fun u => sq_nonneg _
  have n2 : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), B.rho false false u ^ 2 := integral_nonneg fun u => sq_nonneg _
  rw [e4]; linarith
theorem rho_tf (u : ℝ) : tri.rho true false u = (star ((oo ωT true)ᴴ *ᵥ v2e) ⬝ᵥ (ee (kk κT) (-|u|) *ᵥ (oo ωT false *ᵥ v4e))).re := by
  show (star v2e ⬝ᵥ ((oo ωT true * ee (kk κT) (-|u|) * oo ωT false) *ᵥ v4e)).re = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, dot_H]
theorem hz_eq : (kk κT + ((1 / 2 : ℝ) : ℂ) • 1) *ᵥ ((224 * nT : ℂ) • Ve z3v) = oo ωT false *ᵥ v4e := by
  have h1 : (kk κT + ((1 / 2 : ℝ) : ℂ) • 1) *ᵥ Ve z3v = (1 / 224 : ℂ) • Ve (oz false fpz) := by
    rw [add_mulVec, k_Ve, smul_mulVec, one_mulVec]
    funext S; obtain ⟨i, rfl⟩ := eS.surjective S
    simp only [Pi.add_apply, Pi.smul_apply, Ve_eS, smul_eq_mul]
    have := congrArg (fun q : ℚ => (q : ℂ)) (zz_eq i)
    push_cast at this ⊢
    linear_combination (1 / 224 : ℂ) * this
  rw [mulVec_smul, h1, smul_smul]; unfold v4e; rw [mulVec_smul, oo_Ve]; congr 1; ring
set_option maxHeartbeats 1000000 in
theorem low_int : ((340773498 / 4164013) * 224 / 6360 : ℝ) ^ 2 ≤ ∫ u in Set.Ioi (0 : ℝ), tri.rho true false u ^ 2 := by
  have hi := tri.rho_sqi true false
  have hi' : IntegrableOn (fun u : ℝ => (star ((oo ωT true)ᴴ *ᵥ v2e) ⬝ᵥ (ee (kk κT) (-u) *ᵥ (oo ωT false *ᵥ v4e))).re ^ 2) (Set.Ioi 0) :=
    hi.congr_fun (fun u hu => by show tri.rho true false u ^ 2 = _; rw [rho_tf, abs_of_pos hu]) measurableSet_Ioi
  have h1 := res_low kT_H kT_nonneg (by norm_num : (0 : ℝ) < 1 / 2) hz_eq hi'
  have e2 : (star ((oo ωT true)ᴴ *ᵥ v2e) ⬝ᵥ ((224 * nT : ℂ) • Ve z3v)).re = (340773498 / 4164013) * 224 / 6360 := by
    rw [← dot_H, mulVec_smul, oo_Ve]; unfold v2e
    rw [star_smul, smul_dotProduct, dotProduct_smul, Ve_dot, zz_val, smul_eq_mul, smul_eq_mul, ← mul_assoc, RCLike.star_def, Complex.conj_ofReal]
    have : (nT : ℂ) * (224 * nT) * (((340773498 / 4164013) : ℚ) : ℂ) = (((340773498 / 4164013) * 224 / 6360 : ℝ) : ℂ) := by push_cast; linear_combination (224 * ((340773498 / 4164013) : ℂ)) * nT_sq
    rw [this, Complex.ofReal_re]
  rw [e2] at h1
  have e3 : ∫ u in Set.Ioi (0 : ℝ), (star ((oo ωT true)ᴴ *ᵥ v2e) ⬝ᵥ (ee (kk κT) (-u) *ᵥ (oo ωT false *ᵥ v4e))).re ^ 2 = ∫ u in Set.Ioi (0 : ℝ), tri.rho true false u ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu => by show _ = tri.rho true false u ^ 2; rw [rho_tf, abs_of_pos hu]
  rw [e3] at h1
  linarith
theorem tri_low : 4 * ((340773498 / 4164013) * 224 / 6360 : ℝ) ^ 2 ≤ tri.J0 := by have h1 := low_int; have h2 := J0_ge tri; linarith
/-- `J₀ ≥ 33` (in units of `1/U`). -/
theorem tri_J0 : 33 ≤ tri.J0 := le_trans (by norm_num) tri_low
end EF

#print axioms EF.tri
#print axioms EF.tri_J0
