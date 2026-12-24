/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.CutSum

/-!
# Gaussian domination with sources, for every block operator: the finite-dimensional form

`SS κ d = Tr [ exp (∑_b Sk_b (d b)) ∏_x κ_x ]`, `d b = (u_b, h_b)`.
* `master`: `SS` as a sum over the sets of places at a cut;
* `refl_src`: `|SS(d)|² ≤ exp (Ω ∑_{b on the cut} |h_b|²) |SS(d_l)| |SS(d_r)|`, `Ω = ∑_{kl} w_kl² / (g_k g_l)`;
* `source_domination`: `|SS(d)| ≤ exp (Ω/2 ∑_b |h_b|²) |SS(1,0)|` for all phases `u_b` and ALL complex sources `h_b`.
-/

open Matrix Finset
open scoped ComplexConjugate

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section collapse
variable {B U : Type} [Fintype B] [Fintype U]
open Classical in
theorem collapse {E : Type} [AddCommMonoid E] (f : B × U × Bool → B × U × Bool → E) :
    ∑ j, ∑ j', (if j.1 = j'.1 ∧ j.2.2 = j'.2.2 then f j j' else 0) = ∑ i, ∑ τ, ∑ k, ∑ l, f (i, k, τ) (i, l, τ) := by
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => sum_congr rfl fun k _ => ?_
  rw [sum_eq_single i]
  · refine sum_congr rfl fun l _ => ?_
    rw [sum_eq_single τ]
    · rw [ite_eq_left ⟨rfl, rfl⟩]
    · intro τ' _ h; rw [ite_eq_right fun h' => h h'.2.symm]
    · intro h; exact absurd (mem_univ _) h
  · intro i' _ h; exact sum_eq_zero fun l _ => sum_eq_zero fun τ' _ => by rw [ite_eq_right fun h' => h h'.1.symm]
  · intro h; exact absurd (mem_univ _) h
end collapse

section src
variable {Λ Λ' A U B 𝒰 : Type} [Fintype Λ] [LinearOrder Λ] [Fintype Λ'] [LinearOrder Λ'] [Fintype A] [LinearOrder A] [Fintype U] [Fintype B]
  [Fintype 𝒰] [LinearOrder 𝒰] {m : U → Bool → A} (g : U → ℝ) (w : U → U → ℝ) {p q' : B → Λ} {s : B → ℝ} (K : Cut p q' s) (xl yl : B → Λ')
  (ε : 𝒰 ≃ B × U × Bool)

open Classical in
/-- The source at the cut as an antisymmetric matrix between the places. -/
def Vk (k1 : B → Bool → ℂ) : Matrix 𝒰 𝒰 ℂ :=
  Matrix.of fun u v => if (ε u).1 = (ε v).1 ∧ (ε u).2.2 = (ε v).2.2 then k1 (ε u).1 (ε u).2.2 * (w (ε u).2.1 (ε v).2.1 : ℂ) else 0

omit [Fintype U] [Fintype B] [Fintype 𝒰] [LinearOrder 𝒰] in
theorem Vk_anti (hw : ∀ k l, w l k = -w k l) (k1 : B → Bool → ℂ) : (Vk w ε k1)ᵀ = -Vk w ε k1 := by
  ext u v
  rw [transpose_apply, Matrix.neg_apply]
  unfold Vk
  simp only [of_apply]
  by_cases h : (ε u).1 = (ε v).1 ∧ (ε u).2.2 = (ε v).2.2
  · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.symm⟩, ← h.1, ← h.2, hw]; push_cast; ring
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.1.symm, h'.2.symm⟩, neg_zero]

variable (hm : ∀ k l, m k false ≠ m l true)
include hm in
theorem pa_Vk (k1 : B → Bool → ℂ) : pa (fun u => Bq K xl m (ε u)) (Vk w ε k1)
    = ∑ i, (if K.C.side i = 0 then k1 i false • Dm m w (xl i) - k1 i true • Dp m w (xl i) else 0) := by
  classical
  unfold pa
  have h1 : ∑ u, ∑ v, Vk w ε k1 u v • (Bq K xl m (ε v) * Bq K xl m (ε u))
      = ∑ j, ∑ j' : B × U × Bool, (if j.1 = j'.1 ∧ j.2.2 = j'.2.2 then (k1 j.1 j.2.2 * (w j.2.1 j'.2.1 : ℂ)) • (Bq K xl m j' * Bq K xl m j) else 0) := by
    rw [← Equiv.sum_comp ε]
    refine sum_congr rfl fun u _ => ?_
    rw [← Equiv.sum_comp ε]
    refine sum_congr rfl fun v _ => ?_
    unfold Vk; simp only [of_apply]
    split_ifs
    · rfl
    · rw [zero_smul]
  rw [h1, collapse (fun j j' => (k1 j.1 j.2.2 * (w j.2.1 j'.2.1 : ℂ)) • (Bq K xl m j' * Bq K xl m j)), smul_sum]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with hs
  · have h2 : ∀ (τ : Bool) (k l : U), Bq K xl m (i, l, τ) * Bq K xl m (i, k, τ) = lt m (xl i, k, τ) * lt m (xl i, l, τ) := fun τ k l => by
      have odd : ∀ i : Λ' × U × Bool, P * lt m i = -(lt m i * P) := by
        rintro ⟨x, k, τ⟩; cases τ
        · exact P_bm x k
        · exact P_bp x k
      unfold Bq; rw [ite_eq_left hs, ite_eq_left hs]
      calc _ = lt m (xl i, l, τ) * (P * lt m (xl i, k, τ)) * P := by simp only [mul_assoc]
        _ = -(lt m (xl i, l, τ) * lt m (xl i, k, τ) * (P * P)) := by rw [odd]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = _ := by rw [P_sq, mul_one, lt_anti hm, neg_neg]
    have h3 : ∀ τ, ∑ k, ∑ l, (k1 i τ * (w k l : ℂ)) • (Bq K xl m (i, l, τ) * Bq K xl m (i, k, τ))
        = k1 i τ • ∑ k, ∑ l, (w k l : ℂ) • (lt m (xl i, k, τ) * lt m (xl i, l, τ)) := fun τ => by
      rw [smul_sum]; refine sum_congr rfl fun k _ => ?_
      rw [smul_sum]; exact sum_congr rfl fun l _ => by rw [h2, smul_smul]
    simp only [h3]
    rw [Fintype.sum_bool, smul_add, smul_comm (1 / 2 : ℂ), smul_comm (1 / 2 : ℂ), add_comm]
    unfold Dm Dp
    rw [smul_neg, sub_neg_eq_add]; rfl
  · have h2 : ∀ (τ : Bool) (k : U), Bq K xl m (i, k, τ) = 0 := fun τ k => by unfold Bq; rw [ite_eq_right hs]
    simp only [h2, mul_zero, smul_zero, sum_const_zero]

/-- The coefficients of the source on the left side of the cut. -/
def k1 (d : B → ℂ × ℂ) (i : B) (τ : Bool) : ℂ := if K.C.side i = 0 then (if τ then -(vv K i (d i)).2 else conj (vv K i (d i)).2) else 0
/-- The phase of a place. -/
def phu (d : B → ℂ × ℂ) (u : 𝒰) : ℂ := ph K (ε u).1 (vv K (ε u).1 (d (ε u).1)) (ε u).2.2
/-- The vector of a half. -/
def zz (m : U → Bool → A) (ρ : Mat (Λ' ×ₗ A)) (d : B → ℂ × ℂ) : Finset 𝒰 → ℂ :=
  tv (fun u => Bq K xl m (ε u)) (NormedSpace.exp (∑ i, lh g w K xl yl m i (d i)) * ρ)

variable (m) in
/-- **The trace with sources.** -/
def SS (p q' : B → Λ) (s : B → ℝ) (κ : FreeAlgebra ℝ (A × A)) (d : B → ℂ × ℂ) : ℂ :=
  trace (NormedSpace.exp (∑ i, Sk m g w (p i) (q' i) (s i) (d i)) * Rho Λ κ)

omit [Fintype U] [Fintype B] [Fintype 𝒰] [LinearOrder 𝒰] in
theorem Vk_two (d : B → ℂ × ℂ) : (Matrix.of fun u v => -(conj (phu K ε d u) * conj (phu K ε d v) * Vk w ε (k1 K d) u v))
    = Vk w ε fun i τ => if K.C.side i = 0 then (if τ then (vv K i (d i)).2 * conj (vv K i (d i)).1 ^ 2
        else -(conj (vv K i (d i)).2 * (vv K i (d i)).1 ^ 2)) else 0 := by
  ext u v
  unfold Vk phu
  simp only [of_apply]
  by_cases h : (ε u).1 = (ε v).1 ∧ (ε u).2.2 = (ε v).2.2
  · rw [ite_eq_left h, ite_eq_left h, ← h.1, ← h.2]
    unfold ph k1
    by_cases hs : K.C.side (ε u).1 = 0
    · simp only [hs, ite_true]
      cases (ε u).2.2
      · simp only [Bool.false_eq_true, ite_false, Complex.conj_conj]; ring
      · simp only [ite_true]; ring
    · simp only [hs, ite_false, zero_mul, mul_zero, neg_zero]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, neg_zero]

variable {R : Matrix A A ℝ} (W : Fb Λ Λ' A K.R.r K.e R) (hR : ∀ k τ β, R (m k τ) β = if β = m k (!τ) then -1 else 0)
  (hx0 : ∀ i, K.C.side i = 0 → W.ι (xl i) = if K.R.left (p i) = true then p i else q' i)
  (hxl : ∀ i, K.C.side i = -1 → W.ι (xl i) = p i ∧ W.ι (yl i) = q' i)
include hm hR hx0 hxl
/-- **The master formula.** -/
theorem master {κ : FreeAlgebra ℝ (A × A)} {ρ : Mat (Λ' ×ₗ A)} (hρ : ∀ ψ, W.F (Rho Λ κ *ᵥ ψ) = ρ * W.F ψ * ρᴴ) {d : B → ℂ × ℂ}
    (hd : ∀ i, Complex.normSq (d i).1 = 1) : SS m g w p q' s κ d
      = ∑ ζ : Finset 𝒰, (∏ u ∈ ζ, ((g (ε u).2.1 : ℂ) * phu K ε d u)) * ((NormedSpace.exp (pa a (Vk w ε (k1 K d))) *ᵥ zz g w K xl yl ε m ρ d) ζ
        * conj ((NormedSpace.exp (pa a (Matrix.of fun u v => -(conj (phu K ε d u) * conj (phu K ε d v) * Vk w ε (k1 K d) u v)))
            *ᵥ zz g w K xl yl ε m ρ fun i => K.C.tw fl i (d (K.C.θ i))) ζ)) := by
  choose X Y hXY hX hY hXl hYr using fun i => bond_split g w K xl yl W hm hR hx0 hxl i (hd i)
  let c : 𝒰 → ℂ := fun u => (g (ε u).2.1 : ℂ) * phu K ε d u
  let t : 𝒰 → Mat (Λ ×ₗ A) := fun u => tt K xl W m (ε u)
  let B' : 𝒰 → Mat (Λ' ×ₗ A) := fun u => Bq K xl m (ε u)
  have hB' : ∀ u v, B' u * B' v = -(B' v * B' u) := fun u v => Bq_anti K xl hm _ _
  have hS : ∑ i, Sk m g w (p i) (q' i) (s i) (d i) = ∑ u, c u • t u + (∑ i, X i + ∑ i, Y i) := by
    rw [sum_congr rfl fun i _ => hXY i, sum_add_distrib, sum_add_distrib]
    congr 1
    have h1 : ∑ u, c u • t u = ∑ j : B × U × Bool, ((g j.2.1 : ℂ) * ph K j.1 (vv K j.1 (d j.1)) j.2.2) • tt K xl W m j :=
      Equiv.sum_comp ε fun j : B × U × Bool => ((g j.2.1 : ℂ) * ph K j.1 (vv K j.1 (d j.1)) j.2.2) • tt K xl W m j
    rw [h1]; simp only [Fintype.sum_prod_type]
  have mt : ∑ u, c u • t u ∈ Q2 m := Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (tt_mem K xl W _)
  have mX : ∑ i, X i ∈ Q2 m := Submodule.sum_mem _ fun i _ => hX i
  have mY : ∑ i, Y i ∈ Q2 m := Submodule.sum_mem _ fun i _ => hY i
  set TL := ∑ i, (lh g w K xl yl m i (d i) + c1 w K xl m i (vv K i (d i))) with hTL
  set TR := ∑ i, ((if K.C.side i = 1 then Sk m g w (xl (K.C.θ i)) (yl (K.C.θ i)) (s (K.C.θ i)) (K.C.tw fl (K.C.θ i) (d i)) else 0)
    + c2 w K xl m i (vv K i (d i))) with hTR
  have hF : ∀ ψ, W.F ((NormedSpace.exp (∑ i, Sk m g w (p i) (q' i) (s i) (d i)) * Rho Λ κ) *ᵥ ψ)
      = ∑ ζ ∈ (univ : Finset 𝒰).powerset, (∏ u ∈ ζ, c u) • ((Bz B' ζ * (NormedSpace.exp TL * ρ)) * W.F ψ * (Bz B' ζ * (NormedSpace.exp TR * ρ))ᴴ) := fun ψ => by
    rw [hS, Matrix.exp_add_of_commute _ _ (Q2_comm hm mt (Submodule.add_mem _ mX mY)), Matrix.exp_add_of_commute _ _ (Q2_comm hm mX mY),
      ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      cross_expand W.F hB' c (fun u ψ => tt_fold K xl W hR hx0 _ ψ) (fun u v => Q2_comm hm (tt_mem K xl W _) (tt_mem K xl W _)) (fun u => tt_sq K xl W hm _),
      exp_L W.F (ActL.sum univ hXl), exp_R W.F (ActR.sum univ hYr), hρ, Matrix.exp_conjTranspose]
    refine sum_congr rfl fun ζ _ => ?_
    rw [conjTranspose_mul, conjTranspose_mul]
    simp only [mul_assoc]; rfl
  unfold SS
  rw [trace_fold W _ _ _ _ hF, powerset_univ]
  have mlh : ∀ d' : B → ℂ × ℂ, ∑ i, lh g w K xl yl m i (d' i) ∈ Q2 m := fun d' => Submodule.sum_mem _ fun i _ => by
    unfold lh; split_ifs
    · exact Sk_mem g w _ _ _ _
    · exact Submodule.zero_mem _
  have eL : TL = pa B' (Vk w ε (k1 K d)) + ∑ i, lh g w K xl yl m i (d i) := by
    rw [hTL, sum_add_distrib, add_comm, pa_Vk w K xl ε hm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    unfold c1 k1
    by_cases h : K.C.side i = 0
    · simp only [h, Bool.false_eq_true, ite_false, ite_true, neg_smul, sub_neg_eq_add]
    · simp only [h, ite_false]
  have eR : TR = pa B' (Matrix.of fun u v => -(conj (phu K ε d u) * conj (phu K ε d v) * Vk w ε (k1 K d) u v))
      + ∑ i, lh g w K xl yl m i (K.C.tw fl i (d (K.C.θ i))) := by
    rw [hTR, sum_add_distrib, add_comm, Vk_two, pa_Vk w K xl ε hm]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      unfold c2
      by_cases h : K.C.side i = 0
      · simp only [h, Bool.false_eq_true, ite_false, ite_true, neg_smul]; abel
      · simp only [h, ite_false]
    · rw [← Equiv.sum_comp (Function.Involutive.toPerm K.C.θ K.C.θθ)]
      refine sum_congr rfl fun i _ => ?_
      show (if K.C.side (K.C.θ i) = 1 then Sk m g w (xl (K.C.θ (K.C.θ i))) (yl (K.C.θ (K.C.θ i))) (s (K.C.θ (K.C.θ i)))
        (K.C.tw fl (K.C.θ (K.C.θ i)) (d (K.C.θ i))) else 0) = _
      rw [K.C.θθ, K.C.side_θ]
      unfold lh
      by_cases h : K.C.side i = -1
      · rw [ite_eq_left h, ite_eq_left (by rw [h]; decide)]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (by rw [← neg_neg (K.C.side i), h'])]
  have mp : ∀ k2 : B → Bool → ℂ, pa B' (Vk w ε k2) ∈ Q2 m := fun k2 => by
    rw [pa_Vk w K xl ε hm]
    refine Submodule.sum_mem _ fun i _ => ?_
    split_ifs
    · exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Dm_mem w _)) (Submodule.smul_mem _ _ (Dp_mem w _))
    · exact Submodule.zero_mem _
  have zL : ∀ ζ, trace (Bz B' ζ * (NormedSpace.exp TL * ρ)) = (NormedSpace.exp (pa a (Vk w ε (k1 K d))) *ᵥ zz g w K xl yl ε m ρ d) ζ := fun ζ => by
    rw [eL, Matrix.exp_add_of_commute _ _ (Q2_comm hm (mp _) (mlh d)), mul_assoc]
    exact congrFun (exp_tv hB' _ _) ζ
  have zR : ∀ ζ, trace (Bz B' ζ * (NormedSpace.exp TR * ρ))ᴴ
      = conj ((NormedSpace.exp (pa a (Matrix.of fun u v => -(conj (phu K ε d u) * conj (phu K ε d v) * Vk w ε (k1 K d) u v)))
          *ᵥ zz g w K xl yl ε m ρ fun i => K.C.tw fl i (d (K.C.θ i))) ζ) := fun ζ => by
    rw [trace_conjTranspose, RCLike.star_def]
    congr 1
    have h1 := mp fun i τ => if K.C.side i = 0 then (if τ then (vv K i (d i)).2 * conj (vv K i (d i)).1 ^ 2
        else -(conj (vv K i (d i)).2 * (vv K i (d i)).1 ^ 2)) else 0
    rw [← Vk_two] at h1
    rw [eR, Matrix.exp_add_of_commute _ _ (Q2_comm hm h1 (mlh _)), mul_assoc]
    exact congrFun (exp_tv hB' _ _) ζ
  exact sum_congr rfl fun ζ _ => by rw [zL, zR]

/-- The reflected data: the sum is real and non-negative. -/
theorem master_sym {κ : FreeAlgebra ℝ (A × A)} {ρ : Mat (Λ' ×ₗ A)} (hρ : ∀ ψ, W.F (Rho Λ κ *ᵥ ψ) = ρ * W.F ψ * ρᴴ) {d : B → ℂ × ℂ}
    (hd : ∀ i, Complex.normSq (d i).1 = 1) (h0 : ∀ i, K.C.side i = 0 → d i = (1, 0)) (z : Finset 𝒰 → ℂ) (hz : zz g w K xl yl ε m ρ d = z)
    (hz' : (zz g w K xl yl ε m ρ fun i => K.C.tw fl i (d (K.C.θ i))) = z) :
    SS m g w p q' s κ d = ((∑ ζ : Finset 𝒰, (∏ u ∈ ζ, g (ε u).2.1) * Complex.normSq (z ζ) : ℝ) : ℂ) := by
  have v0 : ∀ i, K.C.side i = 0 → vv K i (d i) = (1, 0) := fun i h => by unfold vv; rw [h0 i h, fl_zero, ite_self]
  have h1 : ∀ u, phu K ε d u = 1 := fun u => by
    unfold phu ph
    split_ifs with h h'
    · rw [v0 _ h]
    · rw [v0 _ h]; exact map_one _
    · rfl
  have h2 : Vk w ε (k1 K d) = 0 := by
    ext u v
    unfold Vk k1
    simp only [of_apply, Matrix.zero_apply]
    split_ifs with h h' h''
    · rw [v0 _ h']; simp
    · rw [v0 _ h']; simp
    · rw [zero_mul]
    · rfl
  have h3 : (pa a (0 : Matrix 𝒰 𝒰 ℂ)) = 0 := by unfold pa; simp
  have h4 : (Matrix.of fun u v => -(conj (phu K ε d u) * conj (phu K ε d v) * (0 : Matrix 𝒰 𝒰 ℂ) u v)) = 0 := by ext u v; simp
  rw [master g w K xl yl ε hm W hR hx0 hxl hρ hd, h2, h4, h3, NormedSpace.exp_zero, one_mulVec, one_mulVec, hz, hz', Complex.ofReal_sum]
  refine sum_congr rfl fun ζ _ => ?_
  rw [Complex.mul_conj, Complex.ofReal_mul, Complex.ofReal_prod]
  congr 1
  exact prod_congr rfl fun u _ => by rw [h1, mul_one]
end src
end EF
