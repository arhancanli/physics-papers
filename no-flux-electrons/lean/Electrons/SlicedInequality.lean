/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.SourceFlow

/-!
# The operator inequality for one slot with `N` time steps

* `flow`: `‖e^{Y₀} 𝒯(e^K)‖ ≤ e^{2 C ∑ |v_x|²} ‖𝒯(e^{K+σ})‖`: Gronwall along `θ ↦ e^{θ Y₀} 𝒯(e^{K+(1-θ)σ})`;
* `op_of_norm`: `‖e^{-H/2} e^X e^{-H/2}‖ ≤ e^c` implies `X ≤ c + H` (the logarithm is operator monotone);
* `op_sliced`: the operator inequality (op) of the paper for a slot with `N` symmetric time steps: every gauge field, every source, constants uniform in the volume.
-/

open Matrix Finset
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section exps
variable {n : Type} [Fintype n] [DecidableEq n]
theorem exp_neg_mul (A : Matrix n n ℂ) : NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_left, neg_add_cancel, NormedSpace.exp_zero]
theorem exp_mul_neg (A : Matrix n n ℂ) : NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel, NormedSpace.exp_zero]
theorem exp_half (A : Matrix n n ℂ) : NormedSpace.exp ((1 / 2 : ℂ) • A) * NormedSpace.exp ((1 / 2 : ℂ) • A) = NormedSpace.exp A := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]; norm_num
theorem herm_half {A : Matrix n n ℂ} (hA : A.IsHermitian) : ((1 / 2 : ℂ) • A).IsHermitian := by
  unfold IsHermitian; rw [conjTranspose_smul, hA.eq]; congr 1; simp

theorem exp_strict {X : Matrix n n ℂ} (hX : X.IsHermitian) : IsStrictlyPositive (NormedSpace.exp X) := by
  have h1 : star (NormedSpace.exp ((1 / 2 : ℂ) • X)) = NormedSpace.exp ((1 / 2 : ℂ) • X) := (Matrix.IsHermitian.exp (herm_half hX)).eq
  refine IsStrictlyPositive.iff_of_unital.2 ⟨?_, ⟨⟨_, NormedSpace.exp (-X), exp_mul_neg X, exp_neg_mul X⟩, rfl⟩⟩
  have h2 := star_mul_self_nonneg (NormedSpace.exp ((1 / 2 : ℂ) • X))
  rwa [h1, exp_half] at h2

theorem le_norm {A : Matrix n n ℂ} (hA : A.IsHermitian) {r : ℝ} (h : ‖A‖ ≤ r) : A ≤ (r : ℂ) • (1 : Matrix n n ℂ) := by
  have h1 := IsSelfAdjoint.le_algebraMap_norm_self (a := A) hA
  have e1 : algebraMap ℝ (Matrix n n ℂ) ‖A‖ = (‖A‖ : ℂ) • (1 : Matrix n n ℂ) := by rw [Algebra.algebraMap_eq_smul_one]; exact coe_smul' _ _
  rw [e1] at h1
  have h2 := (Matrix.PosSemidef.one (n := n) (R := ℂ)).smul (a := ((r - ‖A‖ : ℝ) : ℂ)) (Complex.zero_le_real.2 (sub_nonneg.2 h))
  have h3 := (Matrix.le_iff.1 h1).add h2
  refine Matrix.le_iff.2 ?_
  have e2 : (‖A‖ : ℂ) • (1 : Matrix n n ℂ) - A + ((r - ‖A‖ : ℝ) : ℂ) • (1 : Matrix n n ℂ) = (r : ℂ) • (1 : Matrix n n ℂ) - A := by
    rw [Complex.ofReal_sub, sub_smul]; abel
  rwa [e2] at h3

theorem asc3 (A E C Q F : Matrix n n ℂ) : A * (E * C * Q) * F = A * E * C * (Q * F) := by simp only [mul_assoc]
theorem asc4 (A E C Q : Matrix n n ℂ) : A * E * C * Q = A * (E * C) * Q := by simp only [mul_assoc]

/-- From the norm of the symmetric product to the exponents. -/
theorem op_of_norm {H X : Matrix n n ℂ} (hH : H.IsHermitian) (hX : X.IsHermitian) {c : ℝ}
    (h : ‖NormedSpace.exp (-((1 / 2 : ℂ) • H)) * NormedSpace.exp X * NormedSpace.exp (-((1 / 2 : ℂ) • H))‖ ≤ Real.exp c) : X ≤ (c : ℂ) • (1 : Matrix n n ℂ) + H := by
  set S := NormedSpace.exp (-((1 / 2 : ℂ) • H)) with hS
  set S' := NormedSpace.exp ((1 / 2 : ℂ) • H) with hS'
  have hSH : Sᴴ = S := (Matrix.IsHermitian.exp (herm_half hH).neg).eq
  have hSH' : star S' = S' := (Matrix.IsHermitian.exp (herm_half hH)).eq
  have hXe : (NormedSpace.exp X)ᴴ = NormedSpace.exp X := (Matrix.IsHermitian.exp hX).eq
  set A := S * NormedSpace.exp X * S with hA
  have hAs : A.IsHermitian := by
    show Aᴴ = A; rw [hA, conjTranspose_mul, conjTranspose_mul, hSH, hXe, mul_assoc]
  have h1 : A ≤ ((Real.exp c : ℝ) : ℂ) • (1 : Matrix n n ℂ) := le_norm hAs h
  have h2 := star_left_conjugate_le_conjugate h1 S'
  rw [hSH'] at h2
  have s1 : S' * S = 1 := exp_mul_neg _
  have s2 : S * S' = 1 := exp_neg_mul _
  have e1 : S' * A * S' = NormedSpace.exp X := by
    calc S' * (S * NormedSpace.exp X * S) * S' = (S' * S) * NormedSpace.exp X * (S * S') := by simp only [mul_assoc]
      _ = _ := by rw [s1, s2, one_mul, mul_one]
  have e2 : S' * ((Real.exp c : ℂ) • (1 : Matrix n n ℂ)) * S' = NormedSpace.exp ((c : ℂ) • (1 : Matrix n n ℂ) + H) := by
    have h3 : NormedSpace.exp ((c : ℂ) • (1 : Matrix n n ℂ)) = (Real.exp c : ℂ) • (1 : Matrix n n ℂ) := by
      have h4 := NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := Matrix n n ℂ) (c : ℂ)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp] at h4
      exact h4.symm
    rw [Matrix.exp_add_of_commute _ _ ((Commute.one_left H).smul_left _), h3, mul_smul_comm, mul_one, smul_mul_assoc, exp_half, smul_mul_assoc, one_mul]
  rw [e1, e2] at h2
  have hc : ((c : ℂ) • (1 : Matrix n n ℂ) + H).IsHermitian := by
    refine IsHermitian.add ?_ hH
    unfold IsHermitian; rw [conjTranspose_smul, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]
  have h3 := CFC.log_le_log h2 (exp_strict hX)
  rwa [CFC.log_exp X hX, CFC.log_exp _ hc] at h3
end exps

section op
variable {Λ A₀ J B : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype J] [LinearOrder J] [Fintype B] [DecidableEq B] {N : ℕ}
  {p q' : B → Λ} {s : B → ℝ} {d : B → ℂ × ℂ} {g : Fin N × J → ℝ} {w : Fin N × J → Fin N × J → ℝ}
  {ω : J → A₀ → ℝ} {c0 : FreeAlgebra ℝ (A₀ × A₀)} {ri : Λ → Mat (Λ ×ₗ A₀)} {b q κ₁ v₀ : ℝ} {D : ℕ}

def TRl (ω : J → A₀ → ℝ) (c0 : FreeAlgebra ℝ (A₀ × A₀)) (Λ : Type) [Fintype Λ] [LinearOrder Λ] (N : ℕ) : Mat (Λ ×ₗ Ext A₀ (Fin N × J)) →L[ℂ] Mat (Λ ×ₗ A₀) :=
  LinearMap.toContinuousLinearMap ⟨⟨TR ω c0, TR_add⟩, TR_smul⟩

theorem Kin_comm (x : Λ) : Commute (Kin (A₀ := A₀) p q' s d g) (sig p q' d w x) := by
  have hne : ∀ k l : Fin N × J, (st k false : Ext A₀ (Fin N × J)) ≠ st l true := fun k l => st_ne (by simp)
  unfold Kin
  refine Commute.sum_left _ _ _ fun β _ => ?_
  have h := Q2_comm hne (T_mem (A₀ := A₀) (p := p) (q' := q') (s := s) (d := d) (g := g) (w := w) 1 (Sum.inl β)).1 (T_mem (A₀ := A₀) (p := p) (q' := q') (s := s) (d := d) (g := g) (w := w) 1 (Sum.inr x)).1
  have e : T1 (A₀ := A₀) p q' s d g w 1 (Sum.inr x) = sig p q' d w x := by show ((1 : ℝ) : ℂ) • _ = _; rw [Complex.ofReal_one, one_smul]
  rw [e] at h; exact h

/-- The slot operator as a function of the strength of the sources. -/
theorem TR_deriv (τ : ℂ) : HasDerivAt (fun τ : ℂ => TR ω c0 (NormedSpace.exp (Kin (A₀ := A₀) p q' s d g + τ • ∑ x, sig p q' d w x)))
    (TR ω c0 ((∑ x, sig p q' d w x) * NormedSpace.exp (Kin p q' s d g + τ • ∑ x, sig p q' d w x))) τ := by
  set X := ∑ x, sig (A₀ := A₀) p q' d w x
  set V := Kin (A₀ := A₀) p q' s d g
  have hc : Commute V X := Commute.sum_right _ _ _ fun x _ => Kin_comm x
  have he : ∀ τ : ℂ, NormedSpace.exp (V + τ • X) = NormedSpace.exp V * NormedSpace.exp (τ • X) := fun τ => Matrix.exp_add_of_commute _ _ (hc.smul_right τ)
  have h1 := (hasDerivAt_exp_smul_const X τ).const_mul (NormedSpace.exp V)
  have h2 : HasDerivAt (fun σ : ℂ => TRl ω c0 Λ N (NormedSpace.exp V * NormedSpace.exp (σ • X))) (TRl ω c0 Λ N (NormedSpace.exp V * (NormedSpace.exp (τ • X) * X))) τ := by
    first
      | exact (TRl ω c0 Λ N).hasFDerivAt.comp_hasDerivAt τ h1
      | exact (TRl ω c0 Λ N).hasFDerivAt.comp_hasDerivAt h1
  have e : X * NormedSpace.exp (V + τ • X) = NormedSpace.exp V * (NormedSpace.exp (τ • X) * X) := by
    have h3 : Commute (NormedSpace.exp (V + τ • X)) X := (hc.add_left ((Commute.refl X).smul_left τ)).exp_left
    rw [← h3.eq, he, mul_assoc]
  rw [e]
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun σ => ?_)
  show TR ω c0 _ = TR ω c0 _; rw [he]

theorem flow_alg {n : Type} [Fintype n] [DecidableEq n] (E Ei Y Y0 G : Matrix n n ℂ) (h : Ei * E = 1) :
    E * Y0 * G - E * (Y * G) = -(E * (Y - Y0) * Ei) * (E * G) := by
  have h1 : E * (Y - Y0) * Ei * (E * G) = E * (Y - Y0) * G := by rw [mul_assoc (E * (Y - Y0)), ← mul_assoc Ei, h, one_mul]
  rw [neg_mul, h1]; noncomm_ring

theorem flow [Nonempty Λ] (hs : Sl ω c0 ri b q) (h : Sm p q' s d g w b q κ₁ v₀ D) {Y0 : Mat (Λ ×ₗ A₀)}
    (hY0 : TR ω c0 ((∑ x, sig p q' d w x) * NormedSpace.exp (Kin p q' s d g)) = Y0 * TR ω c0 (NormedSpace.exp (Kin p q' s d g))) :
    ‖NormedSpace.exp Y0 * TR ω c0 (NormedSpace.exp (Kin p q' s d g))‖
      ≤ ‖TR ω c0 (NormedSpace.exp (Kin p q' s d g + ∑ x, sig p q' d w x))‖ * Real.exp (2 * (CC b κ₁ N D * ∑ x, ‖vsum p q' d x‖ ^ 2)) := by
  set X := ∑ x, sig (A₀ := A₀) p q' d w x with hX
  set V := Kin (A₀ := A₀) p q' s d g with hV
  let G : ℂ → Mat (Λ ×ₗ A₀) := fun τ => TR ω c0 (NormedSpace.exp (V + τ • X))
  let F : ℝ → Mat (Λ ×ₗ A₀) := fun θ => NormedSpace.exp ((θ : ℂ) • Y0) * G (1 - θ)
  let F' : ℝ → Mat (Λ ×ₗ A₀) := fun θ => NormedSpace.exp ((θ : ℂ) • Y0) * Y0 * G (1 - θ) - NormedSpace.exp ((θ : ℂ) • Y0) * TR ω c0 (X * NormedSpace.exp (V + (1 - θ : ℂ) • X))
  have hF : ∀ θ : ℝ, HasDerivAt F (F' θ) θ := fun θ => by
    have h1 := hasDerivAt_exp_smul_const Y0 (θ : ℂ)
    have h2 : HasDerivAt (fun u : ℂ => 1 - u) (-1) (θ : ℂ) := by simpa using (hasDerivAt_id (θ : ℂ)).const_sub 1
    have h3 := HasDerivAt.scomp (h := fun u : ℂ => 1 - u) (g₁ := G) (x := (θ : ℂ)) (TR_deriv (ω := ω) (c0 := c0) (p := p) (q' := q') (s := s) (d := d) (g := g) (w := w) (1 - (θ : ℂ))) h2
    have h4 := h1.mul h3
    have h5 := HasDerivAt.scomp (h := fun u : ℝ => (u : ℂ)) (x := θ) h4 (Complex.ofRealCLM.hasDerivAt (x := θ))
    refine (h5.congr_deriv ?_)
    show (1 : ℂ) • (NormedSpace.exp ((θ : ℂ) • Y0) * Y0 * G (1 - θ) + NormedSpace.exp ((θ : ℂ) • Y0) * ((-1 : ℂ) • TR ω c0 (X * NormedSpace.exp (V + (1 - θ : ℂ) • X))))
      = NormedSpace.exp ((θ : ℂ) • Y0) * Y0 * G (1 - θ) - NormedSpace.exp ((θ : ℂ) • Y0) * TR ω c0 (X * NormedSpace.exp (V + (1 - θ : ℂ) • X))
    rw [one_smul, neg_one_smul, mul_neg, ← sub_eq_add_neg]
  have F0 : F 0 = TR ω c0 (NormedSpace.exp (V + X)) := by
    show NormedSpace.exp (((0 : ℝ) : ℂ) • Y0) * TR ω c0 (NormedSpace.exp (V + (1 - ((0 : ℝ) : ℂ)) • X)) = _
    rw [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, one_mul, sub_zero, one_smul]
  have F1 : F 1 = NormedSpace.exp Y0 * TR ω c0 (NormedSpace.exp V) := by
    show NormedSpace.exp (((1 : ℝ) : ℂ) • Y0) * TR ω c0 (NormedSpace.exp (V + (1 - ((1 : ℝ) : ℂ)) • X)) = _
    rw [Complex.ofReal_one, one_smul, sub_self, zero_smul, add_zero]
  rw [← F0, ← F1]
  have main : ∀ η : ℝ, 0 < η → ‖F 1‖ ≤ ‖F 0‖ * Real.exp (2 * (CC b κ₁ N D * ∑ x, (‖vsum p q' d x‖ ^ 2 + η))) := fun η hη => by
    set c := 2 * (CC b κ₁ N D * ∑ x, (‖vsum p q' d x‖ ^ 2 + η)) with hc
    have bd : ∀ θ ∈ Set.Ico (0 : ℝ) 1, ‖F' θ‖ ≤ c * ‖F θ‖ + 0 := fun θ hθ => by
      have hτ : |1 - θ| ≤ 1 := by rw [abs_of_nonneg (by linarith [hθ.2])]; linarith [hθ.1]
      obtain ⟨Y, y1, y2⟩ := sym_diff (τ := 1 - θ) hs h hη hτ hY0
      have y1' : TR ω c0 (X * NormedSpace.exp (V + (1 - θ : ℂ) • X)) = Y * G (1 - θ) := by
        have := y1; rwa [Complex.ofReal_sub, Complex.ofReal_one] at this
      have e1 : F' θ = -(NormedSpace.exp ((θ : ℂ) • Y0) * (Y - Y0) * NormedSpace.exp (-((θ : ℂ) • Y0))) * F θ := by
        show NormedSpace.exp ((θ : ℂ) • Y0) * Y0 * G (1 - θ) - NormedSpace.exp ((θ : ℂ) • Y0) * TR ω c0 (X * NormedSpace.exp (V + (1 - θ : ℂ) • X))
          = -(NormedSpace.exp ((θ : ℂ) • Y0) * (Y - Y0) * NormedSpace.exp (-((θ : ℂ) • Y0))) * (NormedSpace.exp ((θ : ℂ) • Y0) * G (1 - θ))
        rw [y1']; exact flow_alg _ _ _ _ _ (exp_neg_mul _)
      rw [e1, add_zero]
      refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [norm_neg]; exact y2 θ hθ.1 hθ.2.le
    have h6 := norm_le_gronwallBound_of_norm_deriv_right_le (f := F) (f' := F') (δ := ‖F 0‖) (K := c) (ε := 0) (a := 0) (b := 1)
      (fun θ _ => (hF θ).continuousAt.continuousWithinAt) (fun θ _ => (hF θ).hasDerivWithinAt) (le_refl _) bd 1 (Set.right_mem_Icc.2 zero_le_one)
    rwa [gronwallBound_ε0, sub_zero, mul_one] at h6
  have ht : Filter.Tendsto (fun η : ℝ => ‖F 0‖ * Real.exp (2 * (CC b κ₁ N D * ∑ x, (‖vsum p q' d x‖ ^ 2 + η)))) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (‖F 0‖ * Real.exp (2 * (CC b κ₁ N D * ∑ x, (‖vsum p q' d x‖ ^ 2 + 0))))) := by
    refine Filter.Tendsto.mono_left (Continuous.tendsto ?_ 0) nhdsWithin_le_nhds
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul
      (continuous_finset_sum _ fun x _ => continuous_const.add continuous_id))))
  have h7 := ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun η hη => main η hη)
  simpa only [add_zero] using h7

/-- **The operator inequality (op) for a slot with `N` symmetric time steps.**
`W h = Wop (d with source h)` is the slot operator, `H` its generator without sources in the gauge field `d`: `e^{-H} = W 0`.  `X = e^{H/2} W'(0) e^{H/2}`,
`W'(0)` the derivative in the strength of the sources, is the source term `∑_b 2 Re h̄_b (D_x - u_b² D_y)`.  Then
`H + log ‖W without field and sources‖ ≥ X - Ω/2 ∑ |h_b|² - 2 C ∑ |v_x|²`,
`C` (`CC`) depends on the block, on the length of the slot and on the degree, not on the volume, the field or the source. -/
theorem op_sliced [Nonempty Λ] [Nonempty A₀] (hs : Sl ω c0 ri b q) (h : Sm p q' s d g w b q κ₁ v₀ D) (hc : Herm c0)
    {R : Matrix A₀ A₀ ℝ} (hR : R * Rᵀ = 1) (hph : PHsym R c0) (hv : ∀ j β, ∑ α, ω j α * R α β = ω j β)
    (hg0 : ∀ k, 0 < g k) (hg : ∀ k, g (rk k) = g k) (hw : ∀ k l, w l k = -w k l) (hwr : ∀ k l, w (rk k) (rk l) = w k l)
    {ι : Type} (K : ι → Cut p q' s) (cov : ∀ i, ∃ k, (K k).C.side i = 0)
    {H X : Mat (Λ ×ₗ A₀)} (hH : H.IsHermitian) (hW : NormedSpace.exp (-H) = Wop g w p q' s (κsl ω c0 N) (dt d 0))
    (hX : HasDerivAt (fun τ : ℝ => Wop g w p q' s (κsl ω c0 N) (dt d τ))
      (NormedSpace.exp (-((1 / 2 : ℂ) • H)) * X * NormedSpace.exp (-((1 / 2 : ℂ) • H))) 0) :
    X ≤ ((Real.log ‖Wop g w p q' s (κsl ω c0 N) fun _ => (1, 0)‖ + Om g w / 2 * ∑ i, Complex.normSq (d i).2
      + 2 * (CC b κ₁ N D * ∑ x, ‖vsum p q' d x‖ ^ 2) : ℝ) : ℂ) • (1 : Mat (Λ ×ₗ A₀)) + H := by
  have eW : ∀ τ : ℝ, Wop g w p q' s (κsl ω c0 N) (dt d τ) = TR ω c0 (NormedSpace.exp (Kin p q' s d g + (τ : ℂ) • ∑ x, sig p q' d w x)) := fun τ => by
    unfold Wop TR; rw [sum_Sk]
  have eW0 : Wop g w p q' s (κsl ω c0 N) (dt d 0) = TR ω c0 (NormedSpace.exp (Kin p q' s d g)) := by rw [eW, Complex.ofReal_zero, zero_smul, add_zero]
  have eW1 : Wop g w p q' s (κsl ω c0 N) d = TR ω c0 (NormedSpace.exp (Kin p q' s d g + ∑ x, sig p q' d w x)) := by
    have := eW 1
    have e : dt d 1 = d := funext fun β => by unfold dt; rw [Complex.ofReal_one, one_mul]
    rwa [e, Complex.ofReal_one, one_smul] at this
  set S := NormedSpace.exp (-((1 / 2 : ℂ) • H)) with hS
  set S' := NormedSpace.exp ((1 / 2 : ℂ) • H) with hS'
  have s1 : S' * S = 1 := exp_mul_neg _
  have s2 : S * S' = 1 := exp_neg_mul _
  have s3 : S * S = NormedSpace.exp (-H) := by rw [hS, ← smul_neg]; exact exp_half (-H)
  have hSH : Sᴴ = S := (Matrix.IsHermitian.exp (herm_half hH).neg).eq
  -- the derivative
  have hD : S * X * S = TR ω c0 ((∑ x, sig p q' d w x) * NormedSpace.exp (Kin p q' s d g)) := by
    have h1 := TR_deriv (ω := ω) (c0 := c0) (p := p) (q' := q') (s := s) (d := d) (g := g) (w := w) ((0 : ℝ) : ℂ)
    have h2 := HasDerivAt.scomp (h := fun u : ℝ => (u : ℂ)) (x := (0 : ℝ)) h1 (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ)))
    have h3 : HasDerivAt (fun τ : ℝ => Wop g w p q' s (κsl ω c0 N) (dt d τ)) _ 0 := h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => eW τ)
    have h4 := hX.unique h3
    rw [h4]
    show (1 : ℂ) • TR ω c0 ((∑ x, sig p q' d w x) * NormedSpace.exp (Kin p q' s d g + ((0 : ℝ) : ℂ) • ∑ x, sig p q' d w x)) = _
    rw [one_smul, Complex.ofReal_zero, zero_smul, add_zero]
  have hDH : (S * X * S)ᴴ = S * X * S := by
    have h1 := hX.star
    have h2 : (fun τ : ℝ => star (Wop g w p q' s (κsl ω c0 N) (dt d τ))) = fun τ : ℝ => Wop g w p q' s (κsl ω c0 N) (dt d τ) :=
      funext fun τ => (Wop_herm ω hc p q' s (dt d τ) hg hw hwr).eq
    rw [h2] at h1
    exact h1.unique hX
  have hXH : X.IsHermitian := by
    have e1 : X = S' * (S * X * S) * S' := by
      rw [asc3, s1, s2, one_mul, mul_one]
    have hSH' : S'ᴴ = S' := (Matrix.IsHermitian.exp (herm_half hH)).eq
    have e2 : (S' * (S * X * S) * S')ᴴ = S' * (S * X * S) * S' := by
      rw [conjTranspose_mul, conjTranspose_mul, hDH, hSH']; exact (mul_assoc _ _ _).symm
    show Xᴴ = X
    rwa [← e1] at e2
  have hY0 : TR ω c0 ((∑ x, sig p q' d w x) * NormedSpace.exp (Kin p q' s d g)) = (S * X * S') * TR ω c0 (NormedSpace.exp (Kin p q' s d g)) := by
    rw [← hD, ← eW0, ← hW, ← s3]
    calc S * X * S = S * X * (S' * S) * S := by rw [s1, mul_one]
      _ = _ := by simp only [mul_assoc]
  have h1 := flow hs h hY0
  have hexp : NormedSpace.exp (S * X * S') = S * NormedSpace.exp X * S' := by
    have h2 := exp_inter (G := S) (X := X) (Z := S * X * S') (by rw [mul_assoc (S * X), s1, mul_one])
    calc _ = NormedSpace.exp (S * X * S') * (S * S') := by rw [s2, mul_one]
      _ = _ := by rw [← mul_assoc, ← h2]
  have e2 : NormedSpace.exp (S * X * S') * TR ω c0 (NormedSpace.exp (Kin p q' s d g)) = S * NormedSpace.exp X * S := by
    rw [hexp, ← eW0, ← hW, ← s3]
    calc _ = S * NormedSpace.exp X * (S' * S) * S := by simp only [mul_assoc]
      _ = _ := by rw [s1, mul_one]
  rw [e2, ← eW1] at h1
  have hd : ∀ i, Complex.normSq (d i).1 = 1 := fun i => by rw [Complex.normSq_eq_norm_sq, h.d1 i, one_pow]
  have h2 := slot_bound ω hc p q' s d hR hph hv hg0 hg hw hwr K cov hd
  set n0 := ‖Wop g w p q' s (κsl ω c0 N) fun _ => (1, 0)‖ with hn0
  have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
  refine op_of_norm hH hXH ?_
  have hpos : 0 < n0 := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    rw [← h0, mul_zero, zero_mul] at h3
    have h4 : S * NormedSpace.exp X * S = 0 := norm_le_zero_iff.1 h3
    have h5 : (1 : Mat (Λ ×ₗ A₀)) = 0 := by
      calc (1 : Mat (Λ ×ₗ A₀)) = S' * (S * NormedSpace.exp X * S) * S' * NormedSpace.exp (-X) := by
            rw [asc3, s1, s2, one_mul, mul_one, exp_mul_neg]
        _ = 0 := by rw [h4, mul_zero, zero_mul, zero_mul]
    exact one_ne_zero h5
  refine h3.trans (le_of_eq ?_)
  rw [Real.exp_add, Real.exp_add, Real.exp_log hpos]; ring
end op
end EF
