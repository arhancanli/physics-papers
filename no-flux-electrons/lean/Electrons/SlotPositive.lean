/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.SlicedInequality

/-!
# The slot operator without sources is positive, and the final form of the operator inequality for `N` steps

`W_pos`: `W_N(A)` (no sources) is Hermitian, invertible and positive: this holds without hopping, and nothing can change along the path that switches the
hopping on.  So `W_N(A) = e^{-H}`; `op_slot` is `op_sliced` with no hypothesis on `H` or `X` left.
-/

open Matrix Finset
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section order
variable {n : Type} [Fintype n] [DecidableEq n]
theorem exists_log {W : Matrix n n ℂ} (h0 : 0 ≤ W) (hu : IsUnit W) : ∃ L : Matrix n n ℂ, L.IsHermitian ∧ NormedSpace.exp L = W := by
  have hp : IsStrictlyPositive W := IsStrictlyPositive.iff_of_unital.2 ⟨h0, hu⟩
  exact ⟨CFC.log W, IsSelfAdjoint.log, CFC.exp_log W hp⟩

/-- A positive invertible operator has a positive lower bound. -/
theorem lower {W : Matrix n n ℂ} (h0 : 0 ≤ W) (hu : IsUnit W) : ∃ ε : ℝ, 0 < ε ∧ (ε : ℂ) • (1 : Matrix n n ℂ) ≤ W := by
  obtain ⟨L, hL, rfl⟩ := exists_log h0 hu
  set r := ‖NormedSpace.exp (-L)‖ + 1 with hr
  have hr0 : 0 < r := by positivity
  have h1 := le_norm (Matrix.IsHermitian.exp hL.neg) (r := r) (by rw [hr]; linarith)
  have hE : star (NormedSpace.exp ((1 / 2 : ℂ) • L)) = NormedSpace.exp ((1 / 2 : ℂ) • L) := (Matrix.IsHermitian.exp (herm_half hL)).eq
  have h2 := star_left_conjugate_le_conjugate h1 (NormedSpace.exp ((1 / 2 : ℂ) • L))
  have hc : Commute (NormedSpace.exp ((1 / 2 : ℂ) • L)) (NormedSpace.exp (-L)) := Commute.exp (((Commute.refl L).smul_left _).neg_right)
  rw [hE, hc.eq, mul_assoc, exp_half, exp_neg_mul, mul_smul_comm, mul_one, smul_mul_assoc, exp_half] at h2
  refine ⟨r⁻¹, inv_pos.2 hr0, ?_⟩
  have h3 := (Matrix.le_iff.1 h2).smul (a := ((r⁻¹ : ℝ) : ℂ)) (Complex.zero_le_real.2 (inv_pos.2 hr0).le)
  rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr0.ne', Complex.ofReal_one, one_smul] at h3
  exact Matrix.le_iff.2 h3
end order

theorem exp_contC {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] : Continuous (NormedSpace.exp : 𝔸 → 𝔸) := by
  letI : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  exact NormedSpace.exp_continuous

section pos
variable {Λ A₀ J B : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype J] [LinearOrder J] [Fintype B] [DecidableEq B] {N : ℕ}
  {p q' : B → Λ} {s : B → ℝ} {d : B → ℂ × ℂ} {g : Fin N × J → ℝ} {w : Fin N × J → Fin N × J → ℝ}
  {ω : J → A₀ → ℝ} {c0 : FreeAlgebra ℝ (A₀ × A₀)} {ri : Λ → Mat (Λ ×ₗ A₀)} {b q κ₁ v₀ : ℝ} {D : ℕ}

theorem Kin_smul (μ : ℝ) : Kin (A₀ := A₀) p q' (fun β => μ * s β) d g = (μ : ℂ) • Kin p q' s d g := by
  unfold Kin; rw [smul_sum]
  exact sum_congr rfl fun β _ => by rw [Complex.ofReal_mul, mul_smul, smul_neg]

theorem TR_unit [Nonempty Λ] (hs : Sl ω c0 ri b q) (h : Sm p q' s d g w b q κ₁ v₀ D) : IsUnit (TR ω c0 (NormedSpace.exp (Kin (A₀ := A₀) p q' s d g))) := by
  have hb := hs.b1
  obtain ⟨u, u1, u2, u3, u4, u5, u6⟩ := exists_u h one_pos hb
  have hC := Cl_T (A₀ := A₀) h hb u1 u2 u3 u4 (τ := 0) (by simp)
  obtain ⟨R, hR⟩ := Gm_inv hs hC (mm_eq hb N D).le univ
  have h1 := congrArg Prod.snd hR
  have e : (R * Gm ω c0 (T1 p q' s d g w 0) (T2 p q' s d g) 1 univ).2 = R.2 * TR ω c0 (1 * NormedSpace.exp (∑ i, T2 p q' s d g i)) := rfl
  rw [e, one_mul, sum_T2] at h1
  exact ⟨⟨_, R.2, mul_eq_one_comm.1 h1, h1⟩, rfl⟩

theorem w0_pos (hc : Herm c0) : 0 ≤ w0 ω c0 Λ N := by
  rw [w0_eq]
  have e : Qe ω c0 (mic N (univ : Finset Λ).toList) (fun _ => ∅) = ((mic N (univ : Finset Λ).toList).map fun i => gE (Λ := Λ) c0 i.2 * gE c0 i.2).prod := by
    unfold Qe; congr 1
    refine List.map_congr_left fun i _ => ?_
    have : Qo (qE (A₀ := A₀) ω) i ∅ = 1 := by unfold Qo; rw [card_empty, ite_eq_left rfl]
    rw [this, mul_one]
  have hcm : ∀ i j : Fin N × Λ, Commute (gE (Λ := Λ) c0 i.2) (gE c0 j.2) := fun i j => by
    by_cases h : i.2 = j.2
    · show gE (Λ := Λ) c0 i.2 * gE c0 j.2 = gE c0 j.2 * gE c0 i.2; rw [h]
    · exact blk_comm h _ _
  have hH : ∀ l : List (Fin N × Λ), star (l.map fun i => gE (Λ := Λ) c0 i.2).prod = (l.map fun i => gE c0 i.2).prod := fun l => by
    induction l with
    | nil => simp
    | cons i l ih =>
      have h1 : star (gE (Λ := Λ) c0 i.2) = gE c0 i.2 := hc _ _ (car_cB i.2)
      rw [List.map_cons, List.prod_cons, star_mul, ih, h1]
      exact (comm_list' (fun i : Fin N × Λ => gE (Λ := Λ) c0 i.2) l fun j _ => hcm i j).eq.symm
  rw [e, mul_split' _ (fun i : Fin N × Λ => gE (Λ := Λ) c0 i.2) (fun i => gE c0 i.2) fun i j => hcm i j]
  have h := star_mul_self_nonneg ((mic N (univ : Finset Λ).toList).map fun i => gE (Λ := Λ) c0 i.2).prod
  rwa [hH] at h

/-- **The slot operator without sources is positive.** -/
theorem W_pos [Nonempty Λ] (hs : Sl ω c0 ri b q) (h : Sm p q' s d g w b q κ₁ v₀ D) (hc : Herm c0)
    (hg : ∀ k, g (rk k) = g k) (hw : ∀ k l, w l k = -w k l) (hwr : ∀ k l, w (rk k) (rk l) = w k l) : 0 ≤ TR ω c0 (NormedSpace.exp (Kin (A₀ := A₀) p q' s d g)) := by
  let f : ℝ → Mat (Λ ×ₗ A₀) := fun μ => TR ω c0 (NormedSpace.exp ((μ : ℂ) • Kin (A₀ := A₀) p q' s d g))
  have hf : Continuous f := (TRl ω c0 Λ N).continuous.comp (exp_contC.comp ((Complex.continuous_ofReal).smul continuous_const))
  have hH : ∀ μ, (f μ).IsHermitian := fun μ => by
    have h1 := Wop_herm ω hc p q' (fun β => μ * s β) (dt d 0) hg hw hwr
    have e : Wop g w p q' (fun β => μ * s β) (κsl ω c0 N) (dt d 0) = f μ := by
      unfold Wop; rw [sum_Sk, Kin_smul, Complex.ofReal_zero, zero_smul, add_zero]; rfl
    rwa [e] at h1
  have hU : ∀ μ ∈ Set.Icc (0 : ℝ) 1, IsUnit (f μ) := fun μ hμ => by
    have h2 : Sm p q' (fun β => μ * s β) d g w b q κ₁ v₀ D := ⟨h.D1, h.deg, fun β => by
      rw [abs_mul, abs_of_nonneg hμ.1]; exact mul_le_one₀ hμ.2 (abs_nonneg _) (h.s1 β), h.d1, h.g1, h.k0, h.k1, h.v1, h.v2⟩
    have h3 := TR_unit hs h2
    rwa [Kin_smul] at h3
  have key : Set.Icc (0 : ℝ) 1 ⊆ {μ | 0 ≤ f μ} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ((isClosed_Ici.preimage hf).inter isClosed_Icc) ?_ ?_
    · show 0 ≤ TR ω c0 _
      rw [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]; exact w0_pos hc
    · rintro x ⟨hx, hx01⟩ y hy
      obtain ⟨ε, e0, e1⟩ := lower hx (hU x ⟨hx01.1, hx01.2.le⟩)
      have h4 : ∀ᶠ μ in nhdsWithin x (Set.Ioi x), ‖f x - f μ‖ < ε := by
        have h5 : Filter.Tendsto (fun μ => ‖f x - f μ‖) (nhds x) (nhds ‖f x - f x‖) := ((continuous_const.sub hf).norm).tendsto x
        rw [sub_self, norm_zero] at h5
        exact (h5.eventually_lt_const e0).filter_mono nhdsWithin_le_nhds
      obtain ⟨μ, m1, m2⟩ := (h4.and (Ioc_mem_nhdsGT hy)).exists
      refine ⟨μ, ?_, m2⟩
      have h6 := (le_norm ((hH x).sub (hH μ)) m1.le).trans e1
      have h7 := sub_nonneg.2 h6
      rwa [sub_sub_cancel] at h7
  have h1 := key (Set.right_mem_Icc.2 zero_le_one)
  have e : f 1 = TR ω c0 (NormedSpace.exp (Kin p q' s d g)) := by show TR ω c0 (NormedSpace.exp (((1 : ℝ) : ℂ) • _)) = _; rw [Complex.ofReal_one, one_smul]
  rw [← e]; exact h1

/-- **The operator inequality (op) for the evolution through one slot with `N` symmetric time steps, every block, every gauge field, every complex source.**
`W(d) = Wop g w p q' s κ d` is the evolution of the electrons through the slot, `d_b = (u_b, h_b)`, `u_b` the gauge field (`|u_b| = 1`), `h_b` the source.
There are Hermitian `H`, `X` with `W(u, 0) = e^{-H}` and `d/dτ W(u, τ h) = e^{-H/2} X e^{-H/2}` at `τ = 0`, and
`H - E ≥ X - (Ω/2) ∑_b |h_b|² - 2 C ∑_x |v_x|²`, `E = -log ‖W(1, 0)‖` the energy WITHOUT field, `v_x` the sum of the sources at `x`.
`C = CC b κ₁ N D` does not depend on the volume, on the field or on the source, and is quadratic in `κ₁ ≥ q² ∑ |w|`. -/
theorem op_slot [Nonempty Λ] [Nonempty A₀] (hs : Sl ω c0 ri b q) (h : Sm p q' s d g w b q κ₁ v₀ D) (hc : Herm c0)
    {R : Matrix A₀ A₀ ℝ} (hR : R * Rᵀ = 1) (hph : PHsym R c0) (hv : ∀ j β, ∑ α, ω j α * R α β = ω j β)
    (hg0 : ∀ k, 0 < g k) (hg : ∀ k, g (rk k) = g k) (hw : ∀ k l, w l k = -w k l) (hwr : ∀ k l, w (rk k) (rk l) = w k l)
    {ι : Type} (K : ι → Cut p q' s) (cov : ∀ i, ∃ k, (K k).C.side i = 0) :
    ∃ H X : Mat (Λ ×ₗ A₀), H.IsHermitian ∧ X.IsHermitian ∧ NormedSpace.exp (-H) = Wop g w p q' s (κsl ω c0 N) (dt d 0) ∧
      HasDerivAt (fun τ : ℝ => Wop g w p q' s (κsl ω c0 N) (dt d τ)) (NormedSpace.exp (-((1 / 2 : ℂ) • H)) * X * NormedSpace.exp (-((1 / 2 : ℂ) • H))) 0 ∧
      X ≤ ((Real.log ‖Wop g w p q' s (κsl ω c0 N) fun _ => (1, 0)‖ + Om g w / 2 * ∑ i, Complex.normSq (d i).2
        + 2 * (CC b κ₁ N D * ∑ x, ‖vsum p q' d x‖ ^ 2) : ℝ) : ℂ) • (1 : Mat (Λ ×ₗ A₀)) + H := by
  have eW : ∀ τ : ℝ, Wop g w p q' s (κsl ω c0 N) (dt d τ) = TR ω c0 (NormedSpace.exp (Kin p q' s d g + (τ : ℂ) • ∑ x, sig p q' d w x)) := fun τ => by
    unfold Wop TR; rw [sum_Sk]
  have eW0 : Wop g w p q' s (κsl ω c0 N) (dt d 0) = TR ω c0 (NormedSpace.exp (Kin p q' s d g)) := by rw [eW, Complex.ofReal_zero, zero_smul, add_zero]
  obtain ⟨L, hL, hLW⟩ := exists_log (W_pos hs h hc hg hw hwr) (TR_unit hs h)
  have hH : (-L).IsHermitian := hL.neg
  have hHW : NormedSpace.exp (-(-L)) = Wop g w p q' s (κsl ω c0 N) (dt d 0) := by rw [neg_neg, hLW, eW0]
  set S := NormedSpace.exp (-((1 / 2 : ℂ) • -L)) with hS
  set S' := NormedSpace.exp ((1 / 2 : ℂ) • -L) with hS'
  have s1 : S' * S = 1 := exp_mul_neg _
  have s2 : S * S' = 1 := exp_neg_mul _
  have h1 := TR_deriv (ω := ω) (c0 := c0) (p := p) (q' := q') (s := s) (d := d) (g := g) (w := w) ((0 : ℝ) : ℂ)
  have h2 := HasDerivAt.scomp (h := fun u : ℝ => (u : ℂ)) (x := (0 : ℝ)) h1 (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ)))
  have h3 := h2.congr_of_eventuallyEq (f₁ := fun τ : ℝ => Wop g w p q' s (κsl ω c0 N) (dt d τ)) (Filter.Eventually.of_forall fun τ => eW τ)
  obtain ⟨Dd, hDd⟩ : ∃ Dd, HasDerivAt (fun τ : ℝ => Wop g w p q' s (κsl ω c0 N) (dt d τ)) Dd 0 := ⟨_, h3⟩
  have e1 : S * (S' * Dd * S') * S = Dd := by
    rw [asc3, s1, s2, one_mul, mul_one]
  have hX : HasDerivAt (fun τ : ℝ => Wop g w p q' s (κsl ω c0 N) (dt d τ)) (S * (S' * Dd * S') * S) 0 := by rw [e1]; exact hDd
  have hDH : Ddᴴ = Dd := by
    have k1 := hDd.star
    have k2 : (fun τ : ℝ => star (Wop g w p q' s (κsl ω c0 N) (dt d τ))) = fun τ : ℝ => Wop g w p q' s (κsl ω c0 N) (dt d τ) :=
      funext fun τ => (Wop_herm ω hc p q' s (dt d τ) hg hw hwr).eq
    rw [k2] at k1
    exact k1.unique hDd
  have hSH' : S'ᴴ = S' := (Matrix.IsHermitian.exp (herm_half hH)).eq
  refine ⟨-L, S' * Dd * S', hH, ?_, hHW, hX, op_sliced hs h hc hR hph hv hg0 hg hw hwr K cov hH hHW hX⟩
  show (S' * Dd * S')ᴴ = _
  rw [conjTranspose_mul, conjTranspose_mul, hDH, hSH', mul_assoc]
end pos
end EF
