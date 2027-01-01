import PairOrder.Nodal.Waves

/-!
# A field of singlets cannot live on momenta whose differences miss a part of the zone

The general principle behind the grid lemma, for any set `N` of momenta and any kernel `κ` with `κ x x = 1` whose Fourier
transform vanishes on all differences of `N` (`hN`). Finite sums only, no compactness. The double sum over the sites
`z`, `x` of `κ x z ⟨f x, (Π z - n z / 4) f x⟩` is `(3/4) ∑ ‖f x‖²` for a field of singlets, because the spins at `x ≠ z`
are not correlated with the extra spin, and it is zero for a field with momenta in `N`.
-/

open Finset Complex

namespace PairOrder.Nodal

variable {L : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {c : Site L × Bool → H →L[ℂ] H} {vac : H}

/-- Removal of a singlet, as a complex linear map. -/
noncomputable def singC (c : Site L × Bool → H →L[ℂ] H) (z : Site L) : Two H →ₗ[ℂ] H where
  toFun v := singOp c z v
  map_add' u v := map_add _ u v
  map_smul' r v := by
    change (√2)⁻¹ • (star (put c (z, false)) (r • v true) - star (put c (z, true)) (r • v false))
      = r • (√2)⁻¹ • (star (put c (z, false)) (v true) - star (put c (z, true)) (v false))
    rw [map_smul, map_smul, ← smul_sub, smul_comm]

/-- Test for one electron, as a complex linear map. -/
noncomputable def occC (c : Site L × Bool → H →L[ℂ] H) (z : Site L) : Two H →ₗ[ℂ] Four H where
  toFun v := occOp c z v
  map_add' u v := map_add _ u v
  map_smul' r v := by
    ext b
    change star (put c (z, b.2)) (r • v b.1) = r • star (put c (z, b.2)) (v b.1)
    rw [map_smul]

/-- The form of the site `z`. -/
noncomputable def formC (c : Site L × Bool → H →L[ℂ] H) (z : Site L) (u v : Two H) : ℂ :=
  inner ℂ (singC c z u) (singC c z v) - 1 / 4 * inner ℂ (occC c z u) (occC c z v)

theorem formC_self (z : Site L) (v : Two H) : formC c z v v = ((‖singOp c z v‖ ^ 2 - 1 / 4 * ‖occOp c z v‖ ^ 2 : ℝ) : ℂ) := by
  rw [formC, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]; push_cast; rfl

theorem formC_add (z : Site L) (u v : Two H) :
    formC c z (u + v) (u + v) = formC c z u u + (formC c z (u + v) v + formC c z v u) := by
  simp only [formC, map_add, inner_add_left, inner_add_right]; ring

theorem formC_sum (z : Site L) (N : Finset (Site L)) (w : Site L → ℂ) (h : Site L → Two H) :
    formC c z (∑ q ∈ N, w q • h q) (∑ q ∈ N, w q • h q)
      = ∑ q ∈ N, ∑ q' ∈ N, (starRingEnd ℂ (w q) * w q') * formC c z (h q) (h q') := by
  have e : ∀ {E : Type _} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (T : Two H →ₗ[ℂ] E),
      inner ℂ (T (∑ q ∈ N, w q • h q)) (T (∑ q ∈ N, w q • h q))
        = ∑ q ∈ N, ∑ q' ∈ N, (starRingEnd ℂ (w q) * w q') * inner ℂ (T (h q)) (T (h q')) := by
    intro E _ _ T
    rw [map_sum, sum_inner]
    refine sum_congr rfl fun q _ => ?_
    rw [inner_sum]
    exact sum_congr rfl fun q' _ => by rw [map_smul, map_smul, inner_smul_left, inner_smul_right, mul_assoc]
  rw [formC, e, e, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun q' _ => by rw [formC]; ring

section

variable (he : Electrons c vac)
include he

theorem norm_formC_le (z : Site L) (u v : Two H) : ‖formC c z u v‖ ≤ 5 / 4 * (‖u‖ * ‖v‖) := by
  have a : ‖inner ℂ (singC c z u) (singC c z v)‖ ≤ ‖u‖ * ‖v‖ := (norm_inner_le_norm _ _).trans
    (mul_le_mul (singOp_le he z u) (singOp_le he z v) (norm_nonneg _) (norm_nonneg _))
  have b : ‖inner ℂ (occC c z u) (occC c z v)‖ ≤ ‖u‖ * ‖v‖ := (norm_inner_le_norm _ _).trans
    (mul_le_mul (occOp_le he z u) (occOp_le he z v) (norm_nonneg _) (norm_nonneg _))
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]; norm_num; linarith

/-- At its own site a singlet has the value three quarters. -/
theorem sgl_own (x : Site L) (χ : H) : ‖singOp c x (sgl c x χ)‖ ^ 2 - 1 / 4 * ‖occOp c x (sgl c x χ)‖ ^ 2
    = 3 / 4 * ‖sgl c x χ‖ ^ 2 := by
  have ap : ∀ i, star (put c i) (put c i χ) = hole c i.1 χ := fun i =>
    congrArg (fun T : H →L[ℂ] H => T χ) (he.star_put_mul_self i)
  have a1 : star (put c (x, false)) (put c (x, false) χ) = hole c x χ := ap (x, false)
  have a2 : star (put c (x, true)) (put c (x, true) χ) = hole c x χ := ap (x, true)
  have b1 : star (put c (x, true)) (put c (x, false) χ) = 0 := by
    simpa using congrArg (fun T : H →L[ℂ] H => T χ) (he.star_put_mul_bar (x, true))
  have b2 : star (put c (x, false)) (put c (x, true) χ) = 0 := by
    simpa using congrArg (fun T : H →L[ℂ] H => T χ) (he.star_put_mul_bar (x, false))
  rw [singOp_normSq, occOp_normSq, sgl_normSq he, sgl_true, sgl_false, map_neg, map_neg, a1, a2, b1, b2]
  have e : hole c x χ - -hole c x χ = (2 : ℂ) • hole c x χ := by module
  rw [e, norm_smul, neg_zero, norm_zero, norm_neg, Complex.norm_ofNat]; ring

/-- **The general principle.** -/
theorem singlet_kernel (hL : 0 < L) (χ : Site L → H) (κ : Site L → Site L → ℝ) {K : ℝ} (h1 : ∀ x, κ x x = 1)
    (hK : ∀ x, ∑ z, |κ x z| ≤ K) (N : Finset (Site L))
    (hN : ∀ q ∈ N, ∀ q' ∈ N, ∀ z, ∑ x, (κ x z : ℂ) * (starRingEnd ℂ (wave q x) * wave q' x) = 0) :
    ∑ y, ‖sgl c y (χ y)‖ ^ 2 ≤ 15 * K ^ 2 * ∑ q with q ∉ N, ‖hat (fun y => sgl c y (χ y)) q‖ ^ 2 := by
  rcases isEmpty_or_nonempty (Site L) with hem | ⟨⟨x₀⟩⟩
  · simp
  have K1 : 1 ≤ K := by
    refine le_trans ?_ (hK x₀)
    have := single_le_sum (f := fun z => |κ x₀ z|) (fun z _ => abs_nonneg _) (mem_univ x₀)
    simpa [h1] using this
  set f : Site L → Two H := fun y => sgl c y (χ y) with hf
  set ζ : Site L → Two H := fun x => ∑ q ∈ N, wave q x • hat f q with hζ
  set ρ : Site L → Two H := fun x => ∑ q, wave q x • (if q ∈ N then 0 else hat f q) with hρ
  have sp : ∀ x, f x = ζ x + ρ x := by
    intro x
    rw [← inversion hL f x, hζ, hρ]
    simp only [smul_ite, smul_zero]
    rw [← sum_filter_add_sum_filter_not univ (fun q => q ∈ N) (fun q => wave q x • hat f q), sum_ite, sum_const_zero, zero_add]
    congr 1; exact sum_congr (by ext; simp) fun _ _ => rfl
  have nρ : ∑ x, ‖ρ x‖ ^ 2 = ∑ q with q ∉ N, ‖hat f q‖ ^ 2 := by
    rw [hρ, parseval' hL, sum_filter]
    exact sum_congr rfl fun q _ => by by_cases h : q ∈ N <;> simp [h]
  have z0 : ∑ z, ∑ x, (κ x z : ℂ) * formC c z (ζ x) (ζ x) = 0 := by
    refine sum_eq_zero fun z _ => ?_
    have e : ∀ x, (κ x z : ℂ) * formC c z (ζ x) (ζ x)
        = ∑ q ∈ N, ∑ q' ∈ N, ((κ x z : ℂ) * (starRingEnd ℂ (wave q x) * wave q' x)) * formC c z (hat f q) (hat f q') := by
      intro x; rw [hζ, formC_sum, mul_sum]
      exact sum_congr rfl fun q _ => by rw [mul_sum]; exact sum_congr rfl fun q' _ => by ring
    simp only [e]
    rw [sum_comm]; refine sum_eq_zero fun q hq => ?_
    rw [sum_comm]; refine sum_eq_zero fun q' hq' => ?_
    rw [← sum_mul, hN q hq q' hq' z, zero_mul]
  have z1 : ∑ z, ∑ x, (κ x z : ℂ) * formC c z (f x) (f x) = ((3 / 4 * ∑ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    have e : ∀ z, ∑ x, (κ x z : ℂ) * formC c z (f x) (f x) = ((3 / 4 * ‖f z‖ ^ 2 : ℝ) : ℂ) := by
      intro z
      rw [sum_eq_single z]
      · rw [h1, formC_self, sgl_own he]; push_cast; ring
      · intro x _ hx; rw [formC_self, sgl_other he hx, sub_self, ofReal_zero, mul_zero]
      · simp
    simp only [e]; rw [← ofReal_sum, mul_sum]
  have z2 : ((3 / 4 * ∑ x, ‖f x‖ ^ 2 : ℝ) : ℂ) = ∑ z, ∑ x, (κ x z : ℂ) * (formC c z (f x) (ρ x) + formC c z (ρ x) (ζ x)) := by
    rw [← z1, ← sub_eq_zero, ← sum_sub_distrib]
    rw [← z0]; refine sum_congr rfl fun z _ => ?_
    rw [← sum_sub_distrib]; refine sum_congr rfl fun x _ => ?_
    rw [sp x, formC_add]; ring
  have z3 : 3 / 4 * ∑ x, ‖f x‖ ^ 2 ≤ ∑ x, K * (5 / 2 * (‖f x‖ * ‖ρ x‖) + 5 / 4 * ‖ρ x‖ ^ 2) := by
    have a := congrArg norm z2
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at a
    rw [a, sum_comm]
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => (norm_sum_le _ _).trans ?_)
    have b : ∀ z, ‖(κ x z : ℂ) * (formC c z (f x) (ρ x) + formC c z (ρ x) (ζ x))‖
        ≤ |κ x z| * (5 / 2 * (‖f x‖ * ‖ρ x‖) + 5 / 4 * ‖ρ x‖ ^ 2) := by
      intro z
      rw [norm_mul, norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have n : ‖ζ x‖ ≤ ‖f x‖ + ‖ρ x‖ := by
        rw [show ζ x = f x - ρ x by rw [sp x]; abel]; exact norm_sub_le _ _
      refine (norm_add_le _ _).trans ((add_le_add (norm_formC_le he z _ _) (norm_formC_le he z _ _)).trans ?_)
      nlinarith [norm_nonneg (ρ x), mul_le_mul_of_nonneg_left n (norm_nonneg (ρ x))]
    refine (sum_le_sum fun z _ => b z).trans ?_
    rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hK x) (by positivity)
  have z4 : ∀ x, K * (5 / 2 * (‖f x‖ * ‖ρ x‖) + 5 / 4 * ‖ρ x‖ ^ 2) ≤ 3 / 8 * ‖f x‖ ^ 2 + 65 / 12 * K ^ 2 * ‖ρ x‖ ^ 2 := by
    intro x
    nlinarith [sq_nonneg (3 * ‖f x‖ - 10 * (K * ‖ρ x‖)), mul_nonneg (mul_nonneg (by linarith : 0 ≤ K) (by linarith : 0 ≤ K - 1)) (sq_nonneg ‖ρ x‖)]
  have z5 := z3.trans (sum_le_sum fun x _ => z4 x)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, nρ] at z5
  have p : 0 ≤ K ^ 2 * ∑ q with q ∉ N, ‖hat f q‖ ^ 2 := by positivity
  nlinarith

end

end PairOrder.Nodal
