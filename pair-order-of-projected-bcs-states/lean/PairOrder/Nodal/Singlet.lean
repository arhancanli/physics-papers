import PairOrder.Nodal.Grid
import PairOrder.Projected
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The extra spin and the spin at a site form a singlet

`Two H` is the space of pairs of vectors: an extra spin one half next to the electrons. `sgl c x χ` is the singlet of the
extra spin and an electron put on the empty site `x`; `singOp c z` takes such a singlet away at the site `z`, `occOp c z`
tests whether there is exactly one electron at `z`. This file proves the two hypotheses `h1`, `h2` of the grid lemma.
-/

open Finset

namespace PairOrder

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {c : Λ × Bool → H →L[ℂ] H} {vac : H}

omit [Fintype Λ] [DecidableEq Λ] [CompleteSpace H] in
/-- A contraction. -/
theorem norm_apply_le {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) (v : H) : ‖T v‖ ≤ ‖v‖ :=
  (T.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hT)

theorem star_put (i : Λ × Bool) : star (put c i) = (1 - occ c (i.1, !i.2)) * c i := by
  rw [put, star_mul, star_star, star_sub, star_one, Electrons.star_occ]

namespace Electrons

variable (he : Electrons c vac)
include he

theorem star_put_mul_self (i : Λ × Bool) : star (put c i) * put c i = hole c i.1 := by
  have hqp : Commute (1 - occ c i) (1 - occ c (i.1, !i.2)) := he.empt_comm (bar_ne i).symm
  rw [star_put, put, mul_assoc, ← mul_assoc (c i), he.cs_self, hqp.eq, ← mul_assoc, he.empt_idem, ← hqp.eq,
    he.hole_eq]

theorem star_put_mul_bar (i : Λ × Bool) : star (put c i) * put c (i.1, !i.2) = 0 := by
  have h0 : (1 - occ c (i.1, !i.2)) * star (c (i.1, !i.2)) = 0 := by
    rw [sub_mul, one_mul, he.occ_mul_star, sub_self]
  rw [star_put, put, mul_assoc, ← mul_assoc (c i), he.cs (bar_ne i).symm, neg_mul, mul_neg, mul_assoc, ← mul_assoc,
    h0, zero_mul, neg_zero]

theorem norm_put_apply (i : Λ × Bool) (w : H) : ‖put c i w‖ = ‖hole c i.1 w‖ := by
  have h1 := re_inner_star_mul (put c i) w
  have h2 := re_inner_star_mul (hole c i.1) w
  rw [he.star_put_mul_self] at h1
  rw [he.star_hole, he.hole_idem] at h2
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (h1.symm.trans h2)

theorem put_hole_apply (i : Λ × Bool) (w : H) : put c i (hole c i.1 w) = put c i w := by
  rw [← ContinuousLinearMap.mul_apply, he.put_mul_hole]

/-- Removing one single electron: at most weight one for the two spins together. -/
theorem normSq_star_put_add_le (x : Λ) (w : H) :
    ‖star (put c (x, true)) w‖ ^ 2 + ‖star (put c (x, false)) w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  have n1 : ∀ i v, ‖c i v‖ ≤ ‖v‖ := fun i v => norm_apply_le (he.norm_c_le i) v
  have h1 : ‖star (put c (x, true)) w‖ ≤ ‖star (c (x, false)) w‖ := by
    have e : star (put c (x, true)) = c (x, true) * (c (x, false) * star (c (x, false))) := by
      rw [star_put, he.cs_self]
      exact ((Commute.one_left _).sub_left (he.occ_comm_c (by simp))).eq
    rw [e, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
    exact (n1 _ _).trans (n1 _ _)
  have h2 : ‖star (put c (x, false)) w‖ ≤ ‖c (x, false) w‖ := by
    have e : star (put c (x, false)) = c (x, true) * star (c (x, true)) * c (x, false) := by
      rw [star_put, he.cs_self]; rfl
    have n2 : ∀ i v, ‖star (c i) v‖ ≤ ‖v‖ := fun i v =>
      norm_apply_le (by rw [norm_star]; exact he.norm_c_le i) v
    rw [e, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
    exact (n1 _ _).trans (n2 _ _)
  have h3 := he.normSq_add (x, false) w
  have h4 : ‖star (put c (x, true)) w‖ ^ 2 ≤ ‖star (c (x, false)) w‖ ^ 2 := by gcongr
  have h5 : ‖star (put c (x, false)) w‖ ^ 2 ≤ ‖c (x, false) w‖ ^ 2 := by gcongr
  linarith

end Electrons

namespace Nodal

-- Every complex space is also a real one (real part of the inner product); low priority, so pairs use the sum of the parts.
attribute [local instance low] InnerProductSpace.complexToReal

/-- Electrons together with an extra spin one half. -/
abbrev Two (H : Type*) := PiLp 2 (fun _ : Bool => H)

/-- Four copies. -/
abbrev Four (H : Type*) := PiLp 2 (fun _ : Bool × Bool => H)

omit [CompleteSpace H] in
theorem two_normSq (v : Two H) : ‖v‖ ^ 2 = ‖v true‖ ^ 2 + ‖v false‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_bool]

omit [CompleteSpace H] in
theorem two_inner (u v : Two H) :
    inner ℝ u v = (inner ℂ (u true) (v true)).re + (inner ℂ (u false) (v false)).re := by
  rw [PiLp.inner_apply, Fintype.sum_bool]; rfl

/-- The singlet of the extra spin and an electron put on the empty site `x`. -/
noncomputable def sgl (c : Λ × Bool → H →L[ℂ] H) (x : Λ) (χ : H) : Two H :=
  WithLp.toLp 2 fun b => if b then put c (x, false) χ else -put c (x, true) χ

omit [Fintype Λ] [DecidableEq Λ] in
theorem sgl_true (x : Λ) (χ : H) : sgl c x χ true = put c (x, false) χ := rfl

omit [Fintype Λ] [DecidableEq Λ] in
theorem sgl_false (x : Λ) (χ : H) : sgl c x χ false = -put c (x, true) χ := rfl

/-- Removal of a singlet at the site `z`. -/
noncomputable def singOp (c : Λ × Bool → H →L[ℂ] H) (z : Λ) : Two H →ₗ[ℝ] H where
  toFun v := (√2)⁻¹ • (star (put c (z, false)) (v true) - star (put c (z, true)) (v false))
  map_add' u v := by simp only [PiLp.add_apply, map_add]; module
  map_smul' r v := by
    simp only [PiLp.smul_apply, ContinuousLinearMap.map_smul_of_tower, RingHom.id_apply]; module

/-- Test for exactly one electron at the site `z`. -/
noncomputable def occOp (c : Λ × Bool → H →L[ℂ] H) (z : Λ) : Two H →ₗ[ℝ] Four H where
  toFun v := WithLp.toLp 2 fun b => star (put c (z, b.2)) (v b.1)
  map_add' u v := by ext b; simp only [PiLp.add_apply, map_add]
  map_smul' r v := by ext b; simp only [PiLp.smul_apply, ContinuousLinearMap.map_smul_of_tower, RingHom.id_apply]

omit [Fintype Λ] [DecidableEq Λ] in
theorem occOp_normSq (z : Λ) (v : Two H) : ‖occOp c z v‖ ^ 2
    = (‖star (put c (z, true)) (v true)‖ ^ 2 + ‖star (put c (z, false)) (v true)‖ ^ 2)
      + (‖star (put c (z, true)) (v false)‖ ^ 2 + ‖star (put c (z, false)) (v false)‖ ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]; simp only [Fintype.sum_bool]; rfl

omit [Fintype Λ] [DecidableEq Λ] in
theorem singOp_normSq (z : Λ) (v : Two H) : ‖singOp c z v‖ ^ 2
    = 1 / 2 * ‖star (put c (z, false)) (v true) - star (put c (z, true)) (v false)‖ ^ 2 := by
  change ‖(√2)⁻¹ • (_ : H)‖ ^ 2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

section

variable (he : Electrons c vac)
include he

theorem occOp_le (z : Λ) (v : Two H) : ‖occOp c z v‖ ≤ ‖v‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [occOp_normSq, two_normSq]
  exact add_le_add (he.normSq_star_put_add_le z _) (he.normSq_star_put_add_le z _)

theorem singOp_le (z : Λ) (v : Two H) : ‖singOp c z v‖ ≤ ‖v‖ := by
  have n : ∀ i w, ‖star (put c i) w‖ ≤ ‖w‖ := fun i w =>
    norm_apply_le (by rw [norm_star]; exact he.norm_put_le i) w
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [singOp_normSq, two_normSq]
  have a := norm_sub_le (star (put c (z, false)) (v true)) (star (put c (z, true)) (v false))
  have b := n (z, false) (v true)
  have d := n (z, true) (v false)
  have e : ‖star (put c (z, false)) (v true) - star (put c (z, true)) (v false)‖ ^ 2 ≤ (‖v true‖ + ‖v false‖) ^ 2 := by
    gcongr; linarith
  nlinarith [sq_nonneg (‖v true‖ - ‖v false‖)]

theorem sgl_normSq (x : Λ) (χ : H) : ‖sgl c x χ‖ ^ 2 = 2 * ‖hole c x χ‖ ^ 2 := by
  rw [two_normSq, sgl_true, sgl_false, norm_neg, he.norm_put_apply, he.norm_put_apply]; ring

/-- Hypothesis `h1` of the grid lemma. -/
theorem sgl_overlap (x : Λ) (χ : H) (v : Two H) : inner ℝ v (sgl c x χ) ≤ ‖singOp c x v‖ * ‖sgl c x χ‖ := by
  have adj : ∀ i (a b : H), inner ℂ a (put c i b) = inner ℂ (star (put c i) a) b := fun i a b => by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  set D := star (put c (x, false)) (v true) - star (put c (x, true)) (v false) with hD
  have h1 : inner ℝ v (sgl c x χ) = (inner ℂ D (hole c x χ)).re := by
    rw [two_inner, sgl_true, sgl_false, inner_neg_right, ← he.put_hole_apply (x, false) χ,
      ← he.put_hole_apply (x, true) χ, adj, adj, hD, inner_sub_left, Complex.sub_re, Complex.neg_re]; rfl
  have h2 : ‖D‖ * ‖hole c x χ‖ = ‖singOp c x v‖ * ‖sgl c x χ‖ := by
    have a : ‖D‖ ^ 2 = 2 * ‖singOp c x v‖ ^ 2 := by rw [singOp_normSq]; ring
    have b := sgl_normSq he x χ
    refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, mul_pow, a, b]; ring
  rw [h1, ← h2]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

/-- Hypothesis `h2` of the grid lemma: at every other site the extra spin knows nothing. -/
theorem sgl_other {x z : Λ} (h : x ≠ z) (χ : H) :
    ‖singOp c z (sgl c x χ)‖ ^ 2 = 1 / 4 * ‖occOp c z (sgl c x χ)‖ ^ 2 := by
  have sw : ∀ b b', star (put c (z, b)) (put c (x, b') χ) = -put c (x, b') (star (put c (z, b)) χ) := by
    intro b b'
    have := congrArg (fun T : H →L[ℂ] H => T χ) (he.star_put_mul_put (i := (z, b)) (j := (x, b')) (Ne.symm h))
    simpa only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.neg_apply] using this
  have hN : ∀ b b', ‖put c (x, b') (star (put c (z, b)) χ)‖ = ‖hole c x (star (put c (z, b)) χ)‖ := fun b b' =>
    he.norm_put_apply (x, b') _
  have orth : inner ℂ (put c (x, false) (star (put c (z, false)) χ)) (put c (x, true) (star (put c (z, true)) χ)) = 0 := by
    have sb : star (put c (x, false)) * put c (x, true) = 0 := he.star_put_mul_bar (x, false)
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.mul_apply, sb]; simp
  rw [singOp_normSq, occOp_normSq, sgl_true, sgl_false]
  simp only [map_neg, norm_neg, sw, hN, sub_neg_eq_add]
  have e : ‖-put c (x, false) (star (put c (z, false)) χ) + -put c (x, true) (star (put c (z, true)) χ)‖ ^ 2
      = ‖hole c x (star (put c (z, false)) χ)‖ ^ 2 + ‖hole c x (star (put c (z, true)) χ)‖ ^ 2 := by
    rw [← neg_add, norm_neg, norm_add_sq (𝕜 := ℂ), orth, hN, hN]; simp
  rw [e]; ring

end

end Nodal

end PairOrder
