import PairOrder.Core
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Electrons on a finite set of sites, at most one on each site

The electrons are given by their annihilation operators `c (x, s)` (site `x`, spin `s`, `true` = up) with the canonical
anticommutation relations and a vacuum vector. `noDouble c` is the space of all vectors without a doubly
occupied site, `gutz c` the orthogonal projection onto it, `creator c g` the projected creator of one pair
with pair function `g`.
-/

open Finset

namespace PairOrder

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The canonical anticommutation relations and the vacuum. -/
structure Electrons (c : Λ × Bool → H →L[ℂ] H) (vac : H) : Prop where
  anti : ∀ i j, c i * c j + c j * c i = 0
  mixed : ∀ i j, c i * star (c j) + star (c j) * c i = if i = j then 1 else 0
  vac_zero : ∀ i, c i vac = 0
  vac_norm : ‖vac‖ = 1

/-- The occupation number of the mode `i`. -/
noncomputable def occ (c : Λ × Bool → H →L[ℂ] H) (i : Λ × Bool) : H →L[ℂ] H := star (c i) * c i

/-- All vectors without a doubly occupied site. -/
noncomputable def noDouble (c : Λ × Bool → H →L[ℂ] H) : Submodule ℂ H :=
  ⨅ x, LinearMap.ker (occ c (x, true) * occ c (x, false)).toLinearMap

/-- The Gutzwiller projection: the orthogonal projection onto `noDouble c`. -/
noncomputable def gutz [FiniteDimensional ℂ H] (c : Λ × Bool → H →L[ℂ] H) : H →L[ℂ] H :=
  (noDouble c).starProjection

/-- The creator of one pair with pair function `g`, before the projection. -/
noncomputable def rawCreator (c : Λ × Bool → H →L[ℂ] H) (g : Λ → Λ → ℂ) : H →L[ℂ] H :=
  (√2)⁻¹ • ∑ x, ∑ y, g x y • (star (c (x, true)) * star (c (y, false)))

/-- The projected creator of one pair. For symmetric `g` this is the sum over all pairs of sites of
`g x y` times the projected creator of a normalised singlet on `x, y`. -/
noncomputable def creator [FiniteDimensional ℂ H] (c : Λ × Bool → H →L[ℂ] H) (g : Λ → Λ → ℂ) :
    H →L[ℂ] H := gutz c * rawCreator c g * gutz c

/-- The creator of an electron on an empty site. -/
noncomputable def put (c : Λ × Bool → H →L[ℂ] H) (i : Λ × Bool) : H →L[ℂ] H :=
  star (c i) * (1 - occ c (i.1, !i.2))

/-- The projection onto the states in which the site `s` is empty. -/
noncomputable def hole (c : Λ × Bool → H →L[ℂ] H) (s : Λ) : H →L[ℂ] H :=
  (1 - occ c (s, true)) * (1 - occ c (s, false))

section Algebra

variable {c : Λ × Bool → H →L[ℂ] H} {vac : H}

namespace Electrons

variable (he : Electrons c vac)
include he

theorem cc (i j) : c i * c j = -(c j * c i) := eq_neg_of_add_eq_zero_left (he.anti i j)

theorem ss (i j) : star (c i) * star (c j) = -(star (c j) * star (c i)) := by
  have := congrArg star (he.cc j i)
  simpa only [star_mul, star_neg] using this

theorem cs {i j} (h : i ≠ j) : c i * star (c j) = -(star (c j) * c i) :=
  eq_neg_of_add_eq_zero_left (by rw [he.mixed, if_neg h])

theorem sc {i j} (h : i ≠ j) : star (c i) * c j = -(c j * star (c i)) := by
  rw [he.cs h.symm, neg_neg]

theorem cc_self (i) : c i * c i = 0 := by
  have h := he.anti i i
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

theorem ss_self (i) : star (c i) * star (c i) = 0 := by
  rw [← star_mul, he.cc_self, star_zero]

theorem cs_self (i) : c i * star (c i) = 1 - occ c i :=
  eq_sub_of_add_eq (by have := he.mixed i i; rwa [if_pos rfl] at this)

omit he in
theorem star_occ (i) : star (occ c i) = occ c i := by simp [occ]

theorem occ_mul_star (i) : occ c i * star (c i) = star (c i) := by
  rw [occ, mul_assoc, he.cs_self, mul_sub, mul_one, occ, ← mul_assoc, he.ss_self, zero_mul, sub_zero]

theorem star_mul_occ (i) : star (c i) * occ c i = 0 := by
  rw [occ, ← mul_assoc, he.ss_self, zero_mul]

theorem occ_mul_self_c (i) : occ c i * c i = 0 := by
  rw [occ, mul_assoc, he.cc_self, mul_zero]

theorem occ_idem (i) : occ c i * occ c i = occ c i := by
  rw [show occ c i * occ c i = occ c i * star (c i) * c i by rw [mul_assoc]; rfl, he.occ_mul_star]; rfl

theorem occ_comm_c {i j} (h : i ≠ j) : Commute (occ c i) (c j) := by
  change star (c i) * c i * c j = c j * (star (c i) * c i)
  rw [mul_assoc, he.cc i j, mul_neg, ← mul_assoc, he.sc h, neg_mul, neg_neg, mul_assoc]

theorem occ_comm_s {i j} (h : i ≠ j) : Commute (occ c i) (star (c j)) := by
  have := (he.occ_comm_c h).star_star
  rwa [star_occ] at this

theorem occ_comm {i j} (h : i ≠ j) : Commute (occ c i) (occ c j) :=
  (he.occ_comm_s h).mul_right (he.occ_comm_c h)

theorem empt_idem (i) : (1 - occ c i) * (1 - occ c i) = 1 - occ c i := by
  rw [mul_sub, mul_one, sub_mul, one_mul, he.occ_idem, sub_self, sub_zero]

theorem empt_comm {i j} (h : i ≠ j) : Commute (1 - occ c i) (1 - occ c j) :=
  ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (he.occ_comm h)))

omit [Fintype Λ] [CompleteSpace H] he in
theorem bar_ne (i : Λ × Bool) : (i.1, !i.2) ≠ i := by
  intro h; have := congrArg Prod.snd h; simp at this

theorem empt_comm_s {i j} (h : i ≠ j) : Commute (1 - occ c i) (star (c j)) :=
  (Commute.one_left _).sub_left (he.occ_comm_s h)

theorem hole_eq (i : Λ × Bool) : hole c i.1 = (1 - occ c i) * (1 - occ c (i.1, !i.2)) := by
  rcases i with ⟨x, _ | _⟩
  · exact (he.empt_comm (by simp)).eq
  · rfl

theorem put_mul_hole (i) : put c i * hole c i.1 = put c i := by
  have h1 := he.empt_comm (bar_ne i)
  have h2 : star (c i) * (1 - occ c i) = star (c i) := by
    rw [mul_sub, mul_one, he.star_mul_occ, sub_zero]
  rw [he.hole_eq, put, mul_assoc, ← mul_assoc (1 - occ c (i.1, !i.2)), h1.eq, mul_assoc,
    he.empt_idem, ← mul_assoc, h2]

theorem hole_mul_put (i) : hole c i.1 * put c i = 0 := by
  have h1 := he.empt_comm_s (bar_ne i)
  rw [he.hole_eq, put, mul_assoc, ← mul_assoc (1 - occ c (i.1, !i.2)), h1.eq, mul_assoc,
    ← mul_assoc (1 - occ c i), sub_mul, one_mul, he.occ_mul_star, sub_self, zero_mul]

theorem hole_comm_put {s : Λ} {i : Λ × Bool} (h : s ≠ i.1) : Commute (hole c s) (put c i) := by
  have n1 : ∀ b b' : Bool, (s, b) ≠ (i.1, b') := fun b b' e => h (by have := congrArg Prod.fst e; exact this)
  have n2 : ∀ b : Bool, (s, b) ≠ i := fun b e => h (by have := congrArg Prod.fst e; exact this)
  exact ((he.empt_comm_s (n2 _)).mul_right (he.empt_comm (n1 _ _))).mul_left
    ((he.empt_comm_s (n2 _)).mul_right (he.empt_comm (n1 _ _)))

theorem star_hole (s) : star (hole c s) = hole c s := by
  rw [hole, star_mul, star_sub, star_sub, star_one, star_occ, star_occ]
  exact (he.empt_comm (by simp)).eq

theorem hole_idem (s) : hole c s * hole c s = hole c s := by
  have h1 : Commute (1 - occ c (s, true)) (1 - occ c (s, false)) := he.empt_comm (by simp)
  rw [hole, mul_assoc, ← mul_assoc (1 - occ c (s, false)), ← h1.eq, mul_assoc, he.empt_idem,
    ← mul_assoc, he.empt_idem]

/-- Creation and annihilation on different sites anticommute. -/
theorem star_put_mul_put {i j : Λ × Bool} (h : i.1 ≠ j.1) :
    star (put c i) * put c j = -(put c j * star (put c i)) := by
  have hij : i ≠ j := fun e => h (by have := congrArg Prod.fst e; exact this)
  have h1 : (i.1, !i.2) ≠ j := fun e => h (by have := congrArg Prod.fst e; exact this)
  have h2 : (j.1, !j.2) ≠ i := fun e => h (by have := congrArg Prod.fst e; exact this.symm)
  have h3 : (i.1, !i.2) ≠ (j.1, !j.2) := fun e => h (by have := congrArg Prod.fst e; exact this)
  have a1 : Commute (1 - occ c (i.1, !i.2)) (star (c j)) := he.empt_comm_s h1
  have a2 : Commute (1 - occ c (j.1, !j.2)) (c i) :=
    (Commute.one_left _).sub_left (he.occ_comm_c h2)
  have a3 := he.empt_comm h3
  rw [put, put, star_mul, star_star, star_sub, star_one, star_occ]
  set p := 1 - occ c (i.1, !i.2)
  set q := 1 - occ c (j.1, !j.2)
  calc p * c i * (star (c j) * q) = p * (c i * star (c j)) * q := by simp only [mul_assoc]
    _ = -(p * (star (c j) * c i) * q) := by rw [he.cs hij, mul_neg, neg_mul]
    _ = -((p * star (c j)) * (c i * q)) := by simp only [mul_assoc]
    _ = -((star (c j) * p) * (q * c i)) := by rw [a1.eq, a2.eq]
    _ = -(star (c j) * (p * q) * c i) := by simp only [mul_assoc]
    _ = -(star (c j) * q * (p * c i)) := by rw [a3.eq]; simp only [mul_assoc]

theorem normSq_add (i) (v : H) : ‖c i v‖ ^ 2 + ‖star (c i) v‖ ^ 2 = ‖v‖ ^ 2 := by
  have h := he.mixed i i
  rw [if_pos rfl] at h
  rw [← re_inner_star_mul, ← re_inner_mul_star, ← Complex.add_re, ← inner_add_right,
    ← ContinuousLinearMap.add_apply, add_comm, h, ContinuousLinearMap.one_apply]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) v

theorem norm_c_le (i) : ‖c i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    (by linarith [he.normSq_add i v, sq_nonneg ‖star (c i) v‖])

theorem norm_put_le (i) : ‖put c i‖ ≤ 1 := by
  rw [put, ← he.cs_self]
  calc _ ≤ ‖star (c i)‖ * (‖c (i.1, !i.2)‖ * ‖star (c (i.1, !i.2))‖) :=
        (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ 1 * (1 * 1) := by rw [norm_star, norm_star]; gcongr <;> exact he.norm_c_le _
    _ = 1 := by norm_num

end Electrons

end Algebra

end PairOrder
