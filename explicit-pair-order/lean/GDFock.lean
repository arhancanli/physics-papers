import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Basic.Sign.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# letters, pair operators, and the commutator `[A, A⁺] = (1/2)|w|² - D`

`Λ` is a finite linearly ordered set of letters (the order is the order of the factors in the time-ordered product).
The antisymmetric Fock space over `Λ` is realised as the real functions on finite subsets of `Λ`.
`m u > 0` is the weight of the letter `u` (`g_k` in the paper), a subset `ξ` has weight `∏ u ∈ ξ, m u`.
-/

open Finset

noncomputable section

namespace GD

/-- Functions on finite subsets of the set of letters. -/
abbrev Fock (Λ : Type*) := Finset Λ → ℝ

section CAR
variable {Λ : Type*} [LinearOrder Λ]

/-- Number of letters of `ξ` before `u`. -/
def below (u : Λ) (ξ : Finset Λ) : ℕ := (ξ.filter (· < u)).card

/-- Number of letters of `ξ` strictly between `u` and `v`. -/
def between (u v : Λ) (ξ : Finset Λ) : ℕ := (ξ.filter fun x => u < x ∧ x < v).card

/-- The sign of the letter `u` relative to the list `ξ`. -/
def sg (u : Λ) (ξ : Finset Λ) : ℝ := (-1) ^ below u ξ

theorem sg_sq (u : Λ) (ξ : Finset Λ) : sg u ξ * sg u ξ = 1 := by
  unfold sg; rw [← mul_pow]; norm_num

theorem sg_insert {u v : Λ} {ξ : Finset Λ} (h : v ∉ ξ) :
    sg u (insert v ξ) = if v < u then - sg u ξ else sg u ξ := by
  unfold sg below
  rw [filter_insert]
  split_ifs with h1
  · rw [card_insert_of_notMem (by simp [h]), pow_succ]; ring
  · rfl

theorem sg_erase {u v : Λ} {ξ : Finset Λ} (h : v ∈ ξ) :
    sg u (ξ.erase v) = if v < u then - sg u ξ else sg u ξ := by
  have h1 := sg_insert (u := u) (notMem_erase v ξ)
  rw [insert_erase h] at h1
  split_ifs at h1 ⊢ <;> linarith

theorem below_split {u v : Λ} (h : u < v) (ξ : Finset Λ) :
    below v ξ = below u ξ + (if u ∈ ξ then 1 else 0) + between u v ξ := by
  unfold below between
  rw [card_filter, card_filter, card_filter, ← sum_ite_eq' ξ u (fun _ => 1), ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases lt_trichotomy x u with h1 | rfl | h1
  · simp [h1, h1.trans h, h1.ne, h1.not_gt]
  · simp [h]
  · simp [h1, h1.not_gt, h1.ne']

/-- Creation of a letter. -/
def cr (u : Λ) : Module.End ℝ (Fock Λ) where
  toFun f ξ := if u ∈ ξ then sg u ξ * f (ξ.erase u) else 0
  map_add' f g := by funext ξ; by_cases h : u ∈ ξ <;> simp [h, mul_add]
  map_smul' c f := by funext ξ; by_cases h : u ∈ ξ <;> simp [h]; ring

/-- Annihilation of a letter. -/
def an (u : Λ) : Module.End ℝ (Fock Λ) where
  toFun f ξ := if u ∈ ξ then 0 else sg u ξ * f (insert u ξ)
  map_add' f g := by funext ξ; by_cases h : u ∈ ξ <;> simp [h, mul_add]
  map_smul' c f := by funext ξ; by_cases h : u ∈ ξ <;> simp [h]; ring

theorem cr_apply (u : Λ) (f : Fock Λ) (ξ : Finset Λ) :
    cr u f ξ = if u ∈ ξ then sg u ξ * f (ξ.erase u) else 0 := rfl

theorem an_apply (u : Λ) (f : Fock Λ) (ξ : Finset Λ) :
    an u f ξ = if u ∈ ξ then 0 else sg u ξ * f (insert u ξ) := rfl

theorem cr_cr (u v : Λ) : cr u * cr v = - (cr v * cr u) := by
  ext f ξ
  simp only [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, cr_apply]
  by_cases hu : u ∈ ξ <;> by_cases hv : v ∈ ξ
  · rcases lt_trichotomy u v with h | rfl | h
    · simp [hu, hv, h.ne, h.ne', sg_erase, h, h.not_gt, erase_right_comm (a := u) (b := v)]; ring
    · simp
    · simp [hu, hv, h.ne, h.ne', sg_erase, h, h.not_gt, erase_right_comm (a := u) (b := v)]; ring
  · simp [hv]
  · simp [hu]
  · simp [hu, hv]

theorem an_an (u v : Λ) : an u * an v = - (an v * an u) := by
  ext f ξ
  simp only [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, an_apply]
  by_cases hu : u ∈ ξ <;> by_cases hv : v ∈ ξ
  · simp [hu, hv]
  · simp [hu]
  · simp [hv]
  · rcases lt_trichotomy u v with h | rfl | h
    · simp [hu, hv, h.ne, h.ne', sg_insert, h, h.not_gt, Finset.insert_comm u v]; ring
    · simp
    · simp [hu, hv, h.ne, h.ne', sg_insert, h, h.not_gt, Finset.insert_comm u v]; ring

theorem an_cr (u v : Λ) : an u * cr v = (if u = v then 1 else 0) - cr v * an u := by
  ext f ξ
  rcases eq_or_ne u v with rfl | huv
  · simp only [Module.End.mul_apply, LinearMap.sub_apply, Pi.sub_apply, cr_apply, an_apply,
      ite_true, Module.End.one_apply]
    by_cases hu : u ∈ ξ
    · have h1 : sg u ξ * (sg u ξ * f ξ) = f ξ := by rw [← mul_assoc, sg_sq, one_mul]
      simp [hu, sg_erase, h1]
    · have h1 : sg u ξ * (sg u ξ * f ξ) = f ξ := by rw [← mul_assoc, sg_sq, one_mul]
      simp [hu, sg_insert, h1]
  · simp only [Module.End.mul_apply, LinearMap.sub_apply, Pi.sub_apply, cr_apply, an_apply,
      ite_eq_right huv, LinearMap.zero_apply, Pi.zero_apply]
    by_cases hu : u ∈ ξ
    · by_cases hv : v ∈ ξ <;> simp [hu, hv, huv]
    · by_cases hv : v ∈ ξ
      · have h1 : (insert u ξ).erase v = insert u (ξ.erase v) := erase_insert_of_ne huv
        rcases lt_or_gt_of_ne huv with h | h
        · simp [hu, hv, huv, huv.symm, h1, sg_insert, sg_erase, h, h.not_gt]; ring
        · simp [hu, hv, huv, huv.symm, h1, sg_insert, sg_erase, h, h.not_gt]; ring
      · simp [hu, hv, huv.symm]

end CAR

/-! ## Algebra from the anticommutation relations -/

section Algebra
variable {Λ R : Type*} [Fintype Λ] [DecidableEq Λ] [Ring R] [Algebra ℝ R] (c d : Λ → R) (m : Λ → ℝ)

theorem comm_pair_single (hcd : ∀ u v, c u * d v = (if u = v then 1 else 0) - d v * c u)
    (w : Λ → Λ → ℝ) (hw : ∀ u v, w u v = - w v u) (y : Λ) :
    ((1 / 2 : ℝ) • ∑ u, ∑ v, (m u * m v * w u v) • (c v * c u)) * d y
      - d y * ((1 / 2 : ℝ) • ∑ u, ∑ v, (m u * m v * w u v) • (c v * c u))
      = m y • ∑ v, (w y v * m v) • c v := by
  have h1 : ∀ u v, c v * c u * d y - d y * (c v * c u)
      = (if u = y then c v else 0) - (if v = y then c u else 0) := by
    intro u v
    have e1 : c v * c u * d y = c v * (c u * d y) := mul_assoc _ _ _
    have e2 : d y * (c v * c u) = (if v = y then 1 else 0) * c u - c v * d y * c u := by
      rw [hcd v y]; noncomm_ring
    rw [e1, e2, hcd u y]
    split_ifs <;> noncomm_ring
  have h2 : ((1 / 2 : ℝ) • ∑ u, ∑ v, (m u * m v * w u v) • (c v * c u)) * d y
      - d y * ((1 / 2 : ℝ) • ∑ u, ∑ v, (m u * m v * w u v) • (c v * c u))
      = (1 / 2 : ℝ) • ∑ u, ∑ v, (m u * m v * w u v) •
        ((if u = y then c v else 0) - (if v = y then c u else 0)) := by
    simp only [← h1, smul_mul_assoc, mul_smul_comm, sum_mul, mul_sum, ← smul_sub, ← sum_sub_distrib]
  rw [h2]
  have h3 : ∑ u, ∑ v, (m u * m v * w u v) • ((if u = y then c v else 0) - (if v = y then c u else 0))
      = ∑ v, (m y * m v * w y v) • c v - ∑ u, (m u * m y * w u y) • c u := by
    simp only [smul_sub, sum_sub_distrib, smul_ite, smul_zero]
    congr 1
    · rw [sum_comm]; simp
    · simp
  rw [h3, ← sum_sub_distrib, smul_sum, smul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← sub_smul, smul_smul, smul_smul, hw v y]
  congr 1; ring

theorem car_commutator (hcd : ∀ u v, c u * d v = (if u = v then 1 else 0) - d v * c u)
    (w w' : Λ → Λ → ℝ) (hw : ∀ u v, w u v = - w v u) (hw' : ∀ u v, w' u v = - w' v u) :
    ((1 / 2 : ℝ) • ∑ u, ∑ v, (m u * m v * w u v) • (c v * c u)) *
        ((1 / 2 : ℝ) • ∑ x, ∑ y, w' x y • (d x * d y))
      - ((1 / 2 : ℝ) • ∑ x, ∑ y, w' x y • (d x * d y)) *
        ((1 / 2 : ℝ) • ∑ u, ∑ v, (m u * m v * w u v) • (c v * c u))
      = ((1 / 2 : ℝ) * ∑ u, ∑ v, m u * m v * w u v * w' u v) • (1 : R)
        - ∑ x, ∑ v, (m v * ∑ y, w' x y * m y * w v y) • (d x * c v) := by
  set A : R := (1 / 2 : ℝ) • ∑ u, ∑ v, (m u * m v * w u v) • (c v * c u) with hA
  let e : Λ → R := fun y => ∑ v, (w y v * m v) • c v
  have hAd : ∀ y, A * d y - d y * A = m y • e y := comm_pair_single c d m hcd w hw
  have hed : ∀ x y, e x * d y = (w x y * m y) • (1 : R) - d y * e x := by
    intro x y
    simp only [e, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, hcd, smul_sub, sum_sub_distrib]
    congr 1
    simp
  have h1 : A * ((1 / 2 : ℝ) • ∑ x, ∑ y, w' x y • (d x * d y))
      - ((1 / 2 : ℝ) • ∑ x, ∑ y, w' x y • (d x * d y)) * A
      = (1 / 2 : ℝ) • ∑ x, ∑ y, w' x y • ((A * d x - d x * A) * d y + d x * (A * d y - d y * A)) := by
    simp only [smul_mul_assoc, mul_smul_comm, sum_mul, mul_sum, ← smul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    congr 1
    noncomm_ring
  have h2 : ∀ x y, w' x y • ((A * d x - d x * A) * d y + d x * (A * d y - d y * A))
      = (m x * m y * w x y * w' x y) • (1 : R) + (w' y x * m x) • (d y * e x)
        + (w' x y * m y) • (d x * e y) := by
    intro x y
    rw [hAd, hAd, smul_mul_assoc, mul_smul_comm, hed, hw' y x]
    module
  have h3 : ∑ x, ∑ y, (w' y x * m x) • (d y * e x) = ∑ x, ∑ y, (w' x y * m y) • (d x * e y) :=
    sum_comm
  have h4 : ∑ x, ∑ y, (w' x y * m y) • (d x * e y)
      = - ∑ x, ∑ v, (m v * ∑ y, w' x y * m y * w v y) • (d x * c v) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [e, mul_sum, mul_smul_comm, smul_sum, smul_smul, sum_smul]
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← neg_smul, hw y v]
    congr 1; ring
  rw [h1]
  simp only [h2, sum_add_distrib]
  have h5 : ∑ x, ∑ y, (m x * m y * w x y * w' x y) • (1 : R)
      = (∑ x, ∑ y, m x * m y * w x y * w' x y) • (1 : R) := by simp only [sum_smul]
  rw [h3, h4, h5]
  generalize ∑ x, ∑ v, (m v * ∑ y, w' x y * m y * w v y) • (d x * c v) = X
  module

end Algebra

/-! ## The pair operators -/

section Pair
variable {Λ : Type*} [Fintype Λ] [LinearOrder Λ] (m : Λ → ℝ)

/-- `(A⁺ f)(ξ) = ∑_{u<v in ξ} (-1)^(number of letters of ξ strictly between u and v) w(u,v) f(ξ \ {u,v})`. -/
def pairCreate (w : Λ → Λ → ℝ) (f : Fock Λ) (ξ : Finset Λ) : ℝ :=
  ∑ u, ∑ v, if u < v ∧ u ∈ ξ ∧ v ∈ ξ then (-1) ^ between u v ξ * w u v * f ((ξ.erase u).erase v) else 0

/-- `(A f)(ξ) = ∑_{u<v not in ξ} (-1)^(...) m_u m_v w(u,v) f(ξ ∪ {u,v})`. -/
def pairAnnihilate (w : Λ → Λ → ℝ) (f : Fock Λ) (ξ : Finset Λ) : ℝ :=
  ∑ u, ∑ v, if u < v ∧ u ∉ ξ ∧ v ∉ ξ then
    (-1) ^ between u v ξ * (m u * m v * w u v) * f (insert u (insert v ξ)) else 0

/-- The pair creation operator. -/
def Ap (w : Λ → Λ → ℝ) : Module.End ℝ (Fock Λ) :=
  (1 / 2 : ℝ) • ∑ u, ∑ v, w u v • (cr u * cr v)

/-- The pair annihilation operator. -/
def Am (w : Λ → Λ → ℝ) : Module.End ℝ (Fock Λ) :=
  (1 / 2 : ℝ) • ∑ u, ∑ v, (m u * m v * w u v) • (an v * an u)

/-- Second quantisation of the integral operator with kernel `K` on `L²(Λ, m)`. -/
def dGamma (K : Λ → Λ → ℝ) : Module.End ℝ (Fock Λ) :=
  ∑ x, ∑ v, (m v * K x v) • (cr x * an v)

/-- The kernel of `w wᵀ` on `L²(Λ, m)`. -/
def wwT (w : Λ → Λ → ℝ) (x v : Λ) : ℝ := ∑ y, w x y * m y * w v y

/-- `|w|² = ∑_{u,v} m_u m_v w(u,v)²`. -/
def wnorm (w : Λ → Λ → ℝ) : ℝ := ∑ u, ∑ v, m u * m v * w u v ^ 2

/-- The weight of a list. -/
def wt (ξ : Finset Λ) : ℝ := ∏ u ∈ ξ, m u

/-- The inner product of `L²` of lists. -/
def ip (f g : Fock Λ) : ℝ := ∑ ξ, wt m ξ * f ξ * g ξ

omit [Fintype Λ] in
theorem half_sum_symm [Fintype Λ] (F : Λ → Λ → ℝ) (hs : ∀ u v, F u v = F v u) (hd : ∀ u, F u u = 0) :
    (1 / 2 : ℝ) * ∑ u, ∑ v, F u v = ∑ u, ∑ v, if u < v then F u v else 0 := by
  have h1 : ∑ u, ∑ v, F u v = (∑ u, ∑ v, if u < v then F u v else 0)
      + ∑ u, ∑ v, if v < u then F u v else 0 := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rcases lt_trichotomy u v with h | rfl | h
    · simp [h, h.not_gt]
    · simp [hd]
    · simp [h, h.not_gt]
  have h2 : (∑ u, ∑ v, if v < u then F u v else 0) = ∑ u, ∑ v, if u < v then F u v else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [hs]
  rw [h1, h2]; ring

/-- `Ap w` is the explicit pair creation operator. -/
theorem Ap_apply (w : Λ → Λ → ℝ) (hw : ∀ u v, w u v = - w v u) (f : Fock Λ) (ξ : Finset Λ) :
    Ap w f ξ = pairCreate w f ξ := by
  have h1 : Ap w f ξ = (1 / 2 : ℝ) * ∑ u, ∑ v, w u v * (cr u * cr v) f ξ := by
    simp [Ap, LinearMap.sum_apply, Finset.sum_apply]
  rw [h1, half_sum_symm]
  · unfold pairCreate
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases h : u < v
    · by_cases hu : u ∈ ξ <;> by_cases hv : v ∈ ξ
      · have h2 : sg u ξ * sg v (ξ.erase u) = (-1) ^ between u v ξ := by
          rw [sg_erase hu, ite_eq_left h]
          have h3 : sg v ξ = - (sg u ξ * (-1) ^ between u v ξ) := by
            unfold sg; rw [below_split h, ite_eq_left hu]; ring
          rw [h3]
          have := sg_sq u ξ
          linear_combination ((-1) ^ between u v ξ) * this
        simp only [h, hu, hv, Module.End.mul_apply, cr_apply, mem_erase, h.ne', ne_eq,
          not_false_eq_true, and_self, ite_true]
        rw [← h2]; ring
      · simp [h, hu, hv, cr_apply]
      · simp [h, hu, cr_apply]
      · simp [h, hu, cr_apply]
    · simp [h]
  · intro u v
    rw [cr_cr u v, hw u v]; simp only [LinearMap.neg_apply, Pi.neg_apply]; ring
  · intro u
    have : w u u = 0 := by have := hw u u; linarith
    simp [this]

/-- `Am m w` is the explicit pair annihilation operator. -/
theorem Am_apply (w : Λ → Λ → ℝ) (hw : ∀ u v, w u v = - w v u) (f : Fock Λ) (ξ : Finset Λ) :
    Am m w f ξ = pairAnnihilate m w f ξ := by
  have h1 : Am m w f ξ = (1 / 2 : ℝ) * ∑ u, ∑ v, (m u * m v * w u v) * (an v * an u) f ξ := by
    simp [Am, LinearMap.sum_apply, Finset.sum_apply]
  rw [h1, half_sum_symm]
  · unfold pairAnnihilate
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases h : u < v
    · by_cases hu : u ∈ ξ <;> by_cases hv : v ∈ ξ
      · simp [h, hu, hv, an_apply]
      · simp [h, hu, an_apply]
      · simp [h, hv, an_apply]
      · have h2 : sg v ξ * sg u (insert v ξ) = (-1) ^ between u v ξ := by
          rw [sg_insert hv, ite_eq_right h.not_gt]
          have h3 : sg v ξ = sg u ξ * (-1) ^ between u v ξ := by
            unfold sg; rw [below_split h, ite_eq_right hu]; ring
          rw [h3]
          have := sg_sq u ξ
          linear_combination ((-1) ^ between u v ξ) * this
        simp only [h, hu, hv, Module.End.mul_apply, an_apply, mem_insert, h.ne, not_false_eq_true,
          and_self, ite_true, ite_false, or_self]
        rw [← h2]; ring
    · simp [h]
  · intro u v
    rw [an_an v u, hw u v]; simp only [LinearMap.neg_apply, Pi.neg_apply]; ring
  · intro u
    have : w u u = 0 := by have := hw u u; linarith
    simp [this]

/-! ### Adjoints -/

theorem ip_comm (f g : Fock Λ) : ip m f g = ip m g f := by
  unfold ip; exact sum_congr rfl fun ξ _ => by ring

theorem ip_add_right (f g h : Fock Λ) : ip m f (g + h) = ip m f g + ip m f h := by
  simp [ip, mul_add, sum_add_distrib]

theorem ip_smul_right (c : ℝ) (f g : Fock Λ) : ip m f (c • g) = c * ip m f g := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, mul_sum]; exact sum_congr rfl fun ξ _ => by ring

/-- The inner product as a bilinear map. -/
def ipB : Fock Λ →ₗ[ℝ] Fock Λ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (ip m)
    (fun f g h => by rw [ip_comm, ip_add_right, ip_comm m h f, ip_comm m h g])
    (fun c f g => by rw [ip_comm, ip_smul_right, ip_comm m g f, smul_eq_mul])
    (ip_add_right m) (fun c f g => by rw [ip_smul_right, smul_eq_mul])

@[simp] theorem ipB_apply (f g : Fock Λ) : ipB m f g = ip m f g := rfl

theorem ip_self_nonneg (hm : ∀ u, 0 ≤ m u) (f : Fock Λ) : 0 ≤ ip m f f := by
  refine sum_nonneg fun ξ _ => ?_
  rw [mul_assoc]
  exact mul_nonneg (prod_nonneg fun u _ => hm u) (mul_self_nonneg _)

theorem ip_self_pos (hm : ∀ u, 0 < m u) (f : Fock Λ) (hf : f ≠ 0) : 0 < ip m f f := by
  obtain ⟨ξ, hξ⟩ := Function.ne_iff.1 hf
  refine sum_pos' (fun ξ _ => ?_) ⟨ξ, mem_univ _, ?_⟩
  · rw [mul_assoc]; exact mul_nonneg (prod_nonneg fun u _ => (hm u).le) (mul_self_nonneg _)
  · rw [mul_assoc]; exact mul_pos (prod_pos fun u _ => hm u) (mul_self_pos.2 hξ)

theorem ip_cr (u : Λ) (f g : Fock Λ) : ip m (cr u f) g = m u * ip m f (an u g) := by
  have h1 : ip m (cr u f) g
      = ∑ ξ ∈ univ.filter (fun ξ : Finset Λ => u ∈ ξ), wt m ξ * (sg u ξ * f (ξ.erase u)) * g ξ := by
    rw [sum_filter]; unfold ip
    refine sum_congr rfl fun ξ _ => ?_
    rw [cr_apply]; split_ifs <;> simp
  have h2 : m u * ip m f (an u g)
      = ∑ ξ ∈ univ.filter (fun ξ : Finset Λ => u ∉ ξ), m u * wt m ξ * f ξ * (sg u ξ * g (insert u ξ)) := by
    rw [sum_filter]; unfold ip; rw [mul_sum]
    refine sum_congr rfl fun ξ _ => ?_
    rw [an_apply]; split_ifs with h
    · simp
    · ring
  rw [h1, h2]
  refine sum_nbij' (fun ξ => ξ.erase u) (fun ξ => insert u ξ) ?_ ?_ ?_ ?_ ?_
  · intro ξ _; simp
  · intro ξ _; simp
  · intro ξ hξ; exact insert_erase (by simpa using hξ)
  · intro ξ hξ; exact erase_insert (by simpa using hξ)
  · intro ξ hξ
    have hu : u ∈ ξ := by simpa using hξ
    have h3 : wt m ξ = m u * wt m (ξ.erase u) := (mul_prod_erase ξ m hu).symm
    simp only [insert_erase hu, sg_erase hu, lt_irrefl, ite_false, h3]; ring

theorem ip_sum_right {ι : Type*} (s : Finset ι) (f : Fock Λ) (g : ι → Fock Λ) :
    ip m f (∑ i ∈ s, g i) = ∑ i ∈ s, ip m f (g i) := by
  rw [← ipB_apply, map_sum]; rfl

theorem ip_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fock Λ) (g : Fock Λ) :
    ip m (∑ i ∈ s, f i) g = ∑ i ∈ s, ip m (f i) g := by
  rw [ip_comm, ip_sum_right]; exact sum_congr rfl fun i _ => ip_comm m _ _

/-- `Am m w` is the adjoint of `Ap w`. -/
theorem ip_Ap (w : Λ → Λ → ℝ) (f g : Fock Λ) : ip m (Ap w f) g = ip m f (Am m w g) := by
  have h : ∀ u v, ip m ((cr u * cr v) f) g = m u * m v * ip m f ((an v * an u) g) := by
    intro u v; rw [Module.End.mul_apply, ip_cr, ip_cr, Module.End.mul_apply]; ring
  rw [ip_comm]
  simp only [Ap, Am, LinearMap.smul_apply, LinearMap.sum_apply, ip_smul_right, ip_sum_right]
  congr 1
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [ip_comm, h]; ring

theorem ip_Am (w : Λ → Λ → ℝ) (f g : Fock Λ) : ip m (Am m w f) g = ip m f (Ap w g) := by
  rw [ip_comm, ← ip_Ap, ip_comm]

/-- `A⁺ - A` is antisymmetric. -/
theorem ip_antisymm (w : Λ → Λ → ℝ) (f g : Fock Λ) :
    ip m ((Ap w - Am m w) f) g = - ip m f ((Ap w - Am m w) g) := by
  have h1 := ip_Ap m w f g
  have h2 := ip_Am m w f g
  simp only [← ipB_apply, LinearMap.sub_apply, map_sub] at *
  linarith

/-! ### The commutator (4.17) and (4.18) -/

/-- The polarised form of (4.17) and (4.18). -/
theorem commutator_polarised (w w' : Λ → Λ → ℝ) (hw : ∀ u v, w u v = - w v u)
    (hw' : ∀ u v, w' u v = - w' v u) :
    Am m w * Ap w' - Ap w' * Am m w
      = ((1 / 2 : ℝ) * ∑ u, ∑ v, m u * m v * w u v * w' u v) • (1 : Module.End ℝ (Fock Λ))
        - dGamma m (fun x v => ∑ y, w' x y * m y * w v y) :=
  car_commutator (R := Module.End ℝ (Fock Λ)) an cr m an_cr w w' hw hw'

/-- **The commutator (Lemma 4.6).**  `[A, A⁺] = (1/2)|w|² - D`, `D = dΓ(w wᵀ)`. -/
theorem commutator (w : Λ → Λ → ℝ) (hw : ∀ u v, w u v = - w v u) :
    Am m w * Ap w - Ap w * Am m w
      = ((1 / 2 : ℝ) * wnorm m w) • (1 : Module.End ℝ (Fock Λ)) - dGamma m (wwT m w) := by
  rw [commutator_polarised m w w hw hw]
  have : wnorm m w = ∑ u, ∑ v, m u * m v * w u v * w u v := by
    unfold wnorm; exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  rw [this]; rfl

/-- `⟨f, D f⟩` is a sum of squares. -/
theorem ip_dGamma_wwT (w : Λ → Λ → ℝ) (f : Fock Λ) :
    ip m f (dGamma m (wwT m w) f)
      = ∑ y, m y * ip m (∑ v, (m v * w v y) • an v f) (∑ v, (m v * w v y) • an v f) := by
  have h1 : ∀ x v, ip m f ((cr x * an v) f) = m x * ip m (an x f) (an v f) := by
    intro x v; rw [Module.End.mul_apply, ip_comm, ip_cr, ip_comm]
  have h2 : ip m f (dGamma m (wwT m w) f)
      = ∑ x, ∑ v, ∑ y, m y * ((m x * w x y) * ((m v * w v y) * ip m (an x f) (an v f))) := by
    simp only [dGamma, LinearMap.sum_apply, LinearMap.smul_apply, ip_sum_right, ip_smul_right, h1]
    refine sum_congr rfl fun x _ => sum_congr rfl fun v _ => ?_
    rw [wwT, mul_sum, sum_mul]
    exact sum_congr rfl fun y _ => by ring
  have h3 : ∀ y, ip m (∑ v, (m v * w v y) • an v f) (∑ v, (m v * w v y) • an v f)
      = ∑ x, ∑ v, (m x * w x y) * ((m v * w v y) * ip m (an x f) (an v f)) := by
    intro y
    rw [ip_sum_left]
    refine sum_congr rfl fun x _ => ?_
    rw [ip_comm, ip_smul_right, ip_comm, ip_sum_right, mul_sum]
    exact sum_congr rfl fun v _ => by rw [ip_smul_right]
  rw [h2]
  simp only [h3, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]

/-- `D = dΓ(w wᵀ)` is positive semidefinite. -/
theorem dGamma_wwT_nonneg (hm : ∀ u, 0 ≤ m u) (w : Λ → Λ → ℝ) (f : Fock Λ) :
    0 ≤ ip m f (dGamma m (wwT m w) f) := by
  rw [ip_dGamma_wwT]
  exact sum_nonneg fun y _ => mul_nonneg (hm y) (ip_self_nonneg m hm _)

/-! ### Pair operators commute -/

theorem pair_commute {R : Type*} [Ring R] (d : Λ → R) (h : ∀ u v, d u * d v = - (d v * d u))
    (u v x y : Λ) : Commute (d u * d v) (d x * d y) := by
  have h1 : ∀ z, Commute (d u * d v) (d z) := by
    intro z
    show d u * d v * d z = d z * (d u * d v)
    rw [mul_assoc, h v z, mul_neg, ← mul_assoc, h u z, neg_mul, neg_neg, mul_assoc]
  exact (h1 x).mul_right (h1 y)

theorem Ap_commute (w w' : Λ → Λ → ℝ) : Commute (Ap w) (Ap w') := by
  unfold Ap
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  refine Commute.sum_left _ _ _ fun u _ => Commute.sum_left _ _ _ fun v _ => ?_
  refine Commute.sum_right _ _ _ fun x _ => Commute.sum_right _ _ _ fun y _ => ?_
  exact Commute.smul_left (Commute.smul_right (pair_commute cr cr_cr u v x y) _) _

theorem Am_commute (w w' : Λ → Λ → ℝ) : Commute (Am m w) (Am m w') := by
  unfold Am
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  refine Commute.sum_left _ _ _ fun u _ => Commute.sum_left _ _ _ fun v _ => ?_
  refine Commute.sum_right _ _ _ fun x _ => Commute.sum_right _ _ _ fun y _ => ?_
  exact Commute.smul_left (Commute.smul_right (pair_commute an an_an v u y x) _) _

/-- Pair operators with words on disjoint sets of letters commute. -/
theorem Am_Ap_commute_of_disjoint (S S' : Finset Λ) (hS : Disjoint S S') (w w' : Λ → Λ → ℝ)
    (hw : ∀ u v, w u v = - w v u) (hw' : ∀ u v, w' u v = - w' v u)
    (hsupp : ∀ u v, w u v ≠ 0 → u ∈ S ∧ v ∈ S) (hsupp' : ∀ u v, w' u v ≠ 0 → u ∈ S' ∧ v ∈ S') :
    Commute (Am m w) (Ap w') := by
  have h0 : ∀ x v y, w v y = 0 ∨ w' x y = 0 := by
    intro x v y
    by_contra hc
    push Not at hc
    exact disjoint_left.1 hS (hsupp v y hc.1).2 (hsupp' x y hc.2).2
  have h1 : ∀ x v, ∑ y, w' x y * m y * w v y = 0 := fun x v =>
    sum_eq_zero fun y _ => by rcases h0 x v y with h | h <;> simp [h]
  have h2 : ∑ u, ∑ v, m u * m v * w u v * w' u v = 0 :=
    sum_eq_zero fun u _ => sum_eq_zero fun v _ => by rcases h0 u u v with h | h <;> simp [h]
  have h3 := commutator_polarised m w w' hw hw'
  rw [h2] at h3
  have h4 : dGamma m (fun x v => ∑ y, w' x y * m y * w v y) = 0 := by simp [dGamma, h1]
  rw [h4] at h3
  show Am m w * Ap w' = Ap w' * Am m w
  exact sub_eq_zero.1 (by simpa using h3)

end Pair

end GD
