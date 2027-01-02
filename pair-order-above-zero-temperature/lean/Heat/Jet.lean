import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Jets of second order, and the square that is completed

`Jet`: value, first and second derivative at a point, with the product rule. `Jet.two_mul_le`: for vectors `x`, `y` of jets with the same value `u`
and a matrix `K` of jets with `Kᵀ K = 1` and value `1`:  `2 (xᵀ K y)'' ≤ (xᵀ x)'' + (yᵀ y)''`. The difference is `2 ‖x' - y' - K' u‖²`.
This is the domination with an orthogonal operator between the halves, in second order.
-/

open Finset Matrix

namespace Heat

/-- Value, first and second derivative. -/
@[ext] structure Jet where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ

namespace Jet
instance : Zero Jet := ⟨⟨0, 0, 0⟩⟩
instance : One Jet := ⟨⟨1, 0, 0⟩⟩
instance : Add Jet := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩⟩
instance : Neg Jet := ⟨fun a => ⟨-a.c0, -a.c1, -a.c2⟩⟩
instance : Mul Jet := ⟨fun a b => ⟨a.c0 * b.c0, a.c0 * b.c1 + a.c1 * b.c0, a.c0 * b.c2 + 2 * (a.c1 * b.c1) + a.c2 * b.c0⟩⟩
@[simp] theorem zero0 : (0 : Jet).c0 = 0 := rfl
@[simp] theorem zero1 : (0 : Jet).c1 = 0 := rfl
@[simp] theorem zero2 : (0 : Jet).c2 = 0 := rfl
@[simp] theorem one0 : (1 : Jet).c0 = 1 := rfl
@[simp] theorem one1 : (1 : Jet).c1 = 0 := rfl
@[simp] theorem one2 : (1 : Jet).c2 = 0 := rfl
@[simp] theorem add0 (a b : Jet) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] theorem add1 (a b : Jet) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] theorem add2 (a b : Jet) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] theorem neg0 (a : Jet) : (-a).c0 = -a.c0 := rfl
@[simp] theorem neg1 (a : Jet) : (-a).c1 = -a.c1 := rfl
@[simp] theorem neg2 (a : Jet) : (-a).c2 = -a.c2 := rfl
@[simp] theorem mul0 (a b : Jet) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] theorem mul1 (a b : Jet) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] theorem mul2 (a b : Jet) : (a * b).c2 = a.c0 * b.c2 + 2 * (a.c1 * b.c1) + a.c2 * b.c0 := rfl

instance : CommRing Jet where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The value, as a ring homomorphism. -/
def val : Jet →+* ℝ where
  toFun := c0
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
/-- First derivative. -/
def der : Jet →+ ℝ where
  toFun := c1
  map_zero' := rfl
  map_add' _ _ := rfl
/-- Second derivative. -/
def der2 : Jet →+ ℝ where
  toFun := c2
  map_zero' := rfl
  map_add' _ _ := rfl
/-- Constants. -/
def con : ℝ →+* Jet where
  toFun a := ⟨a, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp
@[simp] theorem con0 (a : ℝ) : (con a).c0 = a := rfl
@[simp] theorem con1 (a : ℝ) : (con a).c1 = 0 := rfl
@[simp] theorem con2 (a : ℝ) : (con a).c2 = 0 := rfl

variable {ι : Type*}
theorem sum0 (s : Finset ι) (f : ι → Jet) : (∑ i ∈ s, f i).c0 = ∑ i ∈ s, (f i).c0 := map_sum val f s
theorem sum1 (s : Finset ι) (f : ι → Jet) : (∑ i ∈ s, f i).c1 = ∑ i ∈ s, (f i).c1 := map_sum der f s
theorem sum2 (s : Finset ι) (f : ι → Jet) : (∑ i ∈ s, f i).c2 = ∑ i ∈ s, (f i).c2 := map_sum der2 f s
theorem prod0 (s : Finset ι) (f : ι → Jet) : (∏ i ∈ s, f i).c0 = ∏ i ∈ s, (f i).c0 := map_prod val f s

variable [DecidableEq ι]
theorem prod1 (s : Finset ι) (f : ι → Jet) : (∏ i ∈ s, f i).c1 = ∑ i ∈ s, (f i).c1 * ∏ j ∈ s.erase i, (f j).c0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, mul1, prod0, ih, sum_insert ha, erase_insert ha, add_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hne : a ≠ i := fun e => ha (e ▸ hi)
    rw [erase_insert_of_ne hne, prod_insert (fun h => ha (mem_of_mem_erase h))]; ring

theorem prod2 (s : Finset ι) (f : ι → Jet) : (∏ i ∈ s, f i).c2 = ∑ i ∈ s, (f i).c2 * ∏ j ∈ s.erase i, (f j).c0
    + ∑ i ∈ s, ∑ k ∈ s.erase i, (f i).c1 * (f k).c1 * ∏ j ∈ (s.erase i).erase k, (f j).c0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : ∀ i ∈ s, (insert a s).erase i = insert a (s.erase i) := fun i hi => erase_insert_of_ne fun e => ha (e ▸ hi)
    have h2 : ∀ i, a ∉ s.erase i := fun i h => ha (mem_of_mem_erase h)
    rw [prod_insert ha, mul2, prod0, prod1, ih, sum_insert ha, sum_insert ha, erase_insert ha]
    have e1 : ∑ i ∈ s, (f i).c2 * ∏ j ∈ (insert a s).erase i, (f j).c0 = (f a).c0 * ∑ i ∈ s, (f i).c2 * ∏ j ∈ s.erase i, (f j).c0 := by
      rw [mul_sum]; refine sum_congr rfl fun i hi => ?_
      rw [h1 i hi, prod_insert (h2 i)]; ring
    have e2 : ∑ i ∈ s, ∑ k ∈ (insert a s).erase i, (f i).c1 * (f k).c1 * ∏ j ∈ ((insert a s).erase i).erase k, (f j).c0
        = (f a).c1 * ∑ i ∈ s, (f i).c1 * ∏ j ∈ s.erase i, (f j).c0
          + (f a).c0 * ∑ i ∈ s, ∑ k ∈ s.erase i, (f i).c1 * (f k).c1 * ∏ j ∈ (s.erase i).erase k, (f j).c0 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun i hi => ?_
      rw [h1 i hi, sum_insert (h2 i), erase_insert (h2 i), mul_sum]
      congr 1
      · ring
      · refine sum_congr rfl fun k hk => ?_
        have hne : a ≠ k := fun e => h2 i (e ▸ hk)
        rw [erase_insert_of_ne hne, prod_insert (fun h => h2 i (mem_of_mem_erase h))]; ring
    have e3 : ∑ k ∈ s, (f a).c1 * (f k).c1 * ∏ j ∈ s.erase k, (f j).c0 = (f a).c1 * ∑ i ∈ s, (f i).c1 * ∏ j ∈ s.erase i, (f j).c0 := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [e1, e2, e3]; ring

end Jet

/-- **The square.** -/
theorem Jet.two_mul_le {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (x y : Λ → Jet) (K : Matrix Λ Λ Jet) (hxy : ∀ i, (x i).c0 = (y i).c0)
    (hK : ∀ i j, (K i j).c0 = if i = j then 1 else 0) (hKK : Kᵀ * K = 1) :
    2 * (∑ i, ∑ j, x i * K i j * y j).c2 ≤ (∑ i, x i * x i).c2 + (∑ i, y i * y i).c2 := by
  set u : Λ → ℝ := fun i => (x i).c0 with hu
  set x1 : Λ → ℝ := fun i => (x i).c1
  set y1 : Λ → ℝ := fun i => (y i).c1
  set K1 : Matrix Λ Λ ℝ := Matrix.of fun i j => (K i j).c1 with hK1
  set K2 : Matrix Λ Λ ℝ := Matrix.of fun i j => (K i j).c2 with hK2
  have key : ∀ i j, ∑ k, K k i * K k j = (1 : Matrix Λ Λ Jet) i j := fun i j => by rw [← hKK]; rfl
  have one1 : ∀ i j, ((1 : Matrix Λ Λ Jet) i j).c1 = 0 := fun i j => by rw [Matrix.one_apply]; split_ifs <;> rfl
  have one2 : ∀ i j, ((1 : Matrix Λ Λ Jet) i j).c2 = 0 := fun i j => by rw [Matrix.one_apply]; split_ifs <;> rfl
  have a1 : K1ᵀ = -K1 := by
    ext i j
    have h := congrArg Jet.c1 (key i j)
    rw [Jet.sum1, one1] at h
    simp only [Jet.mul1, hK, sum_add_distrib, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, sum_ite_eq', mem_univ, if_true] at h
    change (K j i).c1 = -(K i j).c1; linarith
  have a2 : K2ᵀ + K2 = (2 : ℝ) • (K1 * K1) := by
    ext i j
    have h := congrArg Jet.c2 (key i j)
    rw [Jet.sum2, one2] at h
    simp only [Jet.mul2, hK, sum_add_distrib, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, sum_ite_eq', mem_univ, if_true, ← mul_sum] at h
    have h3 : ∑ k, (K k i).c1 * (K k j).c1 = -(K1 * K1) i j := by
      rw [Matrix.mul_apply, ← sum_neg_distrib]; refine sum_congr rfl fun k _ => ?_
      have : (K k i).c1 = -K1 i k := by
        have := congrFun (congrFun a1 i) k; simpa [hK1] using this
      rw [this]; simp [hK1]
    rw [h3] at h
    change (K j i).c2 + (K i j).c2 = 2 * (K1 * K1) i j; linarith
  have b1 : (∑ i, ∑ j, x i * K i j * y j).c2 = (∑ i, (x i).c2 * u i) + (∑ i, u i * (y i).c2) + 2 * (x1 ⬝ᵥ y1)
      + 2 * (x1 ⬝ᵥ K1 *ᵥ u) + 2 * (u ⬝ᵥ K1 *ᵥ y1) + u ⬝ᵥ K2 *ᵥ u := by
    have e : ∀ i j, (x i * K i j * y j).c2 = (if i = j then (x i).c2 * u j else 0) + (if i = j then u i * (y j).c2 else 0)
        + 2 * (if i = j then x1 i * y1 j else 0) + 2 * (x1 i * (K1 i j * u j)) + 2 * (u i * (K1 i j * y1 j)) + u i * (K2 i j * u j) := by
      intro i j
      have : (y j).c0 = u j := (hxy j).symm
      simp only [Jet.mul2, Jet.mul1, Jet.mul0, hK, this, hK1, hK2, Matrix.of_apply, x1, y1]
      have hx0 : (x i).c0 = u i := rfl
      rw [hx0]; split_ifs <;> ring
    simp only [Jet.sum2, e, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, if_true]
    simp only [dotProduct, mulVec]
  have b2 : (∑ i, x i * x i).c2 = 2 * (∑ i, (x i).c2 * u i) + 2 * (x1 ⬝ᵥ x1) := by
    simp only [Jet.sum2, Jet.mul2, dotProduct, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hx0 : (x i).c0 = u i := rfl
    rw [hx0]; ring
  have b3 : (∑ i, y i * y i).c2 = 2 * (∑ i, u i * (y i).c2) + 2 * (y1 ⬝ᵥ y1) := by
    simp only [Jet.sum2, Jet.mul2, dotProduct, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hx0 : (y i).c0 = u i := (hxy i).symm
    rw [hx0]; ring
  have t1 : ∀ v w : Λ → ℝ, v ⬝ᵥ K1 *ᵥ w = -((K1 *ᵥ v) ⬝ᵥ w) := fun v w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, a1, neg_mulVec, neg_dotProduct]
  have t2 : 2 * (u ⬝ᵥ K2 *ᵥ u) = -2 * ((K1 *ᵥ u) ⬝ᵥ (K1 *ᵥ u)) := by
    have h1 : u ⬝ᵥ (K2ᵀ + K2) *ᵥ u = 2 * (u ⬝ᵥ K2 *ᵥ u) := by
      rw [add_mulVec, dotProduct_add, mulVec_transpose, dotProduct_comm u (u ᵥ* K2), ← dotProduct_mulVec]; ring
    rw [← h1, a2, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, t1]; ring
  have sq : 0 ≤ (x1 - y1 - K1 *ᵥ u) ⬝ᵥ (x1 - y1 - K1 *ᵥ u) := sum_nonneg fun i _ => mul_self_nonneg _
  have ex : (x1 - y1 - K1 *ᵥ u) ⬝ᵥ (x1 - y1 - K1 *ᵥ u) = x1 ⬝ᵥ x1 + y1 ⬝ᵥ y1 + (K1 *ᵥ u) ⬝ᵥ (K1 *ᵥ u) - 2 * (x1 ⬝ᵥ y1)
      - 2 * (x1 ⬝ᵥ K1 *ᵥ u) + 2 * ((K1 *ᵥ u) ⬝ᵥ y1) := by
    simp only [sub_dotProduct, dotProduct_sub]
    rw [dotProduct_comm y1 x1, dotProduct_comm (K1 *ᵥ u) x1, dotProduct_comm y1 (K1 *ᵥ u)]; ring
  rw [b1, b2, b3, t1 u y1]
  linarith

end Heat
