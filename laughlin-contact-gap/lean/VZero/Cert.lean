/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A checker for positive semidefiniteness of integer matrices that the kernel can run.
Certificate for `M`: a list `L` of integer vectors and a shift `s`; the remainder `M - 2^s ∑ l lᵀ` must be symmetric and
diagonally dominant.  Only integer arithmetic (GMP in the kernel) is used, through `decide +kernel`. -/

namespace VZero
namespace Cert
open Finset

/-- `dot r x = ∑ r_j x_j`. -/
def dot : List ℤ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | a :: r, x => a * x 0 + dot r (fun j => x (j + 1))

/-- `bil M y x = ∑ y_i M_ij x_j`. -/
def bil : List (List ℤ) → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | [], _, _ => 0
  | r :: M, y, x => y 0 * dot r x + bil M (fun i => y (i + 1)) x

/-- `a - t * l` with padding by zeros. -/
def subRow (t : ℤ) : List ℤ → List ℤ → List ℤ
  | a, [] => a
  | [], b :: l => -(t * b) :: subRow t [] l
  | a :: r, b :: l => (a - t * b) :: subRow t r l

/-- `M - w * k lᵀ`. -/
def subOuter (w : ℤ) (l : List ℤ) : List (List ℤ) → List ℤ → List (List ℤ)
  | M, [] => M
  | [], b :: k => subRow (w * b) [] l :: subOuter w l [] k
  | r :: M, b :: k => subRow (w * b) r l :: subOuter w l M k

/-- `M - w * ∑ l lᵀ`. -/
def rem (w : ℤ) : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | M, [] => M
  | M, l :: L => rem w (subOuter w l M l) L

def ent (M : List (List ℤ)) (i j : ℕ) : ℤ := (M.getD i []).getD j 0

def absSum (r : List ℤ) : ℕ := (r.map Int.natAbs).sum

/-- Symmetric, `n × n`, and diagonally dominant with non-negative diagonal: `∑_j |R_ij| ≤ 2 R_ii`. -/
def dominant (n : ℕ) (R : List (List ℤ)) : Bool :=
  R.length == n && (List.range n).all fun i =>
    (R.getD i []).length == n && decide (0 ≤ ent R i i) && decide ((absSum (R.getD i []) : ℤ) ≤ 2 * ent R i i) &&
      (List.range i).all fun j => ent R i j == ent R j i

def check (n : ℕ) (M L : List (List ℤ)) (s : ℕ) : Bool := dominant n (rem (2 ^ s) M L)

theorem dot_subRow (t : ℤ) (a l : List ℤ) (x : ℕ → ℝ) : dot (subRow t a l) x = dot a x - t * dot l x := by
  induction l generalizing a x with
  | nil => cases a <;> simp [subRow, dot]
  | cons b l ih =>
    cases a with
    | nil => simp only [subRow, dot, ih]; push_cast; ring
    | cons c r => simp only [subRow, dot, ih]; push_cast; ring

theorem bil_subOuter (w : ℤ) (l k : List ℤ) (M : List (List ℤ)) (y x : ℕ → ℝ) :
    bil (subOuter w l M k) y x = bil M y x - w * dot k y * dot l x := by
  induction k generalizing M y with
  | nil => cases M <;> simp [subOuter, dot]
  | cons b k ih =>
    cases M with
    | nil => simp only [subOuter, bil, dot, ih, dot_subRow]; push_cast; ring
    | cons c r => simp only [subOuter, bil, dot, ih, dot_subRow]; push_cast; ring

theorem bil_rem_le (w : ℤ) (hw : 0 ≤ w) (L M : List (List ℤ)) (x : ℕ → ℝ) : bil (rem w M L) x x ≤ bil M x x := by
  induction L generalizing M with
  | nil => simp [rem]
  | cons l L ih =>
    refine (ih _).trans ?_
    rw [bil_subOuter]
    have h1 : (0 : ℝ) ≤ w := by exact_mod_cast hw
    nlinarith [mul_nonneg h1 (mul_self_nonneg (dot l x))]

theorem dot_eq (r : List ℤ) (x : ℕ → ℝ) : dot r x = ∑ j ∈ range r.length, (r.getD j 0 : ℝ) * x j := by
  induction r generalizing x with
  | nil => simp [dot]
  | cons a r ih => simp [dot, ih, sum_range_succ']; ring

theorem bil_eq (M : List (List ℤ)) (y x : ℕ → ℝ) : bil M y x = ∑ i ∈ range M.length, y i * dot (M.getD i []) x := by
  induction M generalizing y with
  | nil => simp [bil]
  | cons a r ih => simp [bil, ih, sum_range_succ']; ring

theorem absSum_eq (r : List ℤ) : (absSum r : ℝ) = ∑ j ∈ range r.length, |(r.getD j 0 : ℝ)| := by
  induction r with
  | nil => simp [absSum]
  | cons a r ih =>
    have : absSum (a :: r) = a.natAbs + absSum r := by simp [absSum]
    rw [this]; push_cast; rw [ih]; simp [sum_range_succ', Nat.cast_natAbs]; ring

/-- A symmetric diagonally dominant matrix with non-negative diagonal is positive semidefinite. -/
theorem dominant_nonneg {n : ℕ} {R : List (List ℤ)} (h : dominant n R = true) (x : ℕ → ℝ) : 0 ≤ bil R x x := by
  simp only [dominant, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨hn, h⟩ := h
  have hlen : ∀ i < n, (R.getD i []).length = n := fun i hi => (h i hi).1.1.1
  have hsym : ∀ i < n, ∀ j < n, ent R i j = ent R j i := by
    intro i hi j hj
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact ((h j hj).2 i h1).symm
    · rw [h1]
    · exact (h i hi).2 j h1
  let a : ℕ → ℕ → ℝ := fun i j => (ent R i j : ℝ)
  have ha : ∀ i < n, ∀ j < n, a i j = a j i := fun i hi j hj => by simp only [a, hsym i hi j hj]
  have hdom : ∀ i < n, ∑ j ∈ range n, |a i j| ≤ 2 * a i i := by
    intro i hi
    have h1 : ((absSum (R.getD i []) : ℤ) : ℝ) ≤ ((2 * ent R i i : ℤ) : ℝ) := by exact_mod_cast (h i hi).1.2
    push_cast at h1
    rw [absSum_eq, hlen i hi] at h1
    exact h1
  have hdiag : ∀ i < n, 0 ≤ a i i := fun i hi => by
    have := (h i hi).1.1.2
    show (0 : ℝ) ≤ (ent R i i : ℝ)
    exact_mod_cast this
  have e1 : bil R x x = ∑ i ∈ range n, ∑ j ∈ range n, a i j * (x i * x j) := by
    rw [bil_eq, hn]
    refine sum_congr rfl fun i hi => ?_
    rw [dot_eq, hlen i (mem_range.mp hi), mul_sum]
    exact sum_congr rfl fun j _ => by simp only [a, ent]; ring
  -- term by term: `a_ij x_i x_j ≥ -|a_ij| (x_i² + x_j²)/2`, with the diagonal term written exactly
  have e2 : ∀ i ∈ range n, ∀ j ∈ range n,
      (if i = j then 2 * a i i * x i ^ 2 else 0) - |a i j| * (x i ^ 2 + x j ^ 2) / 2 ≤ a i j * (x i * x j) := by
    intro i hi j _
    split_ifs with hij
    · subst hij
      rw [abs_of_nonneg (hdiag i (mem_range.mp hi))]
      apply le_of_eq; ring
    · have h1 : |a i j * (x i * x j)| ≤ |a i j| * ((x i ^ 2 + x j ^ 2) / 2) := by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x i + x j), sq_nonneg (x i - x j)]
      have := (abs_le.mp h1).1
      linarith
  have e3 : ∑ i ∈ range n, ∑ j ∈ range n,
      ((if i = j then 2 * a i i * x i ^ 2 else 0) - |a i j| * (x i ^ 2 + x j ^ 2) / 2)
      = ∑ i ∈ range n, (2 * a i i - ∑ j ∈ range n, |a i j|) * x i ^ 2 := by
    have s1 : ∑ i ∈ range n, ∑ j ∈ range n, |a i j| * x j ^ 2 = ∑ i ∈ range n, ∑ j ∈ range n, |a i j| * x i ^ 2 := by
      rw [sum_comm]
      exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [ha j (mem_range.mp hj) i (mem_range.mp hi)]
    have s2 : ∀ i j, |a i j| * (x i ^ 2 + x j ^ 2) / 2 = (|a i j| * x i ^ 2 + |a i j| * x j ^ 2) / 2 := by
      intro i j; ring
    simp only [sum_sub_distrib, s2, ← sum_div, sum_add_distrib]
    rw [s1]
    simp only [sub_mul, sum_sub_distrib, sum_mul]
    have s3 : ∑ i ∈ range n, ∑ j ∈ range n, (if i = j then 2 * a i i * x i ^ 2 else 0)
        = ∑ i ∈ range n, 2 * a i i * x i ^ 2 := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_ite_eq]; simp [mem_range.mp hi]
    rw [s3]; ring
  rw [e1]
  refine le_trans ?_ (sum_le_sum fun i hi => sum_le_sum fun j hj => e2 i hi j hj)
  rw [e3]
  exact sum_nonneg fun i hi => mul_nonneg (by linarith [hdom i (mem_range.mp hi)]) (sq_nonneg _)

/-- **Soundness**: a passed check proves `∑ M_ij x_i x_j ≥ 0` for all real `x`. -/
theorem check_sound {n : ℕ} {M L : List (List ℤ)} {s : ℕ} (h : check n M L s = true) (x : ℕ → ℝ) : 0 ≤ bil M x x :=
  (dominant_nonneg h x).trans (bil_rem_le _ (by positivity) L M x)

end Cert
end VZero
