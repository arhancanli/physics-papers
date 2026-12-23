/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VZero.Four

/-! Forms given by lists of terms `(c, v, w)`: on real numbers `∑ c (v·x)(w·x)`, on vectors `∑ c Re<v·y, w·y>`.
Positivity on numbers gives positivity on vectors.  The lists of `VGDefs` give the four-body forms. -/

namespace VZero
open Finset Matrix Cert
open scoped ComplexConjugate InnerProductSpace
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def frm (T : List Tm) (x : ℕ → ℝ) : ℝ := (T.map fun t => (t.1 : ℝ) * (dot t.2.1 x * dot t.2.2 x)).sum
noncomputable def vfrm (T : List Tm) (y : ℕ → Fock ι) : ℝ := (T.map fun t => (t.1 : ℝ) * (⟪vdot t.2.1 y, vdot t.2.2 y⟫_ℂ).re).sum

theorem bil_matS (T : List Tm) (x : ℕ → ℝ) : bil (matS T) x x = 2 * frm T x := by
  induction T with
  | nil => simp [matS, bil, frm]
  | cons t T ih => rw [matS, bil_subOuter, bil_subOuter, ih]; simp only [frm, List.map_cons, List.sum_cons]; push_cast; ring

theorem frm_nonneg {n s : ℕ} {T : List Tm} {L : List (List ℤ)} (h : check n (matS T) L s = true) (x : ℕ → ℝ) : 0 ≤ frm T x := by
  have := check_sound h x
  rw [bil_matS] at this; linarith

omit [Fintype ι] [DecidableEq ι] in
theorem co_vdot (L : List ℤ) (m : ι →₀ ℕ) : ∀ y : ℕ → Fock ι, (co m (vdot L y)).re = dot L (fun j => (co m (y j)).re)
    ∧ (co m (vdot L y)).im = dot L (fun j => (co m (y j)).im) := by
  induction L with
  | nil => intro y; simp [vdot, dot]
  | cons a L ih =>
    intro y
    obtain ⟨h1, h2⟩ := ih (fun j => y (j + 1))
    rw [vdot, map_add, map_smul, Complex.add_re, Complex.add_im, h1, h2, dot, dot, smul_eq_mul]
    constructor <;> simp

theorem vfrm_nonneg {T : List Tm} (h : ∀ x, 0 ≤ frm T x) {y : ℕ → Fock ι} {J : ℕ} (hy : ∀ j, J ≤ j → y j = 0) : 0 ≤ vfrm T y := by
  set s := (range J).biUnion fun j => sup (y j) with hs
  have h0 : ∀ m ∉ s, ∀ j, co m (y j) = 0 := fun m hm j => by
    by_cases hj : j < J
    · exact notMem_sup.1 fun h' => hm (mem_biUnion.2 ⟨j, mem_range.2 hj, h'⟩)
    · rw [hy j (not_lt.1 hj), map_zero]
  have hz : ∀ L : List ℤ, dot L (fun _ => (0 : ℝ)) = 0 := fun L => by
    induction L with
    | nil => rfl
    | cons a L ih => rw [dot, ih]; simp
  have e1 : ∀ v w : List ℤ, (⟪vdot v y, vdot w y⟫_ℂ).re = ∑ m ∈ s, wt m * (dot v (fun j => (co m (y j)).re) * dot w (fun j => (co m (y j)).re)
      + dot v (fun j => (co m (y j)).im) * dot w (fun j => (co m (y j)).im)) := fun v w => by
    rw [inner_eq (vdot v y) (vdot w y) (s := s) (fun m hm => by
      refine Complex.ext ?_ ?_
      · rw [(co_vdot v m y).1]; simp only [h0 m hm]; exact hz v
      · rw [(co_vdot v m y).2]; simp only [h0 m hm]; exact hz v), Complex.re_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [Complex.re_mul_ofReal, Complex.mul_re, Complex.conj_re, Complex.conj_im, (co_vdot v m y).1, (co_vdot v m y).2, (co_vdot w m y).1,
      (co_vdot w m y).2]; ring
  have e2 : vfrm T y = ∑ m ∈ s, wt m * (frm T (fun j => (co m (y j)).re) + frm T (fun j => (co m (y j)).im)) := by
    clear h
    induction T with
    | nil => simp [vfrm, frm]
    | cons t T ih =>
      simp only [vfrm, frm, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, e1, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun m _ => by ring
  rw [e2]
  exact sum_nonneg fun m _ => mul_nonneg (wt_pos m).le (add_nonneg (h _) (h _))

theorem vfrm_cons (t : Tm) (T : List Tm) (y : ℕ → Fock ι) :
    vfrm (t :: T) y = (t.1 : ℝ) * (⟪vdot t.2.1 y, vdot t.2.2 y⟫_ℂ).re + vfrm T y := by simp [vfrm]
theorem vfrm_append (S T : List Tm) (y : ℕ → Fock ι) : vfrm (S ++ T) y = vfrm S y + vfrm T y := by simp [vfrm]

omit [Fintype ι] [DecidableEq ι] in
theorem vdot_unit (i : ℕ) : ∀ y : ℕ → Fock ι, vdot (unit i) y = y i := by
  induction i with
  | zero => intro y; simp [unit, vdot]
  | succ i ih =>
    intro y
    show vdot ((0 : ℤ) :: unit i) y = _
    rw [vdot, ih]; simp

/-! ### Sums over lists -/
theorem lsum_range (n : ℕ) (f : ℕ → ℝ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem lsum_flat {α β : Type*} (l : List α) (F : α → List β) (f : β → ℝ) :
    ((l.flatMap F).map f).sum = (l.map fun a => ((F a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem lsum_mul {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) : (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, mul_add]

theorem lsum_comm {α κ : Type*} (l : List α) (s : Finset κ) (f : α → κ → ℝ) :
    (l.map fun a => ∑ k ∈ s, f a k).sum = ∑ k ∈ s, (l.map fun a => f a k).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, sum_add_distrib]

theorem lsum_congr {α : Type*} {l : List α} {f g : α → ℝ} (h : ∀ a ∈ l, f a = g a) : (l.map f).sum = (l.map g).sum :=
  congrArg List.sum (List.map_congr_left h)

theorem lsum_le {α : Type*} {l : List α} {f g : α → ℝ} (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- Sorting a list by the value of `d`. -/
theorem regroup {α : Type*} (P : List α) (d : α → ℕ) (m : ℕ) (h : ∀ p ∈ P, d p < m) (g : ℕ → ℝ) (f : α → ℝ) :
    ∑ D ∈ range m, g D * (P.map fun p => if d p = D then f p else 0).sum = (P.map fun p => g (d p) * f p).sum := by
  simp only [← lsum_mul, ← lsum_comm]
  refine lsum_congr fun p hp => ?_
  simp only [mul_ite, mul_zero]
  rw [sum_ite_eq, if_pos (mem_range.2 (h p hp))]

/-! ### Coefficients -/
theorem getD_stp (u w : ℤ) (L : List ℤ) : ∀ c, (stp u w c L).getD 0 0 = w * L.getD 0 0 + u * c
    ∧ ∀ a, (stp u w c L).getD (a + 1) 0 = w * L.getD (a + 1) 0 + u * L.getD a 0 := by
  induction L with
  | nil => intro c; simp [stp]
  | cons b L ih =>
    intro c
    refine ⟨by simp [stp], fun a => ?_⟩
    rw [stp, List.getD_cons_succ, List.getD_cons_succ]
    cases a with
    | zero => rw [(ih b).1, List.getD_cons_zero]
    | succ a => rw [(ih b).2 a, List.getD_cons_succ]

theorem getD_take (L : List ℤ) {m a : ℕ} (h : a < m) : (L.take m).getD a 0 = L.getD a 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, h]

theorem czQ_eq (e : ℕ) : ∀ a, a < Mk → (czQ e).getD a 0 = cz 0 e a := by
  induction e with
  | zero => intro a _; cases a <;> simp [czQ, cz]
  | succ e ih =>
    intro a ha
    rw [czQ, getD_take _ ha]
    cases a with
    | zero => rw [(getD_stp _ _ _ _).1, ih 0 ha, cz]; ring
    | succ a => rw [(getD_stp _ _ _ _).2, ih _ ha, ih _ (Nat.lt_of_succ_lt ha), cz]; ring
theorem czL_eq (e b : ℕ) : ∀ a, a < Mk → (czL e b).getD a 0 = cz b e a := by
  induction b with
  | zero => intro a ha; exact czQ_eq e a ha
  | succ b ih =>
    intro a ha
    rw [czL, getD_take _ ha]
    cases a with
    | zero => rw [(getD_stp _ _ _ _).1, ih 0 ha, cz]; ring
    | succ a => rw [(getD_stp _ _ _ _).2, ih _ ha, ih _ (Nat.lt_of_succ_lt ha), cz]; ring

/-- The coefficients computed by the kernel are the coefficients of the Gram matrix. -/
theorem kco_eq (n : ℕ) (p : Pt) (h1 : p.D ≤ n) (h2 : p.E ≤ n) (ha : p.a < Mk) (h3 : p.D + p.b = p.E + p.a) :
    (kco n p : ℝ) = n.factorial * 36 ^ n * (p.c * tc p.a p.D p.b p.E n) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h2
  rw [kco, czL_eq _ _ _ ha, tc, if_pos ⟨h1, h2⟩, Nat.add_sub_cancel_left]
  have f1 : (((p.E + e).factorial : ℕ) : ℝ) = e.factorial * (p.E + e).descFactorial p.E := by
    have := Nat.factorial_mul_descFactorial h2
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this.symm
  have f2 : (e.factorial : ℝ) ≠ 0 := by positivity
  have f3 : (3 : ℝ) ^ p.D * 3 ^ p.b = 3 ^ p.E * 3 ^ p.a := by rw [← pow_add, ← pow_add, h3]
  have f4 : (36 : ℝ) ^ (p.E + e) = 12 ^ p.E * 3 ^ p.E * (12 ^ e * 3 ^ e) := by
    rw [pow_add, ← mul_pow, ← mul_pow]; norm_num
  have f5 : (6 : ℝ) ^ p.a = 2 ^ p.a * 3 ^ p.a := by rw [← mul_pow]; norm_num
  rw [f1, f4, f5, pow_add]
  push_cast
  field_simp
  linear_combination (p.c : ℝ) * (cz p.b e p.a : ℝ) * f3
end
end VZero
