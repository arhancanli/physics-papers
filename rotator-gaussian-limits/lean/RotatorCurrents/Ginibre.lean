/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Law
import Mathlib.Algebra.QuadraticDiscriminant

/-! # Inequalities that follow from two orientations: `V ≤ G G`, Ginibre's inequality, Lemma 3.9

By (3.2) every product `Z_{s₁} Z_{s₂}` is the sum over the multigraphs `S` of `u(S) O_S(s₁+s₂) O_S(s₁-s₂)`. So an inequality between numbers of orientations of
one multigraph gives an inequality between means. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped Classical Nat

namespace RotatorCurrents

noncomputable section

variable {V E₀ : Type*} [Fintype V] [Fintype E₀] {src tgt : E₀ → V} {b : E₀ → ℝ}

lemma fine_oo (b : E₀ → ℝ) (p q : V → ℤ) : Fine b fun _ f => ((orient (posOf src tgt f) p).card : ℝ) * (orient (posOf src tgt f) q).card :=
  fine_mul (fun _ f => orient_le f p) (fun _ f => orient_le f q)

/-- The sum over the multigraphs of the product of two numbers of orientations. -/
lemma total_oo (s₁ s₂ : V → ℤ) {p q : V → ℤ} (e1 : p = s₁ + s₂) (e2 : q = s₁ - s₂) :
    total b (fun _ f => ((orient (posOf src tgt f) p).card : ℝ) * (orient (posOf src tgt f) q).card) = Zc src tgt b s₁ * Zc src tgt b s₂ := by
  rw [e1, e2]; exact two_orientations s₁ s₂

lemma corr_mul (u v : V → ℤ) : corr src tgt b u * corr src tgt b v = Zc src tgt b u * Zc src tgt b v / (Zc src tgt b 0 * Zc src tgt b 0) := by
  unfold corr; rw [div_mul_div_comm]

/-- Weighted sums of finitely many products of two numbers of orientations are nonnegative when they are so for every multigraph. -/
lemma sum_oo_nonneg (hb : ∀ e, 0 ≤ b e) {ι : Type*} (J : Finset ι) (c : ι → ℝ) (p q s₁ s₂ : ι → V → ℤ) (e1 : ∀ j ∈ J, p j = s₁ j + s₂ j) (e2 : ∀ j ∈ J, q j = s₁ j - s₂ j)
    (H : ∀ n (f : Fin n → E₀), 0 ≤ ∑ j ∈ J, c j * (((orient (posOf src tgt f) (p j)).card : ℝ) * (orient (posOf src tgt f) (q j)).card)) :
    0 ≤ ∑ j ∈ J, c j * (corr src tgt b (s₁ j) * corr src tgt b (s₂ j)) := by
  have f1 : ∀ j ∈ J, Fine b fun n f => c j * (((orient (posOf src tgt f) (p j)).card : ℝ) * (orient (posOf src tgt f) (q j)).card) := fun j _ => by
    refine ((fine_oo (src := src) (tgt := tgt) b (p j) (q j)).mul_left (c j)).congr fun n => ?_
    rw [mul_sum]; exact sum_congr rfl fun f _ => by ring
  have h1 : ∀ j ∈ J, total b (fun n f => c j * (((orient (posOf src tgt f) (p j)).card : ℝ) * (orient (posOf src tgt f) (q j)).card))
      = c j * (Zc src tgt b (s₁ j) * Zc src tgt b (s₂ j)) := fun j hj => by
    rw [← total_oo (s₁ j) (s₂ j) (e1 j hj) (e2 j hj), total, total, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [mul_sum]; exact sum_congr rfl fun f _ => by ring
  have h2 := (total_sum J f1).2
  rw [sum_congr rfl h1] at h2
  have h3 : 0 ≤ ∑ j ∈ J, c j * (Zc src tgt b (s₁ j) * Zc src tgt b (s₂ j)) := by rw [← h2]; exact total_nonneg hb H
  have h4 : ∑ j ∈ J, c j * (corr src tgt b (s₁ j) * corr src tgt b (s₂ j))
      = (∑ j ∈ J, c j * (Zc src tgt b (s₁ j) * Zc src tgt b (s₂ j))) / (Zc src tgt b 0 * Zc src tgt b 0) := by
    rw [sum_div]; exact sum_congr rfl fun j _ => by rw [corr_mul]; ring
  rw [h4]
  exact div_nonneg h3 (mul_nonneg (Zc_nonneg hb 0) (Zc_nonneg hb 0))

/-- **Ginibre's inequality** for the plane rotator: `2 <s₁> <s₂> ≤ <s₁ + s₂> + <s₁ - s₂>`, that is `<cos A> <cos B> ≤ <cos A cos B>`. For every multigraph it says
`2 p q ≤ p² + q²`. -/
theorem ginibre (hb : ∀ e, 0 ≤ b e) (s₁ s₂ : V → ℤ) :
    2 * (corr src tgt b s₁ * corr src tgt b s₂) ≤ corr src tgt b (s₁ + s₂) + corr src tgt b (s₁ - s₂) := by
  have := sum_oo_nonneg (src := src) (tgt := tgt) hb (univ : Finset (Fin 3)) ![1, 1, -2] ![s₁ + s₂, s₁ - s₂, s₁ + s₂] ![s₁ + s₂, s₁ - s₂, s₁ - s₂]
    ![s₁ + s₂, s₁ - s₂, s₁] ![0, 0, s₂] (fun j _ => by fin_cases j <;> simp) (fun j _ => by fin_cases j <;> simp) fun n f => by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
      nlinarith [sq_nonneg (((orient (posOf src tgt f) (s₁ + s₂)).card : ℝ) - (orient (posOf src tgt f) (s₁ - s₂)).card)]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val, corr_zero hb] at this
  linarith

/-- For one multigraph: no more orientations with divergence `x + y - 2v` than with `x - y`. -/
lemma orient_visit_le {E : Type*} [Fintype E] {pos : Half E → V} {x y v : V} (hxy : x ≠ y) (hx : x ≠ v) (hy : y ≠ v) :
    (orient pos (pt x + pt y - (2 : ℤ) • pt v)).card ≤ (orient pos (pt x - pt y)).card := by
  have h1 := card_visit (pos := pos) hxy hx hy
  have h2 := card_filter_le (cfg pos ∅ (pt x - pt y)) fun c => Meets pos c.2 x v
  rw [h1, card_cfg] at h2
  exact Nat.le_of_mul_le_mul_right h2 (choicesOff_pos _ _ _)

/-- **`V(x,y;v) ≤ G(x,v) G(v,y)`** (van Engelenburg, Lis, Lemma 19). -/
theorem V_le (hb : ∀ e, 0 ≤ b e) {x y v : V} (hxy : x ≠ y) (hx : x ≠ v) (hy : y ≠ v) :
    corr src tgt b (pt x + pt y - (2 : ℤ) • pt v) ≤ corr src tgt b (pt x - pt v) * corr src tgt b (pt v - pt y) := by
  have := sum_oo_nonneg (src := src) (tgt := tgt) hb (univ : Finset (Fin 2)) ![1, -1] ![pt x - pt y, pt x + pt y - (2 : ℤ) • pt v]
    ![pt x + pt y - (2 : ℤ) • pt v, pt x + pt y - (2 : ℤ) • pt v] ![pt x - pt v, pt x + pt y - (2 : ℤ) • pt v] ![pt v - pt y, 0]
    (fun j _ => by fin_cases j <;> simp) (fun j _ => by fin_cases j <;> simp [two_smul] <;> abel) fun n f => by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
      have h1 : ((orient (posOf src tgt f) (pt x + pt y - (2 : ℤ) • pt v)).card : ℝ) ≤ (orient (posOf src tgt f) (pt x - pt y)).card := by
        exact_mod_cast orient_visit_le hxy hx hy
      have h2 : (0 : ℝ) ≤ (orient (posOf src tgt f) (pt x + pt y - (2 : ℤ) • pt v)).card := Nat.cast_nonneg _
      nlinarith
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val, corr_zero hb] at this
  linarith

/-- **Lemma 3.9 (moving a leg)**, with the six-point function itself in place of its bound by pairings:
`(∑_x V(x,y;w) G(x,X))² ≤ V(X,y;w) ∑_{x,x'} G(x,x') <p_x p_x' p_y p*_w² p*_X>`. No condition on the points. -/
theorem moving_leg (hb : ∀ e, 0 ≤ b e) (A : Finset V) (X y w : V) :
    (∑ x ∈ A, corr src tgt b (pt x + pt y - (2 : ℤ) • pt w) * corr src tgt b (pt x - pt X)) ^ 2
      ≤ corr src tgt b (pt X + pt y - (2 : ℤ) • pt w)
        * ∑ x ∈ A, ∑ x' ∈ A, corr src tgt b (pt x + pt x' + pt y - (2 : ℤ) • pt w - pt X) * corr src tgt b (pt x - pt x') := by
  have key : ∀ r : ℝ, 0 ≤ corr src tgt b (pt X + pt y - (2 : ℤ) • pt w) * (r * r)
      + (-2 * ∑ x ∈ A, corr src tgt b (pt x + pt y - (2 : ℤ) • pt w) * corr src tgt b (pt x - pt X)) * r
      + ∑ x ∈ A, ∑ x' ∈ A, corr src tgt b (pt x + pt x' + pt y - (2 : ℤ) • pt w - pt X) * corr src tgt b (pt x - pt x') := by
    intro r
    have := sum_oo_nonneg (src := src) (tgt := tgt) hb (insert none (A.image some) ×ˢ insert none (A.image some))
      (fun j => (if j.1 = none then r else -1) * (if j.2 = none then r else -1))
      (fun j => j.1.elim (pt X + pt y - (2 : ℤ) • pt w) fun x => (2 : ℤ) • pt x + pt y - (2 : ℤ) • pt w - pt X)
      (fun j => j.2.elim (pt X + pt y - (2 : ℤ) • pt w) fun x => (2 : ℤ) • pt x + pt y - (2 : ℤ) • pt w - pt X)
      (fun j => j.1.elim (j.2.elim (pt X + pt y - (2 : ℤ) • pt w) fun x' => pt x' + pt y - (2 : ℤ) • pt w)
        fun x => j.2.elim (pt x + pt y - (2 : ℤ) • pt w) fun x' => pt x + pt x' + pt y - (2 : ℤ) • pt w - pt X)
      (fun j => j.1.elim (j.2.elim 0 fun x' => pt X - pt x') fun x => j.2.elim (pt x - pt X) fun x' => pt x - pt x')
      (fun j _ => by rcases j with ⟨_ | x, _ | x'⟩ <;> simp only [Option.elim, two_smul] <;> abel)
      (fun j _ => by rcases j with ⟨_ | x, _ | x'⟩ <;> simp only [Option.elim, two_smul] <;> abel) fun n f => by
        rw [sum_product]
        have : ∀ (S : Finset (Option V)) (u v : Option V → ℝ), ∑ i ∈ S, ∑ j ∈ S, (u i * u j) * (v i * v j) = (∑ i ∈ S, u i * v i) ^ 2 := fun S u v => by
          rw [sq, sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
        refine le_trans (sq_nonneg _) (le_of_eq (this _ (fun i => if i = none then r else -1) (fun i =>
          ((orient (posOf src tgt f) (i.elim (pt X + pt y - (2 : ℤ) • pt w) fun x => (2 : ℤ) • pt x + pt y - (2 : ℤ) • pt w - pt X)).card : ℝ))).symm)
    have no : none ∉ A.image (some : V → Option V) := by simp
    have inj : Set.InjOn (some : V → Option V) A := fun _ _ _ _ h => Option.some_injective _ h
    have sy : ∀ x, corr src tgt b (pt X - pt x) = corr src tgt b (pt x - pt X) := fun x => by rw [← corr_neg, neg_sub]
    simp only [sum_product, sum_insert no, sum_image inj, Option.elim, ite_true, reduceCtorEq, ite_false, corr_zero hb, sy, sum_add_distrib] at this
    refine this.trans (le_of_eq ?_)
    have e1 : ∀ x : V, r * -1 * (corr src tgt b (pt x + pt y - (2 : ℤ) • pt w) * corr src tgt b (pt x - pt X))
        = -r * (corr src tgt b (pt x + pt y - (2 : ℤ) • pt w) * corr src tgt b (pt x - pt X)) := fun x => by ring
    have e2 : ∀ x : V, -1 * r * (corr src tgt b (pt x + pt y - (2 : ℤ) • pt w) * corr src tgt b (pt x - pt X))
        = -r * (corr src tgt b (pt x + pt y - (2 : ℤ) • pt w) * corr src tgt b (pt x - pt X)) := fun x => by ring
    simp only [e1, e2, ← mul_sum, mul_neg, mul_one, neg_neg, one_mul]
    ring
  have h := discrim_le_zero key
  unfold discrim at h
  nlinarith

end

end RotatorCurrents
