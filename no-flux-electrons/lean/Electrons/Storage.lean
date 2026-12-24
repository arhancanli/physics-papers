/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.BlockTorus

/-!
# Storage letters: hopping between the blocks and pair sources as quadratic terms, and what they become under a reflection

Every block has, besides its electrons, storage modes `m k false` ("-", empty at the start) and `m k true` ("+", full at the start), one pair for every
place `k` (time step and contact orbital).  At the step `k` an electron may go from the block to the mode `m k false` or from `m k true` to the block.
`bm x k` takes an electron out of `m k false`, `bp x k` fills `m k true`; all these letters anticommute.
* `hh g u x y`: an electron that left `y` at the place `k` arrives in `x` at the place `k`, with the weight `g k` and the phase `u`, and back;
* `Dm w x`, `Dp w x`: a pair of electrons that left `x` at `k, l` disappears, or appears, with the weight `w k l`: the words of the paper;
* `Sk g w x y s (u, h) = - s hh + h̄ (D_x - u² D_y) + h (D'_x - ū² D'_y)`: everything that belongs to the bond `x → y`.
-/

open Matrix Finset
open scoped ComplexConjugate

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section letters
variable {Λ A U : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A] [LinearOrder A] [Fintype U] (m : U → Bool → A) (g : U → ℝ) (w : U → U → ℝ)

def bm (x : Λ) (k : U) : Mat (Λ ×ₗ A) := cB x (m k false)
def bp (x : Λ) (k : U) : Mat (Λ ×ₗ A) := (cB x (m k true))ᴴ
/-- The word `D_x`: two electrons that left the block `x` disappear. -/
def Dm (x : Λ) : Mat (Λ ×ₗ A) := (1 / 2 : ℂ) • ∑ k, ∑ l, (w k l : ℂ) • (bm m x k * bm m x l)
/-- The word `D'_x`. -/
def Dp (x : Λ) : Mat (Λ ×ₗ A) := -((1 / 2 : ℂ) • ∑ k, ∑ l, (w k l : ℂ) • (bp m x k * bp m x l))
/-- The hopping between two blocks. -/
def hh (u : ℂ) (x y : Λ) : Mat (Λ ×ₗ A) := ∑ k, (g k : ℂ) • (u • (bp m x k * bm m y k) + conj u • (bp m y k * bm m x k))
/-- The source of a bond. -/
def src (x y : Λ) (v : ℂ × ℂ) : Mat (Λ ×ₗ A) :=
  conj v.2 • (Dm m w x - v.1 ^ 2 • Dm m w y) + v.2 • (Dp m w x - conj v.1 ^ 2 • Dp m w y)
/-- Everything that belongs to one bond. -/
def Sk (x y : Λ) (s : ℝ) (v : ℂ × ℂ) : Mat (Λ ×ₗ A) := -((s : ℂ) • hh m g v.1 x y) + src m w x y v

theorem Sk_flip (x y : Λ) (s : ℝ) {v : ℂ × ℂ} (hv : Complex.normSq v.1 = 1) : Sk m g w y x s (fl v) = Sk m g w x y s v := by
  have h2 : v.1 * conj v.1 = 1 := by rw [Complex.mul_conj, hv]; rfl
  have e0 : hh m g (fl v).1 y x = hh m g v.1 x y := by
    unfold hh; refine sum_congr rfl fun k _ => ?_
    simp only [fl, Complex.conj_conj]; rw [add_comm]
  have e1 : src m w y x (fl v) = src m w x y v := by
    unfold src
    simp only [fl, map_neg, map_mul, map_pow, Complex.conj_conj, smul_sub, smul_smul]
    have k1 : -(conj v.2 * v.1 ^ 2) * conj v.1 ^ 2 = -conj v.2 := by linear_combination (-conj v.2) * (v.1 * conj v.1 + 1) * h2
    have k2 : -(v.2 * conj v.1 ^ 2) * v.1 ^ 2 = -v.2 := by linear_combination (-v.2) * (v.1 * conj v.1 + 1) * h2
    rw [k1, k2]; simp only [neg_smul]; abel
  unfold Sk; rw [e0, e1]

/-! ### The letters anticommute, so quadratic terms commute -/
/-- All letters. -/
def lt : Λ × U × Bool → Mat (Λ ×ₗ A)
  | (x, k, true) => bp m x k
  | (x, k, false) => bm m x k

variable {m} (hm : ∀ k l, m k false ≠ m l true)
include hm
theorem lt_anti (i j : Λ × U × Bool) : lt m i * lt m j = -(lt m j * lt m i) := by
  have mix : ∀ (x y : Λ) (k l : U), bm m x k * bp m y l = -(bp m y l * bm m x k) := fun x y k l => by
    unfold bm bp cB
    rw [a_aH, ite_eq_right fun e => hm k l (congrArg Prod.snd (toLex.injective e)), zero_sub]
  obtain ⟨x, k, τ⟩ := i
  obtain ⟨y, l, τ'⟩ := j
  cases τ <;> cases τ'
  · exact a_a _ _
  · exact mix x y k l
  · show bp m x k * bm m y l = -(bm m y l * bp m x k)
    rw [mix, neg_neg]
  · show (cB x (m k true))ᴴ * (cB y (m l true))ᴴ = -((cB y (m l true))ᴴ * (cB x (m k true))ᴴ)
    rw [← conjTranspose_mul, ← conjTranspose_mul, ← conjTranspose_neg]
    exact congrArg conjTranspose (a_a _ _)
omit hm

variable (m) in
/-- The span of the products of two letters. -/
def Q2 : Submodule ℂ (Mat (Λ ×ₗ A)) := Submodule.span ℂ (Set.range fun p : (Λ × U × Bool) × (Λ × U × Bool) => lt m p.1 * lt m p.2)

include hm in
theorem Q2_comm {X Y : Mat (Λ ×ₗ A)} (hX : X ∈ Q2 m) (hY : Y ∈ Q2 m) : Commute X Y := by
  unfold Q2 at hX hY
  induction hX, hY using Submodule.span_induction₂ with
  | mem_mem X Y hx hy =>
    obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy
    exact (comm_of_anti (lt_anti hm _ _) (lt_anti hm _ _)).mul_right (comm_of_anti (lt_anti hm _ _) (lt_anti hm _ _))
  | zero_left => exact Commute.zero_left _
  | zero_right => exact Commute.zero_right _
  | add_left X Y Z _ _ _ h h' => exact h.add_left h'
  | add_right X Y Z _ _ _ h h' => exact h.add_right h'
  | smul_left c X Y _ _ h => exact h.smul_left c
  | smul_right c X Y _ _ h => exact h.smul_right c

theorem q2 (i j : Λ × U × Bool) : lt m i * lt m j ∈ Q2 m := Submodule.subset_span ⟨(i, j), rfl⟩
theorem Dm_mem (x : Λ) : Dm m w x ∈ Q2 m :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (q2 (x, k, false) (x, l, false)))
theorem Dp_mem (x : Λ) : Dp m w x ∈ Q2 m :=
  Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ =>
    Submodule.smul_mem _ _ (q2 (x, k, true) (x, l, true))))
theorem hh_mem (u : ℂ) (x y : Λ) : hh m g u x y ∈ Q2 m :=
  Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (q2 (x, k, true) (y, k, false)))
    (Submodule.smul_mem _ _ (q2 (y, k, true) (x, k, false))))
theorem Sk_mem (x y : Λ) (s : ℝ) (v : ℂ × ℂ) : Sk m g w x y s v ∈ Q2 m :=
  Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.smul_mem _ _ (hh_mem g _ _ _)))
    (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ (Dm_mem w _) (Submodule.smul_mem _ _ (Dm_mem w _))))
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ (Dp_mem w _) (Submodule.smul_mem _ _ (Dp_mem w _)))))
end letters

/-! ### Folding -/
section fold
variable {Λ Λ' A U : Type} [Fintype Λ] [LinearOrder Λ] [Fintype Λ'] [LinearOrder Λ'] [Fintype A] [LinearOrder A] [Fintype U]
  {r : Λ → Λ} {e : Λ → ℝ} {R : Matrix A A ℝ} (W : Fb Λ Λ' A r e R)

/-- `X` acts on the matrix of a state from the left as `q`. -/
def ActL (X : Mat (Λ ×ₗ A)) (q : Mat (Λ' ×ₗ A)) : Prop := ∀ ψ, W.F (X *ᵥ ψ) = q * W.F ψ
/-- `X` acts on the matrix of a state from the right as `q*`. -/
def ActR (X : Mat (Λ ×ₗ A)) (q : Mat (Λ' ×ₗ A)) : Prop := ∀ ψ, W.F (X *ᵥ ψ) = W.F ψ * qᴴ

variable {W} {X X' : Mat (Λ ×ₗ A)} {q q' : Mat (Λ' ×ₗ A)}
theorem ActL.add (h : ActL W X q) (k : ActL W X' q') : ActL W (X + X') (q + q') := fun ψ => by rw [add_mulVec, map_add, h, k, add_mul]
theorem ActR.add (h : ActR W X q) (k : ActR W X' q') : ActR W (X + X') (q + q') := fun ψ => by
  rw [add_mulVec, map_add, h, k, conjTranspose_add, mul_add]
theorem ActL.smul (z : ℂ) (h : ActL W X q) : ActL W (z • X) (z • q) := fun ψ => by rw [smul_mulVec, map_smul, h, smul_mul_assoc]
theorem ActR.smul (z : ℂ) (h : ActR W X q) : ActR W (z • X) (conj z • q) := fun ψ => by
  rw [smul_mulVec, map_smul, h, conjTranspose_smul, RCLike.star_def, Complex.conj_conj, mul_smul_comm]
theorem ActL.neg (h : ActL W X q) : ActL W (-X) (-q) := fun ψ => by rw [neg_mulVec, map_neg, h, neg_mul]
theorem ActR.neg (h : ActR W X q) : ActR W (-X) (-q) := fun ψ => by rw [neg_mulVec, map_neg, h, conjTranspose_neg, mul_neg]
theorem ActL.sub (h : ActL W X q) (k : ActL W X' q') : ActL W (X - X') (q - q') := by rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add k.neg
theorem ActR.sub (h : ActR W X q) (k : ActR W X' q') : ActR W (X - X') (q - q') := by rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add k.neg
theorem ActL.zero : ActL W 0 0 := fun ψ => by rw [zero_mulVec, map_zero, zero_mul]
theorem ActR.zero : ActR W 0 0 := fun ψ => by rw [zero_mulVec, map_zero, conjTranspose_zero, mul_zero]
theorem ActL.sum {ι : Type} (s : Finset ι) {X : ι → Mat (Λ ×ₗ A)} {q : ι → Mat (Λ' ×ₗ A)} (h : ∀ i, ActL W (X i) (q i)) :
    ActL W (∑ i ∈ s, X i) (∑ i ∈ s, q i) := fun ψ => by
  rw [sum_mulVec, map_sum, sum_mul]; exact sum_congr rfl fun i _ => h i ψ
theorem ActR.sum {ι : Type} (s : Finset ι) {X : ι → Mat (Λ ×ₗ A)} {q : ι → Mat (Λ' ×ₗ A)} (h : ∀ i, ActR W (X i) (q i)) :
    ActR W (∑ i ∈ s, X i) (∑ i ∈ s, q i) := fun ψ => by
  rw [sum_mulVec, map_sum, conjTranspose_sum, mul_sum]; exact sum_congr rfl fun i _ => h i ψ
theorem ActL.mul (h : ActL W X q) (k : ActL W X' q') : ActL W (X * X') (q * q') := fun ψ => by rw [← mulVec_mulVec, h, k, mul_assoc]
theorem ActR.mul (h : ActR W X q) (k : ActR W X' q') : ActR W (X * X') (q * q') := fun ψ => by
  rw [← mulVec_mulVec, h, k, conjTranspose_mul, mul_assoc]

variable {m : U → Bool → A} (hR : ∀ k τ β, R (m k τ) β = if β = m k (!τ) then -1 else 0) (g : U → ℝ) (w : U → U → ℝ)

theorem bm_l (x : Λ') (k : U) : ActL W (bm m (W.ι x) k) (bm m x k) := fun ψ => W.fl x (m k false) ψ
theorem bp_l (x : Λ') (k : U) : ActL W (bp m (W.ι x) k) (bp m x k) := fun ψ => by
  have h := (act_l (W := W) x (m k true)).H ψ
  rwa [conjTranspose_one, mul_one] at h

theorem P_bm (x : Λ') (k : U) : P * bm m x k = -(bm m x k * P) := P_a _
theorem P_bp (x : Λ') (k : U) : P * bp m x k = -(bp m x k * P) := P_aH _
theorem P_nbp (x : Λ') (k : U) : P * (-bp m x k) = -((-bp m x k) * P) := by rw [mul_neg, P_bp, neg_mul]

include hR in
theorem cr_m (x : Λ') (k : U) (τ : Bool) : cr R x (m k τ) = -cB x (m k (!τ)) := by
  unfold cr
  rw [sum_eq_single (m k (!τ))]
  · rw [hR, ite_eq_left rfl]; simp
  · intro β _ hβ; rw [hR, ite_eq_right hβ]; simp
  · intro h; exact absurd (mem_univ _) h

include hR in
theorem bm_r (x : Λ') (k : U) : Act W (bm m (r (W.ι x)) k) P (((e (W.ι x) : ℂ) • ((-bp m x k) * P))ᴴ) := by
  have h := act_r (W := W) x (m k false)
  rw [cr_m hR] at h
  have e1 : ((e (W.ι x) : ℂ) • ((-bp m x k) * P))ᴴ = (e (W.ι x) : ℂ) • (P * -cB x (m k (!false))) := by
    rw [conjTranspose_smul, conjTranspose_mul, P_H, conjTranspose_neg, RCLike.star_def, Complex.conj_ofReal]
    unfold bp; rw [conjTranspose_conjTranspose]; rfl
  rw [e1]; exact h
include hR in
theorem bp_r (x : Λ') (k : U) : Act W (bp m (r (W.ι x)) k) P (((e (W.ι x) : ℂ) • (bm m x k * P))ᴴ) := by
  have h := (act_r (W := W) x (m k true)).H
  rw [cr_m hR, P_H] at h
  have e1 : P * -cB x (m k (!true)) = bm m x k * P := by
    rw [mul_neg]; show -(P * bm m x k) = _
    rw [P_bm, neg_neg]
  rw [e1] at h; exact h

/-- Two letters of the right half. -/
theorem right_pair {X₁ X₂ : Mat (Λ ×ₗ A)} {q₁ q₂ : Mat (Λ' ×ₗ A)} {e₁ e₂ : ℝ} (hq : P * q₂ = -(q₂ * P))
    (h₁ : Act W X₁ P (((e₁ : ℂ) • (q₁ * P))ᴴ)) (h₂ : Act W X₂ P (((e₂ : ℂ) • (q₂ * P))ᴴ)) :
    ActR W (X₁ * X₂) (-(((e₁ * e₂ : ℝ) : ℂ) • (q₁ * q₂))) := fun ψ => by
  have h := h₁.mul h₂ ψ
  have e1 : q₁ * P * (q₂ * P) = -(q₁ * q₂) := by
    calc q₁ * P * (q₂ * P) = q₁ * (P * q₂) * P := by simp only [mul_assoc]
      _ = -(q₁ * q₂ * (P * P)) := by rw [hq]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = _ := by rw [P_sq, mul_one]
  rw [P_sq, one_mul, ← conjTranspose_mul, smul_mul_smul_comm, e1, ← Complex.ofReal_mul, smul_neg] at h
  exact h

theorem Dm_l (x : Λ') : ActL W (Dm m w (W.ι x)) (Dm m w x) :=
  (ActL.sum _ fun k => ActL.sum _ fun l => ((bm_l x k).mul (bm_l x l)).smul _).smul _
theorem Dp_l (x : Λ') : ActL W (Dp m w (W.ι x)) (Dp m w x) :=
  ((ActL.sum _ fun k => ActL.sum _ fun l => ((bp_l x k).mul (bp_l x l)).smul _).smul _).neg
theorem hh_l (u : ℂ) (x y : Λ') : ActL W (hh m g u (W.ι x) (W.ι y)) (hh m g u x y) :=
  ActL.sum _ fun k => ((((bp_l x k).mul (bm_l y k)).smul _).add (((bp_l y k).mul (bm_l x k)).smul _)).smul _
theorem Sk_l (x y : Λ') (s : ℝ) (v : ℂ × ℂ) : ActL W (Sk m g w (W.ι x) (W.ι y) s v) (Sk m g w x y s v) :=
  (((hh_l g _ x y).smul _).neg).add ((((Dm_l w x).sub ((Dm_l w y).smul _)).smul _).add (((Dp_l w x).sub ((Dp_l w y).smul _)).smul _))

variable (he : ∀ x, e x * e x = 1)
theorem half_conj : conj (1 / 2 : ℂ) = 1 / 2 := by
  rw [map_div₀, map_one]; congr 1; exact Complex.conj_ofNat 2
include hR he
theorem Dm_r (x : Λ') : ActR W (Dm m w (r (W.ι x))) (Dp m w x) := by
  have h := (ActR.sum univ fun k => ActR.sum univ fun l => (right_pair (W := W) (P_nbp x l) (bm_r (W := W) hR x k) (bm_r (W := W) hR x l)).smul
    (w k l : ℂ)).smul (1 / 2 : ℂ)
  have e1 : conj (1 / 2 : ℂ) • ∑ k, ∑ l, conj (w k l : ℂ) • -(((e (W.ι x) * e (W.ι x) : ℝ) : ℂ) • (-bp m x k * -bp m x l)) = Dp m w x := by
    unfold Dp
    rw [half_conj, ← smul_neg, ← sum_neg_distrib]; congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun l _ => by rw [he, Complex.ofReal_one, one_smul, neg_mul_neg, Complex.conj_ofReal, smul_neg]
  rw [e1] at h; exact h
theorem Dp_r (x : Λ') : ActR W (Dp m w (r (W.ι x))) (Dm m w x) := by
  have h := ((ActR.sum univ fun k => ActR.sum univ fun l => (right_pair (W := W) (P_bm x l) (bp_r (W := W) hR x k) (bp_r (W := W) hR x l)).smul
    (w k l : ℂ)).smul (1 / 2 : ℂ)).neg
  have e1 : -(conj (1 / 2 : ℂ) • ∑ k, ∑ l, conj (w k l : ℂ) • -(((e (W.ι x) * e (W.ι x) : ℝ) : ℂ) • (bm m x k * bm m x l))) = Dm m w x := by
    unfold Dm
    rw [half_conj, ← smul_neg, ← sum_neg_distrib]; congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun l _ => by rw [he, Complex.ofReal_one, one_smul, Complex.conj_ofReal, smul_neg, neg_neg]
  rw [e1] at h; exact h
omit he

variable (hm : ∀ k l, m k false ≠ m l true)
include hm
theorem hh_r (u : ℂ) (x y : Λ') : ActR W (hh m g u (r (W.ι x)) (r (W.ι y))) (((-(e (W.ι x) * e (W.ι y)) : ℝ) : ℂ) • hh m g u x y) := by
  have pr : ∀ (x y : Λ') (k : U), ActR W (bp m (r (W.ι x)) k * bm m (r (W.ι y)) k) (((-(e (W.ι x) * e (W.ι y)) : ℝ) : ℂ) • (bp m y k * bm m x k)) := fun x y k => by
    have h := right_pair (W := W) (P_nbp y k) (bp_r (W := W) hR x k) (bm_r (W := W) hR y k)
    have e1 : -(((e (W.ι x) * e (W.ι y) : ℝ) : ℂ) • (bm m x k * -bp m y k)) = ((-(e (W.ι x) * e (W.ι y)) : ℝ) : ℂ) • (bp m y k * bm m x k) := by
      have h1 : bm m x k * bp m y k = -(bp m y k * bm m x k) := lt_anti hm (x, k, false) (y, k, true)
      rw [mul_neg, h1, neg_neg, Complex.ofReal_neg, neg_smul]
    rw [e1] at h; exact h
  have h := ActR.sum univ fun k => (((pr x y k).smul u).add ((pr y x k).smul (conj u))).smul (g k : ℂ)
  have e1 : ∑ k, conj (g k : ℂ) • (conj u • ((-(e (W.ι x) * e (W.ι y)) : ℝ) : ℂ) • (bp m y k * bm m x k)
      + conj (conj u) • ((-(e (W.ι y) * e (W.ι x)) : ℝ) : ℂ) • (bp m x k * bm m y k)) = ((-(e (W.ι x) * e (W.ι y)) : ℝ) : ℂ) • hh m g u x y := by
    unfold hh; rw [smul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Complex.conj_ofReal, Complex.conj_conj, mul_comm (e (W.ι y)), smul_comm (conj u), smul_comm u, ← smul_add, smul_comm (g k : ℂ), add_comm]
  rw [e1] at h; exact h
include he
/-- **A bond of the right half** acts from the right as its mirror image with the same data; the sign of the hopping changes. -/
theorem Sk_r (x y : Λ') (s : ℝ) (v : ℂ × ℂ) : ActR W (Sk m g w (r (W.ι x)) (r (W.ι y)) s v) (Sk m g w x y (-(e (W.ι x) * e (W.ι y)) * s) v) := by
  have h := (((hh_r (W := W) hR g hm v.1 x y).smul (s : ℂ)).neg).add
    ((((Dm_r (W := W) hR w he x).sub ((Dm_r (W := W) hR w he y).smul (v.1 ^ 2))).smul (conj v.2)).add
      (((Dp_r (W := W) hR w he x).sub ((Dp_r (W := W) hR w he y).smul (conj v.1 ^ 2))).smul v.2))
  have e1 : -(conj (s : ℂ) • ((-(e (W.ι x) * e (W.ι y)) : ℝ) : ℂ) • hh m g v.1 x y)
      + (conj (conj v.2) • (Dp m w x - conj (v.1 ^ 2) • Dp m w y) + conj v.2 • (Dm m w x - conj (conj v.1 ^ 2) • Dm m w y))
      = Sk m g w x y (-(e (W.ι x) * e (W.ι y)) * s) v := by
    unfold Sk src
    rw [Complex.conj_ofReal, smul_smul, ← Complex.ofReal_mul, mul_comm s, Complex.conj_conj, map_pow, map_pow, Complex.conj_conj,
      add_comm (v.2 • _)]
  rw [e1] at h; exact h
omit hm he
/-- The hopping across the plane, one of its two terms. -/
theorem cross_p (x : Λ') (k : U) (ψ : Finset (Λ ×ₗ A) → ℂ) : W.F ((bp m (W.ι x) k * bm m (r (W.ι x)) k) *ᵥ ψ)
    = -(e (W.ι x) : ℂ) • ((bp m x k * P) * W.F ψ * (bp m x k * P)ᴴ) := by
  rw [← mulVec_mulVec, bp_l x k, bm_r hR x k, neg_mul, smul_neg, conjTranspose_neg, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]
  simp only [mul_neg, mul_smul_comm, neg_smul, mul_assoc]
/-- The hopping across the plane, second term. -/
theorem cross_m (x : Λ') (k : U) (ψ : Finset (Λ ×ₗ A) → ℂ) : W.F ((bp m (r (W.ι x)) k * bm m (W.ι x) k) *ᵥ ψ)
    = -(e (W.ι x) : ℂ) • ((bm m x k * P) * W.F ψ * (bm m x k * P)ᴴ) := by
  rw [← mulVec_mulVec, bp_r hR x k, bm_l x k, ← mul_assoc, P_bm, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]
  simp only [mul_smul_comm, neg_smul, neg_mul, smul_neg, mul_assoc]
end fold
end EF
