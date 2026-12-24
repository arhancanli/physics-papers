/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.Fock

/-!
# Electrons with one orbital on every site: operators, and what they become under a reflection

`c x s`: annihilation of an electron on the site `x` with spin `s` (`true`: up), `b x = c_{x,dn} c_{x,up}`, `n x s = c* c`, `q x = n_up + n_dn - 1`.
`KB t J V x y s v`: the terms of one bond `x → y` with the reference sign `s` and the data `v = (u, h)`: `u` the phase of an ELECTRON, so `u²` that of a
pair, `h` the source.  For a state with the matrix `Ψ = F ψ`:
* `KB_left`, `KB_right`: a bond of the left half acts as `K Ψ`, its mirror image as `Ψ K`, with the sign `s` replaced by `-(e_x e_y) s`;
* `KB_flip`: the same bond in the other orientation has the data `(ū, - h ū²)`.
-/

open Matrix Finset
open scoped ComplexConjugate

noncomputable section

namespace EF

/-- The modes: a site and a spin. -/
abbrev Md (Λ : Type) := Λ ×ₗ Bool

section defs
variable {Λ : Type} [Fintype Λ] [LinearOrder Λ]

def c (x : Λ) (s : Bool) : Mat (Md Λ) := a (toLex (x, s))
def n (x : Λ) (s : Bool) : Mat (Md Λ) := (c x s)ᴴ * c x s
/-- The pair operator `c_{x,dn} c_{x,up}`. -/
def b (x : Λ) : Mat (Md Λ) := c x false * c x true
/-- The charge `n_up + n_dn - 1`. -/
def q (x : Λ) : Mat (Md Λ) := n x true + n x false - 1
/-- `(n_up - 1/2)(n_dn - 1/2)`. -/
def att (x : Λ) : Mat (Md Λ) := (n x true - (1 / 2 : ℂ) • 1) * (n x false - (1 / 2 : ℂ) • 1)
/-- `∑_s c*_{x,s} c_{y,s}`. -/
def hp (x y : Λ) : Mat (Md Λ) := ∑ s, (c x s)ᴴ * c y s

/-- The terms of one bond. -/
def KB (t J V : ℝ) (x y : Λ) (s : ℝ) (v : ℂ × ℂ) : Mat (Md Λ) :=
  -(((t * s : ℝ) : ℂ) • (v.1 • hp x y + (v.1 • hp x y)ᴴ)) - (J : ℂ) • (v.1 ^ 2 • ((b x)ᴴ * b y) + (v.1 ^ 2 • ((b x)ᴴ * b y))ᴴ)
    + (V : ℂ) • (q x * q y)
    - (J : ℂ) • (conj v.2 • (b x - v.1 ^ 2 • b y) + (conj v.2 • (b x - v.1 ^ 2 • b y))ᴴ) + ((J * Complex.normSq v.2 : ℝ) : ℂ) • 1

/-- The data in the other orientation of the bond. -/
def fl (v : ℂ × ℂ) : ℂ × ℂ := (conj v.1, -(v.2 * conj v.1 ^ 2))

/-! ### Commutation -/

theorem c_c (x y : Λ) (s s' : Bool) : c x s * c y s' = -(c y s' * c x s) := a_a _ _
theorem cH_cH (x y : Λ) (s s' : Bool) : (c x s)ᴴ * (c y s')ᴴ = -((c y s')ᴴ * (c x s)ᴴ) := by
  have h := congrArg conjTranspose (c_c y x s' s)
  rwa [conjTranspose_neg, conjTranspose_mul, conjTranspose_mul] at h
theorem c_cH_ne {x y : Λ} {s s' : Bool} (h : (x, s) ≠ (y, s')) : c x s * (c y s')ᴴ = -((c y s')ᴴ * c x s) := by
  unfold c; rw [a_aH, ite_eq_right (fun e => h (toLex.injective e)), zero_sub]
theorem cH_c_ne {x y : Λ} {s s' : Bool} (h : (x, s) ≠ (y, s')) : (c x s)ᴴ * c y s' = -(c y s' * (c x s)ᴴ) := by
  rw [c_cH_ne (Ne.symm h), neg_neg]
theorem c_cH (x : Λ) (s : Bool) : c x s * (c x s)ᴴ = 1 - n x s := by unfold n c; rw [a_aH, ite_eq_left rfl]

theorem comm_of_anti {m : Type} [Fintype m] {A B C : Matrix m m ℂ} (hA : A * C = -(C * A)) (hB : B * C = -(C * B)) : Commute (A * B) C := by
  show A * B * C = C * (A * B)
  rw [mul_assoc, hB, mul_neg, ← mul_assoc, hA, neg_mul, neg_neg, mul_assoc]

theorem n_H (x : Λ) (s : Bool) : (n x s)ᴴ = n x s := by unfold n; rw [conjTranspose_mul, conjTranspose_conjTranspose]
theorem q_H (x : Λ) : (q x)ᴴ = q x := by unfold q; rw [conjTranspose_sub, conjTranspose_add, n_H, n_H, conjTranspose_one]
theorem hp_H (x y : Λ) : (hp x y)ᴴ = hp y x := by
  unfold hp; rw [conjTranspose_sum]; exact sum_congr rfl fun s _ => by rw [conjTranspose_mul, conjTranspose_conjTranspose]

theorem n_comm {x y : Λ} {s s' : Bool} (h : (x, s) ≠ (y, s')) : Commute (n x s) (n y s') :=
  Commute.mul_right (comm_of_anti (cH_cH _ _ _ _) (c_cH_ne h)) (comm_of_anti (cH_c_ne h) (c_c _ _ _ _))
theorem q_comm (x y : Λ) : Commute (q x) (q y) := by
  by_cases h : x = y
  · subst h; exact Commute.refl _
  · have h1 : ∀ s s', Commute (n x s) (n y s') := fun s s' => n_comm fun e => h (congrArg Prod.fst e)
    unfold q
    exact ((((h1 _ _).add_right (h1 _ _)).add_left ((h1 _ _).add_right (h1 _ _))).sub_right (Commute.one_right _)).sub_left (Commute.one_left _)
theorem b_comm {x y : Λ} (h : x ≠ y) : Commute (b y) (b x)ᴴ := by
  have h1 : ∀ s, Commute (b y) (c x s)ᴴ := fun s =>
    comm_of_anti (c_cH_ne fun e => h (congrArg Prod.fst e).symm) (c_cH_ne fun e => h (congrArg Prod.fst e).symm)
  have e : (b x)ᴴ = (c x true)ᴴ * (c x false)ᴴ := by unfold b; rw [conjTranspose_mul]
  rw [e]; exact (h1 _).mul_right (h1 _)

theorem fl_zero : fl (1, 0) = (1, 0) := by simp [fl]
theorem fl_unit {v : ℂ × ℂ} (hv : Complex.normSq v.1 = 1) : Complex.normSq (fl v).1 = 1 := by simp only [fl, Complex.normSq_conj, hv]
theorem fl_fl {v : ℂ × ℂ} (hv : Complex.normSq v.1 = 1) : fl (fl v) = v := by
  have h2 : v.1 * conj v.1 = 1 := by rw [Complex.mul_conj, hv]; rfl
  refine Prod.ext (by simp [fl]) ?_
  simp only [fl, map_mul, Complex.conj_conj]
  linear_combination v.2 * (v.1 * conj v.1 + 1) * h2

/-- The other orientation of a bond. -/
theorem KB_flip (t J V : ℝ) (x y : Λ) (s : ℝ) {v : ℂ × ℂ} (hv : Complex.normSq v.1 = 1) : KB t J V y x s (fl v) = KB t J V x y s v := by
  have h2 : v.1 * conj v.1 = 1 := by rw [Complex.mul_conj, hv]; rfl
  have h3 : v.1 ^ 2 * conj v.1 ^ 2 = 1 := by rw [← mul_pow, h2, one_pow]
  have e1 : conj (fl v).2 • (b y - (fl v).1 ^ 2 • b x) = conj v.2 • (b x - v.1 ^ 2 • b y) := by
    simp only [fl, map_neg, map_mul, map_pow, Complex.conj_conj, smul_sub, smul_smul]
    have : -(conj v.2 * v.1 ^ 2) * conj v.1 ^ 2 = - conj v.2 := by linear_combination (-conj v.2) * h3
    rw [this, neg_smul, neg_smul]; abel
  have e2 : Complex.normSq (fl v).2 = Complex.normSq v.2 := by
    simp only [fl, Complex.normSq_neg, Complex.normSq_mul, map_pow, Complex.normSq_conj, hv, one_pow, mul_one]
  unfold KB
  rw [e1, e2, (q_comm y x).eq]
  have e3 : (fl v).1 • hp y x + ((fl v).1 • hp y x)ᴴ = v.1 • hp x y + (v.1 • hp x y)ᴴ := by
    simp only [fl, conjTranspose_smul, hp_H, RCLike.star_def, Complex.conj_conj]; exact add_comm _ _
  have e4 : (fl v).1 ^ 2 • ((b y)ᴴ * b x) + ((fl v).1 ^ 2 • ((b y)ᴴ * b x))ᴴ = v.1 ^ 2 • ((b x)ᴴ * b y) + (v.1 ^ 2 • ((b x)ᴴ * b y))ᴴ := by
    simp only [fl, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, RCLike.star_def, map_pow, Complex.conj_conj]
    exact add_comm _ _
  rw [e3, e4]
end defs

/-! ### Halves -/

/-- A reflection of the sites that exchanges two halves. -/
structure SRefl (Λ : Type) where
  r : Λ → Λ
  rr : ∀ x, r (r x) = x
  left : Λ → Bool
  left_r : ∀ x, left (r x) = !left x

namespace SRefl
variable {Λ : Type} [Fintype Λ] [LinearOrder Λ] (R : SRefl Λ)

/-- The sites of the left half. -/
abbrev HS : Type := {x : Λ // R.left x = true}

omit [Fintype Λ] [LinearOrder Λ] in
theorem r_left {x : Λ} (h : ¬ R.left x = true) : R.left (R.r x) = true := by rw [R.left_r]; simpa using h

/-- All modes are the modes of the left half and their mirror images. -/
def φ : Md R.HS ⊕ Md R.HS ≃ Md Λ where
  toFun
    | .inl y => toLex ((ofLex y).1.1, (ofLex y).2)
    | .inr y => toLex (R.r (ofLex y).1.1, (ofLex y).2)
  invFun i := if h : R.left (ofLex i).1 = true then .inl (toLex (⟨(ofLex i).1, h⟩, (ofLex i).2))
    else .inr (toLex (⟨R.r (ofLex i).1, R.r_left h⟩, (ofLex i).2))
  left_inv := by
    rintro (y | y)
    · have h1 := (ofLex y).1.2
      simp [h1]
    · have h1 := (ofLex y).1.2
      have h2 : ¬ R.left (R.r (ofLex y).1.1) = true := by rw [R.left_r, h1]; simp
      simp [h2, R.rr]
  right_inv := by
    intro i
    by_cases h : R.left (ofLex i).1 = true
    · simp [h]
    · simp [h, R.rr]
end SRefl

/-- **A state as a matrix between the two halves**, for sites with spin: `Λ'` is the left half, `ι` its embedding, `r` the reflection, `e_x = ±1`.
`c_x` acts as `c_x Ψ` for `x` on the left, and as `e_x P Ψ P c_x` for the mirror image of `x`. -/
structure Fd (Λ Λ' : Type) [Fintype Λ] [LinearOrder Λ] [Fintype Λ'] [LinearOrder Λ'] (r : Λ → Λ) (e : Λ → ℝ) where
  ι : Λ' → Λ
  F : (Finset (Md Λ) → ℂ) →ₗ[ℂ] Mat (Md Λ')
  G : Mat (Md Λ') → (Finset (Md Λ) → ℂ)
  FG : ∀ Ψ, F (G Ψ) = Ψ
  inner : ∀ ψ χ, star ψ ⬝ᵥ χ = trace ((F ψ)ᴴ * F χ)
  fl : ∀ x s ψ, F (c (ι x) s *ᵥ ψ) = c x s * F ψ
  fr : ∀ x s ψ, F (c (r (ι x)) s *ᵥ ψ) = (e (ι x) : ℂ) • (P * F ψ * (P * c x s))
  frH : ∀ x s ψ, F ((c (r (ι x)) s)ᴴ *ᵥ ψ) = (e (ι x) : ℂ) • (P * F ψ * ((c x s)ᴴ * P))

/-- It exists for every reflection and all signs. -/
theorem exists_fd {Λ : Type} [Fintype Λ] [LinearOrder Λ] (R : SRefl Λ) (e : Λ → ℝ) (he : ∀ x, e x * e x = 1) :
    ∃ (Λ' : Type) (_ : Fintype Λ') (_ : LinearOrder Λ') (W : Fd Λ Λ' R.r e), ∀ x, R.left x = true ↔ ∃ x', W.ι x' = x := by
  obtain ⟨W⟩ := exists_folding R.φ (fun y : Md R.HS => e (ofLex y).1.1) (fun y => he _)
  exact ⟨R.HS, inferInstance, inferInstance, ⟨fun x => x.1, W.F, W.G, W.FG, W.inner, fun x s ψ => W.l (toLex (x, s)) ψ,
    fun x s ψ => W.r (toLex (x, s)) ψ, fun x s ψ => W.rH (toLex (x, s)) ψ⟩, fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨x', h⟩ => h ▸ x'.2⟩⟩

section halves
variable {Λ Λ' : Type} [Fintype Λ] [LinearOrder Λ] [Fintype Λ'] [LinearOrder Λ'] {r : Λ → Λ} {e : Λ → ℝ} (W : Fd Λ Λ' r e)

/-- `X` acts on the matrix of a state as `X'` from the left. -/
def IsL (X : Mat (Md Λ)) (X' : Mat (Md Λ')) : Prop := ∀ ψ, W.F (X *ᵥ ψ) = X' * W.F ψ
/-- `X` acts on the matrix of a state as `X'` from the right. -/
def IsR (X : Mat (Md Λ)) (X' : Mat (Md Λ')) : Prop := ∀ ψ, W.F (X *ᵥ ψ) = W.F ψ * X'

variable {W} {X Y : Mat (Md Λ)} {X' Y' : Mat (Md Λ')}
theorem IsL.mul (h : IsL W X X') (k : IsL W Y Y') : IsL W (X * Y) (X' * Y') := fun ψ => by rw [← mulVec_mulVec, h, k, mul_assoc]
theorem IsR.mul (h : IsR W X X') (k : IsR W Y Y') : IsR W (X * Y) (Y' * X') := fun ψ => by rw [← mulVec_mulVec, h, k, mul_assoc]
theorem IsL.add (h : IsL W X X') (k : IsL W Y Y') : IsL W (X + Y) (X' + Y') := fun ψ => by rw [add_mulVec, map_add, h, k, add_mul]
theorem IsR.add (h : IsR W X X') (k : IsR W Y Y') : IsR W (X + Y) (X' + Y') := fun ψ => by rw [add_mulVec, map_add, h, k, mul_add]
theorem IsL.sub (h : IsL W X X') (k : IsL W Y Y') : IsL W (X - Y) (X' - Y') := fun ψ => by rw [sub_mulVec, map_sub, h, k, sub_mul]
theorem IsR.sub (h : IsR W X X') (k : IsR W Y Y') : IsR W (X - Y) (X' - Y') := fun ψ => by rw [sub_mulVec, map_sub, h, k, mul_sub]
theorem IsL.neg (h : IsL W X X') : IsL W (-X) (-X') := fun ψ => by rw [neg_mulVec, map_neg, h, neg_mul]
theorem IsR.neg (h : IsR W X X') : IsR W (-X) (-X') := fun ψ => by rw [neg_mulVec, map_neg, h, mul_neg]
theorem IsL.smul (z : ℂ) (h : IsL W X X') : IsL W (z • X) (z • X') := fun ψ => by rw [smul_mulVec, map_smul, h, smul_mul_assoc]
theorem IsR.smul (z : ℂ) (h : IsR W X X') : IsR W (z • X) (z • X') := fun ψ => by rw [smul_mulVec, map_smul, h, mul_smul_comm]
theorem IsL.one : IsL W 1 1 := fun ψ => by rw [one_mulVec, one_mul]
theorem IsR.one : IsR W 1 1 := fun ψ => by rw [one_mulVec, mul_one]
theorem IsL.sum {ι : Type} (s : Finset ι) {X : ι → Mat (Md Λ)} {X' : ι → Mat (Md Λ')} (h : ∀ i, IsL W (X i) (X' i)) :
    IsL W (∑ i ∈ s, X i) (∑ i ∈ s, X' i) := fun ψ => by
  rw [sum_mulVec, map_sum, sum_mul]; exact sum_congr rfl fun i _ => h i ψ
theorem IsR.sum {ι : Type} (s : Finset ι) {X : ι → Mat (Md Λ)} {X' : ι → Mat (Md Λ')} (h : ∀ i, IsR W (X i) (X' i)) :
    IsR W (∑ i ∈ s, X i) (∑ i ∈ s, X' i) := fun ψ => by
  rw [sum_mulVec, map_sum, mul_sum]; exact sum_congr rfl fun i _ => h i ψ

theorem adj_aux (X : Mat (Md Λ)) (ψ : Finset (Md Λ) → ℂ) (Φ : Mat (Md Λ')) :
    trace (Φᴴ * W.F (Xᴴ *ᵥ ψ)) = trace ((W.F (X *ᵥ W.G Φ))ᴴ * W.F ψ) := by
  conv_lhs => rw [← W.FG Φ]
  rw [← W.inner, ← W.inner, star_mulVec, dotProduct_mulVec]
theorem IsL.H (h : IsL W X X') : IsL W Xᴴ X'ᴴ := fun ψ => ext_iff_trace_mul_left.2 fun Φ => by
  have := adj_aux (W := W) X ψ Φᴴ
  rw [conjTranspose_conjTranspose, h, W.FG, conjTranspose_mul, conjTranspose_conjTranspose] at this
  rw [this, mul_assoc]
theorem IsR.H (h : IsR W X X') : IsR W Xᴴ X'ᴴ := fun ψ => ext_iff_trace_mul_left.2 fun Φ => by
  have := adj_aux (W := W) X ψ Φᴴ
  rw [conjTranspose_conjTranspose, h, W.FG, conjTranspose_mul, conjTranspose_conjTranspose] at this
  rw [this, trace_mul_comm, ← mul_assoc, trace_mul_comm, ← mul_assoc]

/-- Expectation of an operator of the left half. -/
theorem IsL.ev (h : IsL W X X') (ψ : Finset (Md Λ) → ℂ) : ev ψ X = trace (W.F ψ * (W.F ψ)ᴴ * X') := by
  unfold EF.ev; rw [W.inner, h, ← mul_assoc, trace_mul_comm, ← mul_assoc]
/-- Expectation of an operator of the right half. -/
theorem IsR.ev (h : IsR W X X') (ψ : Finset (Md Λ) → ℂ) : ev ψ X = trace ((W.F ψ)ᴴ * W.F ψ * X') := by
  unfold EF.ev; rw [W.inner, h, ← mul_assoc]

/-! ### The operators of the left half -/
theorem L_c (x : Λ') (s : Bool) : IsL W (c (W.ι x) s) (c x s) := fun ψ => W.fl x s ψ
theorem L_n (x : Λ') (s : Bool) : IsL W (n (W.ι x) s) (n x s) := (L_c x s).H.mul (L_c x s)
theorem L_b (x : Λ') : IsL W (b (W.ι x)) (b x) := (L_c x _).mul (L_c x _)
theorem L_q (x : Λ') : IsL W (q (W.ι x)) (q x) := ((L_n x _).add (L_n x _)).sub .one
theorem L_att (x : Λ') : IsL W (att (W.ι x)) (att x) := ((L_n x _).sub (.smul _ .one)).mul ((L_n x _).sub (.smul _ .one))
theorem L_hp (x y : Λ') : IsL W (hp (W.ι x) (W.ι y)) (hp x y) := .sum _ fun s => (L_c x s).H.mul (L_c y s)

/-! ### The operators of the right half -/
theorem R_dc (x y : Λ') (s s' : Bool) :
    IsR W ((c (r (W.ι x)) s)ᴴ * c (r (W.ι y)) s') (((e (W.ι x) : ℂ) * e (W.ι y)) • (c y s' * (c x s)ᴴ)) := fun ψ => by
  rw [← mulVec_mulVec]
  rw [W.frH, W.fr]
  have h3 : P * c y s' * ((c x s)ᴴ * P) = c y s' * (c x s)ᴴ := by
    unfold c; rw [P_a, neg_mul, mul_assoc, ← mul_assoc P, P_aH, neg_mul, mul_neg, neg_neg, mul_assoc (a _)ᴴ, P_sq, mul_one]
  rw [mul_smul_comm, smul_mul_assoc, smul_smul, mul_smul_comm]
  congr 1
  calc P * (P * W.F ψ * (P * c y s')) * ((c x s)ᴴ * P) = P * P * W.F ψ * (P * c y s' * ((c x s)ᴴ * P)) := by simp only [mul_assoc]
    _ = _ := by rw [P_sq, one_mul, h3]
theorem R_cc (x y : Λ') (s s' : Bool) :
    IsR W (c (r (W.ι x)) s * c (r (W.ι y)) s') (((e (W.ι x) : ℂ) * e (W.ι y)) • (c x s * c y s')) := fun ψ => by
  rw [← mulVec_mulVec]
  rw [W.fr, W.fr]
  have h3 : P * c y s' * (P * c x s) = c x s * c y s' := by
    rw [c_c x y s s']; unfold c; rw [P_a, neg_mul, mul_assoc, ← mul_assoc P, P_sq, one_mul]
  rw [mul_smul_comm, smul_mul_assoc, smul_smul, mul_smul_comm]
  congr 1
  calc P * (P * W.F ψ * (P * c y s')) * (P * c x s) = P * P * W.F ψ * (P * c y s' * (P * c x s)) := by simp only [mul_assoc]
    _ = _ := by rw [P_sq, one_mul, h3]

section sq
variable (he : ∀ x, e x * e x = 1)
include he
omit [Fintype Λ] [LinearOrder Λ] in
theorem e_sq' (x : Λ) : (e x : ℂ) * e x = 1 := by rw [← Complex.ofReal_mul, he, Complex.ofReal_one]
theorem R_n (x : Λ') (s : Bool) : IsR W (n (r (W.ι x)) s) (1 - n x s) := by
  have h := R_dc (W := W) x x s s
  rwa [e_sq' he, one_smul, c_cH] at h
theorem R_b (x : Λ') : IsR W (b (r (W.ι x))) (b x) := by
  have h := R_cc (W := W) x x false true
  rwa [e_sq' he, one_smul] at h
theorem R_q (x : Λ') : IsR W (q (r (W.ι x))) (-q x) := by
  have h := ((R_n (W := W) he x true).add (R_n he x false)).sub .one
  have e1 : (1 - n x true + (1 - n x false) - 1 : Mat (Md Λ')) = -q x := by unfold q; abel
  rwa [e1] at h
theorem R_att (x : Λ') : IsR W (att (r (W.ι x))) (att x) := by
  have h := ((R_n (W := W) he x true).sub (.smul (1 / 2 : ℂ) .one)).mul ((R_n he x false).sub (.smul (1 / 2 : ℂ) .one))
  have e0 : ∀ s, (1 - n x s - (1 / 2 : ℂ) • 1 : Mat (Md Λ')) = -(n x s - (1 / 2 : ℂ) • 1) := fun s => by
    have : (1 : Mat (Md Λ')) = (1 / 2 : ℂ) • 1 + (1 / 2 : ℂ) • 1 := by rw [← add_smul]; norm_num
    nth_rewrite 1 [this]; abel
  have e1 : (1 - n x false - (1 / 2 : ℂ) • 1) * (1 - n x true - (1 / 2 : ℂ) • 1) = att x := by
    rw [e0, e0, neg_mul_neg]
    have h1 : Commute (n x false) (n x true) := n_comm (by simp)
    exact ((h1.sub_right ((Commute.one_right _).smul_right _)).sub_left (((Commute.one_left _).smul_left _))).eq
  rwa [e1] at h
end sq

theorem R_hp {x y : Λ'} (h : x ≠ y) : IsR W (hp (r (W.ι x)) (r (W.ι y))) (((-(e (W.ι x) * e (W.ι y)) : ℝ) : ℂ) • hp x y) := by
  have k := IsR.sum (W := W) univ fun s => R_dc x y s s
  have e1 : ∑ s, ((e (W.ι x) : ℂ) * e (W.ι y)) • (c y s * (c x s)ᴴ) = ((-(e (W.ι x) * e (W.ι y)) : ℝ) : ℂ) • hp x y := by
    unfold hp; rw [smul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [c_cH_ne (fun h' => h (congrArg Prod.fst h').symm)]; push_cast; rw [smul_neg, neg_smul]
  rwa [e1] at k

/-- A bond of the left half. -/
theorem KB_left (t J V : ℝ) (x y : Λ') (s : ℝ) (v : ℂ × ℂ) : IsL W (KB t J V (W.ι x) (W.ι y) s v) (KB t J V x y s v) := by
  have h1 := (L_hp (W := W) x y).smul v.1
  have h2 := ((L_b (W := W) x).H.mul (L_b y)).smul (v.1 ^ 2)
  have h3 := ((L_b (W := W) x).sub ((L_b y).smul (v.1 ^ 2))).smul (conj v.2)
  exact ((((((h1.add h1.H).smul _).neg).sub ((h2.add h2.H).smul _)).add (((L_q x).mul (L_q y)).smul _)).sub ((h3.add h3.H).smul _)).add
    (IsL.one.smul _)

/-- A bond of the right half: it acts from the right, and the sign of the electron hopping changes. -/
theorem KB_right (he : ∀ x, e x * e x = 1) (t J V : ℝ) {x y : Λ'} (h : x ≠ y) (s : ℝ) (v : ℂ × ℂ) :
    IsR W (KB t J V (r (W.ι x)) (r (W.ι y)) s v) (KB t J V x y (-(e (W.ι x) * e (W.ι y)) * s) v) := by
  have h1 := (R_hp (W := W) h).smul v.1
  have h2 := ((R_b (W := W) he x).H.mul (R_b he y)).smul (v.1 ^ 2)
  have h3 := ((R_b (W := W) he x).sub ((R_b he y).smul (v.1 ^ 2))).smul (conj v.2)
  have h4 := (R_q (W := W) he x).mul (R_q he y)
  rw [(b_comm h).eq] at h2
  rw [neg_mul_neg, (q_comm y x).eq] at h4
  have k := ((((((h1.add h1.H).smul ((t * s : ℝ) : ℂ)).neg).sub ((h2.add h2.H).smul (J : ℂ))).add (h4.smul (V : ℂ))).sub
    ((h3.add h3.H).smul (J : ℂ))).add (IsR.one.smul ((J * Complex.normSq v.2 : ℝ) : ℂ))
  have e1 : ((t * s : ℝ) : ℂ) • (v.1 • ((-(e (W.ι x) * e (W.ι y)) : ℝ) : ℂ) • hp x y + (v.1 • ((-(e (W.ι x) * e (W.ι y)) : ℝ) : ℂ) • hp x y)ᴴ)
      = ((t * (-(e (W.ι x) * e (W.ι y)) * s) : ℝ) : ℂ) • (v.1 • hp x y + (v.1 • hp x y)ᴴ) := by
    rw [smul_comm v.1, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, ← smul_add, smul_smul, ← Complex.ofReal_mul]
    congr 2; ring
  rw [e1] at k
  exact k
end halves
end EF
