/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.NormOnePair
import Electrons.SortedExponentials
import Electrons.FewestBonds

/-!
# The norm lemma for any number of modes, and one reflection for vectors of the list space

`pa β V = 1/2 ∑ V_ij β_j β_i`, `V` antisymmetric, complex.
* `pair_norm`: `‖e^{-A*} e^{A} ψ‖² ≤ exp(1/2 ∑ |V_ij|²) ‖ψ‖²` for `A = pa β V` (Lemma 4.4 of the paper).  Induction on the rank of `V`: `peel` finds
  orthonormal `x, y` with `V x = s ȳ`, `V y = - s x̄`; the rest of `V` kills both, so the pair `s β(x) β(y)` splits off.
* `refl_bound`: the phases on the cut disappear, the sources on the cut cost the norm of `e^{-A*} e^{A}`.
* `fewest_mul`: the argument "fewest bonds with data" for `E(d)² ≤ E(d_l) E(d_r)`.
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder

noncomputable section

namespace EF

section modes
variable {𝒰 m : Type} [Fintype 𝒰] [DecidableEq 𝒰] [Fintype m] [DecidableEq m]

/-- `β(v) = ∑ v̄_i β_i`. -/
def lv (β : 𝒰 → Matrix m m ℂ) (v : 𝒰 → ℂ) : Matrix m m ℂ := ∑ i, star (v i) • β i
/-- The pair annihilator `1/2 ∑ V_ij β_j β_i`. -/
def pa (β : 𝒰 → Matrix m m ℂ) (V : Matrix 𝒰 𝒰 ℂ) : Matrix m m ℂ := (1 / 2 : ℂ) • ∑ i, ∑ j, V i j • (β j * β i)
/-- `∑ |V_ij|²`. -/
def fro (V : Matrix 𝒰 𝒰 ℂ) : ℝ := ∑ i, ∑ j, Complex.normSq (V i j)

omit [DecidableEq 𝒰] [DecidableEq m] in
theorem lv_H (β : 𝒰 → Matrix m m ℂ) (v : 𝒰 → ℂ) : (lv β v)ᴴ = ∑ i, v i • (β i)ᴴ := by
  unfold lv; rw [conjTranspose_sum]; exact sum_congr rfl fun i _ => by rw [conjTranspose_smul, star_star]

variable {β : 𝒰 → Matrix m m ℂ}

theorem lv_lv (h : CARf β) (v w : 𝒰 → ℂ) : lv β v * lv β w = -(lv β w * lv β v) := by
  unfold lv
  rw [sum_mul_sum, sum_mul_sum, sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, h.cc i j, smul_neg, mul_comm (star (v i))]

theorem b_lvH (h : CARf β) (i : 𝒰) (w : 𝒰 → ℂ) : β i * (lv β w)ᴴ = w i • 1 - (lv β w)ᴴ * β i := by
  rw [eq_sub_iff_add_eq, lv_H, mul_sum, sum_mul, ← sum_add_distrib, sum_eq_single i]
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_add, h.cd, ite_eq_left rfl]
  · intro j _ hj; rw [mul_smul_comm, smul_mul_assoc, ← smul_add, h.cd, ite_eq_right (Ne.symm hj), smul_zero]
  · intro h'; exact absurd (mem_univ _) h'

theorem lv_lvH (h : CARf β) (v w : 𝒰 → ℂ) : lv β v * (lv β w)ᴴ = (star v ⬝ᵥ w) • 1 - (lv β w)ᴴ * lv β v := by
  conv_lhs => unfold lv
  rw [sum_mul]
  have h1 : ∀ i, star (v i) • β i * (lv β w)ᴴ = (star (v i) * w i) • 1 - (lv β w)ᴴ * (star (v i) • β i) := fun i => by
    rw [smul_mul_assoc, b_lvH h, smul_sub, smul_smul, mul_smul_comm]
  have h2 : (∑ i, star (v i) • β i) * (∑ i, star (w i) • β i)ᴴ = ∑ i, star (v i) • β i * (lv β w)ᴴ := by rw [sum_mul]; rfl
  rw [← sum_mul, h2, sum_congr rfl fun i _ => h1 i, sum_sub_distrib, ← sum_smul, ← mul_sum]; rfl

theorem bb_comm (h : CARf β) (i j k l : 𝒰) : Commute (β j * β i) (β l * β k) :=
  (comm_of_anti (h.cc _ _) (h.cc _ _)).mul_right (comm_of_anti (h.cc _ _) (h.cc _ _))
theorem pa_pa (h : CARf β) (V V' : Matrix 𝒰 𝒰 ℂ) : Commute (pa β V) (pa β V') := by
  unfold pa
  refine ((Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => ?_).smul_left _).smul_right _
  exact Commute.sum_right _ _ _ fun k _ => Commute.sum_right _ _ _ fun l _ => ((bb_comm h i j k l).smul_left _).smul_right _

omit [DecidableEq 𝒰] [DecidableEq m] in
theorem pa_add (V V' : Matrix 𝒰 𝒰 ℂ) : pa β (V + V') = pa β V + pa β V' := by
  unfold pa; rw [← smul_add, ← sum_add_distrib]; congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by rw [Matrix.add_apply, add_smul]

/-- A source that vanishes on `x` commutes with the creation of `x`. -/
theorem pa_lvH (h : CARf β) {V : Matrix 𝒰 𝒰 ℂ} (hV : Vᵀ = -V) {x : 𝒰 → ℂ} (hx : V *ᵥ x = 0) : Commute (pa β V) (lv β x)ᴴ := by
  have h1 : ∀ i j, β j * β i * (lv β x)ᴴ = (lv β x)ᴴ * (β j * β i) + (x i • β j - x j • β i) := fun i j => by
    rw [mul_assoc, b_lvH h, mul_sub, mul_smul_comm, mul_one, ← mul_assoc, b_lvH h, sub_mul, smul_mul_assoc, one_mul, mul_assoc]; abel
  have hx1 : ∀ i, ∑ j, V i j * x j = 0 := fun i => congrFun hx i
  have h2 : ∑ i, ∑ j, V i j • (x i • β j - x j • β i) = 0 := by
    simp only [smul_sub, sum_sub_distrib, smul_smul]
    rw [sum_comm]
    have e1 : ∀ j, ∑ i, (V i j * x i) • β j = 0 := fun j => by
      rw [← sum_smul]
      have : ∑ i, V i j * x i = - ∑ i, V j i * x i := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun i _ => ?_
        have := congrFun (congrFun hV j) i
        rw [transpose_apply, Matrix.neg_apply] at this
        rw [this, neg_mul]
      rw [this, hx1, neg_zero, zero_smul]
    have e2 : ∀ i, ∑ j, (V i j * x j) • β i = 0 := fun i => by rw [← sum_smul, hx1, zero_smul]
    rw [sum_congr rfl fun j _ => e1 j, sum_congr rfl fun i _ => e2 i, sub_self]
  show pa β V * (lv β x)ᴴ = (lv β x)ᴴ * pa β V
  unfold pa
  rw [smul_mul_assoc, mul_smul_comm]
  congr 1
  rw [sum_mul, mul_sum]
  have h3 : ∀ i, (∑ j, V i j • (β j * β i)) * (lv β x)ᴴ = (lv β x)ᴴ * (∑ j, V i j • (β j * β i)) + ∑ j, V i j • (x i • β j - x j • β i) := fun i => by
    rw [sum_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [smul_mul_assoc, h1, smul_add, mul_smul_comm]
  rw [sum_congr rfl fun i _ => h3 i, sum_add_distrib, h2, add_zero]

/-- The matrix of one pair. -/
def V0 (s : ℝ) (x y : 𝒰 → ℂ) : Matrix 𝒰 𝒰 ℂ := Matrix.of fun i j => (s : ℂ) * (star (y i) * star (x j) - star (x i) * star (y j))

theorem pa_V0 (h : CARf β) (s : ℝ) (x y : 𝒰 → ℂ) : pa β (V0 s x y) = (s : ℂ) • (lv β x * lv β y) := by
  have h1 : ∀ v w : 𝒰 → ℂ, lv β v * lv β w = ∑ i, ∑ j, (star (w i) * star (v j)) • (β j * β i) := fun v w => by
    unfold lv; rw [sum_mul_sum, sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [smul_mul_smul_comm, mul_comm (star (v j))]
  have h2 : ∑ i, ∑ j, V0 s x y i j • (β j * β i) = (s : ℂ) • (lv β x * lv β y - lv β y * lv β x) := by
    rw [h1, h1, ← sum_sub_distrib, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib, smul_sum]
    exact sum_congr rfl fun j _ => by rw [← sub_smul, smul_smul]; rfl
  unfold pa
  rw [h2, lv_lv h y x, sub_neg_eq_add, ← two_smul ℂ, smul_smul, smul_smul]
  congr 1; ring

omit [DecidableEq 𝒰] in
theorem V0_mulVec (s : ℝ) (x y w : 𝒰 → ℂ) : V0 s x y *ᵥ w = (s : ℂ) • ((star x ⬝ᵥ w) • star y - (star y ⬝ᵥ w) • star x) := by
  funext i
  show ∑ j, (s : ℂ) * (star (y i) * star (x j) - star (x i) * star (y j)) * w j = (s : ℂ) * ((∑ j, star (x j) * w j) * star (y i) - (∑ j, star (y j) * w j) * star (x i))
  rw [sum_mul, sum_mul, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun j _ => by ring

omit [DecidableEq 𝒰] in
theorem dot_self (v : 𝒰 → ℂ) : star v ⬝ᵥ v = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]; exact sum_congr rfl fun i _ => by rw [Complex.normSq_eq_conj_mul_self]; rfl

omit [DecidableEq 𝒰] in
theorem anti_dot {V : Matrix 𝒰 𝒰 ℂ} (hV : Vᵀ = -V) (v w : 𝒰 → ℂ) : v ⬝ᵥ (V *ᵥ w) = -((V *ᵥ v) ⬝ᵥ w) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hV, neg_mulVec, neg_dotProduct]

/-- **One pair splits off** from an antisymmetric matrix. -/
theorem peel {V : Matrix 𝒰 𝒰 ℂ} (hV : Vᵀ = -V) (h0 : V ≠ 0) : ∃ (s : ℝ) (x y : 𝒰 → ℂ), s ≠ 0 ∧ star x ⬝ᵥ x = 1 ∧ star y ⬝ᵥ y = 1 ∧ star x ⬝ᵥ y = 0 ∧
    V *ᵥ x = (s : ℂ) • star y ∧ V *ᵥ y = -((s : ℂ) • star x) := by
  haveI : Nonempty 𝒰 := by
    by_contra hn; rw [not_nonempty_iff] at hn
    exact h0 (Matrix.ext fun i => (hn.false i).elim)
  have hK : (-(Vᴴ * V)).IsHermitian := by
    unfold IsHermitian; rw [conjTranspose_neg, conjTranspose_mul, conjTranspose_conjTranspose]
  obtain ⟨e, ⟨v, hv, hv'⟩, h2⟩ := XYT.exists_lowest hK
  have hN := ev_one_pos hv
  have he : e < 0 := by
    by_contra hne
    apply h0
    refine Matrix.ext_of_mulVec_single fun ξ => ?_
    rw [zero_mulVec]
    by_contra hw
    have h3 := (Complex.le_def.1 (h2.dotProduct_mulVec_nonneg (Pi.single ξ 1))).1
    change (0 : ℂ).re ≤ (ev (Pi.single ξ 1) (-(Vᴴ * V) - (e : ℂ) • 1)).re at h3
    rw [ev_sub, ev_neg, ev_sq, ev_smul, Complex.sub_re, Complex.neg_re, Complex.re_ofReal_mul, Complex.zero_re] at h3
    have h4 := ev_one_pos hw
    have h5 := mul_nonneg (not_lt.1 hne) (ev_one_nonneg (Pi.single ξ (1 : ℂ) : 𝒰 → ℂ))
    linarith
  set N := (ev v 1).re with hNdef
  have hvv : star v ⬝ᵥ v = (N : ℂ) := by rw [dot_self, hNdef, ev_one]
  set t := (Real.sqrt N)⁻¹ with ht
  have ht2 : t * t * N = 1 := by rw [ht, ← mul_inv, Real.mul_self_sqrt hN.le, inv_mul_cancel₀ hN.ne']
  set s := Real.sqrt (-e) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s * s = -e := Real.mul_self_sqrt (by linarith)
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hs2c : (s : ℂ) * s = -(e : ℂ) := by rw [← Complex.ofReal_mul, hs2, Complex.ofReal_neg]
  let x : 𝒰 → ℂ := (t : ℂ) • v
  have hxx : star x ⬝ᵥ x = 1 := by
    show star ((t : ℂ) • v) ⬝ᵥ ((t : ℂ) • v) = 1
    rw [star_smul, smul_dotProduct, dotProduct_smul, hvv, RCLike.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    exact_mod_cast ht2
  have hM : Vᴴ *ᵥ (V *ᵥ x) = ((s : ℂ) * s) • x := by
    have h3 : (Vᴴ * V) *ᵥ v = -((e : ℂ) • v) := by rw [← hv', neg_mulVec, neg_neg]
    show Vᴴ *ᵥ (V *ᵥ ((t : ℂ) • v)) = _ • ((t : ℂ) • v)
    rw [mulVec_mulVec, mulVec_smul, h3, hs2c, neg_smul, smul_neg, smul_comm]
  let y : 𝒰 → ℂ := ((s⁻¹ : ℝ) : ℂ) • star (V *ᵥ x)
  have hsy : star y = ((s⁻¹ : ℝ) : ℂ) • (V *ᵥ x) := by
    show star (((s⁻¹ : ℝ) : ℂ) • star (V *ᵥ x)) = _
    rw [star_smul, star_star, RCLike.star_def, Complex.conj_ofReal]
  have hVx : V *ᵥ x = (s : ℂ) • star y := by
    rw [hsy, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hsc, one_smul]
  have hnn : star (V *ᵥ x) ⬝ᵥ (V *ᵥ x) = (s : ℂ) * s := by
    rw [star_mulVec, ← dotProduct_mulVec, hM, dotProduct_smul, hxx, smul_eq_mul, mul_one]
  refine ⟨s, x, y, hs0.ne', hxx, ?_, ?_, hVx, ?_⟩
  · rw [hsy, smul_dotProduct]
    show _ • ((V *ᵥ x) ⬝ᵥ (((s⁻¹ : ℝ) : ℂ) • star (V *ᵥ x))) = 1
    rw [dotProduct_smul, dotProduct_comm, hnn, smul_eq_mul, smul_eq_mul, Complex.ofReal_inv]
    field_simp
  · show star x ⬝ᵥ (((s⁻¹ : ℝ) : ℂ) • star (V *ᵥ x)) = 0
    have h3 : x ⬝ᵥ (V *ᵥ x) = 0 := by
      have h4 := anti_dot hV x x
      rw [dotProduct_comm (V *ᵥ x)] at h4
      linear_combination (1 / 2 : ℂ) * h4
    rw [dotProduct_smul, star_dotProduct_star, dotProduct_comm, h3, star_zero, smul_zero]
  · show V *ᵥ (((s⁻¹ : ℝ) : ℂ) • star (V *ᵥ x)) = _
    have h3 : V *ᵥ star (V *ᵥ x) = -star (Vᴴ *ᵥ (V *ᵥ x)) := by
      rw [star_mulVec Vᴴ, conjTranspose_conjTranspose, ← mulVec_transpose, hV, neg_mulVec, neg_neg]
    rw [mulVec_smul, h3, hM, star_smul, smul_neg, smul_smul, star_mul', RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_inv, ← mul_assoc,
      inv_mul_cancel₀ hsc, one_mul]

theorem fro_peel {V : Matrix 𝒰 𝒰 ℂ} {s : ℝ} {x y : 𝒰 → ℂ} (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) (hxy : star x ⬝ᵥ y = 0)
    (h1 : V *ᵥ x = (s : ℂ) • star y) (h2 : V *ᵥ y = -((s : ℂ) • star x)) : fro V = 2 * s ^ 2 + fro (V - V0 s x y) := by
  have hyx : star y ⬝ᵥ x = 0 := by rw [← star_star x, star_dotProduct_star, hxy, star_zero]
  have T : ∀ U : Matrix 𝒰 𝒰 ℂ, U *ᵥ x = (s : ℂ) • star y → U *ᵥ y = -((s : ℂ) • star x) → ∑ i, ∑ j, U i j * conj (V0 s x y i j) = ((2 * s ^ 2 : ℝ) : ℂ) := by
    intro U hU1 hU2
    have e1 : ∑ i, ∑ j, U i j * conj (V0 s x y i j) = (s : ℂ) * (y ⬝ᵥ (U *ᵥ x) - x ⬝ᵥ (U *ᵥ y)) := by
      show _ = (s : ℂ) * ((∑ i, y i * ∑ j, U i j * x j) - ∑ i, x i * ∑ j, U i j * y j)
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [V0, of_apply, map_mul, map_sub, Complex.conj_ofReal, RCLike.star_def, Complex.conj_conj]; ring
    rw [e1, hU1, hU2, dotProduct_smul, dotProduct_neg, dotProduct_smul, dotProduct_comm y, dotProduct_comm x, hy, hx]
    simp only [smul_eq_mul]; push_cast; ring
  have t1 := T V h1 h2
  have t2 := T (V0 s x y) (by rw [V0_mulVec, hx, hyx, one_smul, zero_smul, sub_zero]) (by rw [V0_mulVec, hy, hxy, one_smul, zero_smul, zero_sub, smul_neg])
  have r1 : ∑ i, ∑ j, (V i j * conj (V0 s x y i j)).re = 2 * s ^ 2 := by
    have := congrArg Complex.re t1
    simpa only [Complex.re_sum, Complex.ofReal_re] using this
  have r2 : fro (V0 s x y) = 2 * s ^ 2 := by
    have := congrArg Complex.re t2
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.mul_conj] at this
    exact this
  have r3 : fro (V - V0 s x y) = fro V + fro (V0 s x y) - 2 * ∑ i, ∑ j, (V i j * conj (V0 s x y i j)).re := by
    unfold fro
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [Matrix.sub_apply, Complex.normSq_sub]
  rw [r3, r1, r2]; ring

theorem exp_comm {X Y : Matrix m m ℂ} (h : Commute X Y) : Commute (NormedSpace.exp X) (NormedSpace.exp Y) := by
  have h1 : Y * NormedSpace.exp X = NormedSpace.exp X * Y := exp_inter h.eq.symm
  exact exp_inter h1.symm

/-- **The norm lemma.** -/
theorem pair_norm (h : CARf β) : ∀ (N : ℕ) (V : Matrix 𝒰 𝒰 ℂ), Vᵀ = -V → Module.finrank ℂ (LinearMap.range V.mulVecLin) ≤ N → ∀ ψ : m → ℂ,
    (ev ((NormedSpace.exp (-(pa β V)ᴴ) * NormedSpace.exp (pa β V)) *ᵥ ψ) 1).re ≤ Real.exp (fro V / 2) * (ev ψ 1).re := by
  intro N
  induction N with
  | zero =>
    intro V _ hN ψ
    have h1 : LinearMap.range V.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hN)
    have h2 : V = 0 := by
      have h3 := LinearMap.range_eq_bot.1 h1
      refine Matrix.ext_of_mulVec_single fun ξ => ?_
      rw [zero_mulVec]; exact LinearMap.congr_fun h3 (Pi.single ξ 1)
    subst h2
    simp [pa, fro]
  | succ N ih =>
    intro V hV hN ψ
    by_cases h0 : V = 0
    · subst h0; simp [pa, fro]
    obtain ⟨s, x, y, hs, hx, hy, hxy, hVx, hVy⟩ := peel hV h0
    have hyx : star y ⬝ᵥ x = 0 := by rw [← star_star x, star_dotProduct_star, hxy, star_zero]
    set V1 := V - V0 s x y with hV1
    have hV1x : V1 *ᵥ x = 0 := by rw [hV1, sub_mulVec, hVx, V0_mulVec, hx, hyx, one_smul, zero_smul, sub_zero, sub_self]
    have hV1y : V1 *ᵥ y = 0 := by rw [hV1, sub_mulVec, hVy, V0_mulVec, hy, hxy, one_smul, zero_smul, zero_sub, smul_neg, sub_self]
    have hV1t : V1ᵀ = -V1 := by
      have : (V0 s x y)ᵀ = -V0 s x y := by ext i j; simp only [V0, transpose_apply, of_apply, Matrix.neg_apply]; ring
      rw [hV1, transpose_sub, hV, this]; abel
    -- the rank falls
    have hlt : LinearMap.range V1.mulVecLin < LinearMap.range V.mulVecLin := by
      refine lt_of_le_of_ne ?_ fun heq => ?_
      · rintro _ ⟨v, rfl⟩
        refine ⟨v - ((star x ⬝ᵥ v) • x + (star y ⬝ᵥ v) • y), ?_⟩
        show V *ᵥ _ = V1 *ᵥ v
        rw [hV1, sub_mulVec, mulVec_sub, mulVec_add, mulVec_smul, mulVec_smul, hVx, hVy, V0_mulVec]
        congr 1
        rw [smul_sub, smul_neg, ← sub_eq_add_neg, smul_comm (s : ℂ), smul_comm (s : ℂ)]
      · have h1 : V *ᵥ x ∈ LinearMap.range V1.mulVecLin := heq ▸ ⟨x, rfl⟩
        obtain ⟨w, hw⟩ := h1
        change V1 *ᵥ w = V *ᵥ x at hw
        have h2 := anti_dot hV1t y w
        rw [hw, hVx, hV1y, zero_dotProduct, neg_zero, dotProduct_smul, dotProduct_comm, hy, smul_eq_mul, mul_one] at h2
        exact hs (by exact_mod_cast h2)
    have hN1 : Module.finrank ℂ (LinearMap.range V1.mulVecLin) ≤ N :=
      Nat.lt_succ_iff.1 (lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hlt) hN)
    have key := ih V1 hV1t hN1
    -- the pair
    set b := lv β x * lv β y with hb
    set C0 := (s : ℂ) • b with hC0
    set C1 := pa β V1 with hC1
    have hC : pa β V = C0 + C1 := by
      have : V = V0 s x y + V1 := by rw [hV1]; abel
      rw [this, pa_add, pa_V0 h]
    have xx : lv β x * lv β x = 0 := neg_self1 (lv_lv h x x)
    have yy : lv β y * lv β y = 0 := neg_self1 (lv_lv h y y)
    have xyH : (lv β x)ᴴ * lv β y = -(lv β y * (lv β x)ᴴ) := by rw [lv_lvH h, hyx, zero_smul, zero_sub, neg_neg]
    have b0 : b * b = 0 := by
      have : b * b = lv β x * (lv β y * lv β x) * lv β y := by rw [hb]; simp only [mul_assoc]
      rw [this, lv_lv h y x, mul_neg, ← mul_assoc, xx, zero_mul, neg_zero, zero_mul]
    have b1 : b * bᴴ * b = b := by
      have y3 : lv β y * (lv β y)ᴴ * lv β y = lv β y := by rw [lv_lvH h, hy, one_smul, sub_mul, one_mul, mul_assoc, yy, mul_zero, sub_zero]
      have x3 : lv β x * (lv β x)ᴴ * lv β x = lv β x := by rw [lv_lvH h, hx, one_smul, sub_mul, one_mul, mul_assoc, xx, mul_zero, sub_zero]
      have c1 : Commute ((lv β x)ᴴ * lv β x) (lv β y) := comm_of_anti xyH (lv_lv h x y)
      calc b * bᴴ * b = lv β x * (lv β y * (lv β y)ᴴ) * (((lv β x)ᴴ * lv β x) * lv β y) := by rw [hb, conjTranspose_mul]; simp only [mul_assoc]
        _ = lv β x * (lv β y * (lv β y)ᴴ * lv β y) * ((lv β x)ᴴ * lv β x) := by rw [c1.eq]; simp only [mul_assoc]
        _ = lv β x * (((lv β x)ᴴ * lv β x) * lv β y) := by rw [y3, c1.eq, mul_assoc]
        _ = lv β x * (lv β x)ᴴ * lv β x * lv β y := by simp only [mul_assoc]
        _ = b := by rw [x3]
    have c01 : Commute C0 C1 := by rw [hC0, hb, ← pa_V0 h]; exact pa_pa h _ _
    have c10 : Commute C1 C0ᴴ := by
      rw [hC0, conjTranspose_smul, hb, conjTranspose_mul]
      exact ((pa_lvH h hV1t hV1y).mul_right (pa_lvH h hV1t hV1x)).smul_right _
    have c01H : Commute C0ᴴ C1ᴴ := by
      show C0ᴴ * C1ᴴ = C1ᴴ * C0ᴴ
      rw [← conjTranspose_mul, ← conjTranspose_mul, c01.eq]
    have c10H : Commute C1ᴴ C0 := by
      have := congrArg conjTranspose c10.eq
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at this
      exact this.symm
    have e0 : NormedSpace.exp C0 = 1 + (s : ℂ) • b := exp_sq_zero (by rw [hC0, smul_mul_smul_comm, b0, smul_zero])
    have e0' : NormedSpace.exp (-C0ᴴ) = 1 - (s : ℂ) • bᴴ := by
      rw [exp_sq_zero (by rw [neg_mul_neg, ← conjTranspose_mul, hC0, smul_mul_smul_comm, b0, smul_zero, conjTranspose_zero]), hC0, conjTranspose_smul,
        RCLike.star_def, Complex.conj_ofReal, sub_eq_add_neg]
    have split : NormedSpace.exp (-(pa β V)ᴴ) * NormedSpace.exp (pa β V)
        = ((1 - (s : ℂ) • bᴴ) * (1 + (s : ℂ) • b)) * (NormedSpace.exp (-C1ᴴ) * NormedSpace.exp C1) := by
      have a1 : -(C0 + C1)ᴴ = -C0ᴴ + -C1ᴴ := by rw [conjTranspose_add, neg_add]
      rw [hC, a1, Matrix.exp_add_of_commute _ _ (c01H.neg_left.neg_right), Matrix.exp_add_of_commute _ _ c01, ← e0, ← e0']
      have a2 := (exp_comm (c10H.neg_left)).eq
      calc _ = NormedSpace.exp (-C0ᴴ) * (NormedSpace.exp (-C1ᴴ) * NormedSpace.exp C0) * NormedSpace.exp C1 := by simp only [mul_assoc]
        _ = _ := by rw [a2]; simp only [mul_assoc]
    rw [split, ← mulVec_mulVec]
    refine (one_pair b0 b1 s _).trans ?_
    refine (mul_le_mul_of_nonneg_left (key ψ) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← mul_assoc, ← Real.exp_add, fro_peel hx hy hxy hVx hVy]
    congr 2; ring
end modes
end EF
