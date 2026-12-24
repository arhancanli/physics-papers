/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Measurement.Flow
import Electrons.Norm

/-!
# One weak measurement keeps the cone

`Tr n Λ` = triples `(u, v, z)`: `u` an operator, `v_x` operators, `z` a number; they stand for `g ↦ u + 2 Re ∑ conj (g_x) v_x + z ⟨g, Z g⟩`, `g ∈ ℂ^Λ`.
`Cone Z`: this is `≥ 0` for every `g` and every state, and `z ≥ 0`.
`mode Y t` = generator of one weak measurement of the Hermitian `Y`, after which `g` moves by `± ε t` (the sign is the outcome).  `mode_tan`: it is tangent to the cone:
the map `½ ∑_± K_± F(g ± ε t) K_±`, `K_± = 1 - ε²Y²/2 ± ε Y`, keeps the cone, and its derivative in `δ = ε²` is `mode Y t`.
-/

open Matrix Finset Filter Topology
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace EM
open EF

variable {n Λ : Type} [Fintype n] [DecidableEq n] [Fintype Λ]

/-- Triples `(u, v, z)`. -/
abbrev Tr (n Λ : Type) [Fintype n] [DecidableEq n] [Fintype Λ] : Type := Matrix n n ℂ × (Λ → Matrix n n ℂ) × ℝ

/-- The value of the function at `g` in the state `ψ`. -/
def val (Z : Matrix Λ Λ ℂ) (w : Tr n Λ) (g : Λ → ℂ) (ψ : n → ℂ) : ℝ :=
  (ev ψ w.1).re + 2 * ∑ x, (conj (g x) * ev ψ (w.2.1 x)).re + w.2.2 * (ev g Z).re * (ev ψ 1).re
/-- The cone. -/
def Cone (Z : Matrix Λ Λ ℂ) : Set (Tr n Λ) := {w | 0 ≤ w.2.2 ∧ ∀ g ψ, 0 ≤ val Z w g ψ}

theorem ev_contX (ψ : n → ℂ) : Continuous fun X : Matrix n n ℂ => ev ψ X := by
  unfold ev; exact continuous_const.dotProduct (Continuous.matrix_mulVec continuous_id continuous_const)

theorem Cone_closed (Z : Matrix Λ Λ ℂ) : IsClosed (Cone (n := n) Z) := by
  have h : Cone (n := n) Z = {w | 0 ≤ w.2.2} ∩ ⋂ g, ⋂ ψ, {w | 0 ≤ val Z w g ψ} := by ext w; simp [Cone]
  rw [h]
  refine (isClosed_le continuous_const (continuous_snd.comp continuous_snd)).inter (isClosed_iInter fun g => isClosed_iInter fun ψ => isClosed_le continuous_const ?_)
  unfold val
  refine ((Complex.continuous_re.comp ((ev_contX ψ).comp continuous_fst)).add (continuous_const.mul (continuous_finset_sum _ fun x _ => ?_))).add ?_
  · exact Complex.continuous_re.comp (continuous_const.mul ((ev_contX ψ).comp ((continuous_apply x).comp (continuous_fst.comp continuous_snd))))
  · exact ((continuous_snd.comp continuous_snd).mul continuous_const).mul continuous_const

theorem val_mid (Z : Matrix Λ Λ ℂ) (v w : Tr n Λ) (g : Λ → ℂ) (ψ : n → ℂ) : val Z ((1 / 2 : ℝ) • (v + w)) g ψ = (val Z v g ψ + val Z w g ψ) / 2 := by
  have h : ∀ X Y : Matrix n n ℂ, ev ψ ((1 / 2 : ℝ) • (X + Y)) = ((1 / 2 : ℝ) : ℂ) * (ev ψ X + ev ψ Y) := fun X Y => by rw [rsm, ev_smul, ev_add]
  have h2 : ∑ x, (conj (g x) * ev ψ (((1 / 2 : ℝ) • (v + w)).2.1 x)).re = (∑ x, (conj (g x) * ev ψ (v.2.1 x)).re + ∑ x, (conj (g x) * ev ψ (w.2.1 x)).re) / 2 := by
    rw [← sum_add_distrib, sum_div]
    refine sum_congr rfl fun x _ => ?_
    show (conj (g x) * ev ψ ((1 / 2 : ℝ) • (v.2.1 x + w.2.1 x))).re = _
    rw [h, show conj (g x) * (((1 / 2 : ℝ) : ℂ) * (ev ψ (v.2.1 x) + ev ψ (w.2.1 x))) = ((1 / 2 : ℝ) : ℂ) * (conj (g x) * ev ψ (v.2.1 x) + conj (g x) * ev ψ (w.2.1 x)) by ring,
      Complex.re_ofReal_mul, Complex.add_re]; ring
  have h3 : (ev ψ ((1 / 2 : ℝ) • (v + w)).1).re = ((ev ψ v.1).re + (ev ψ w.1).re) / 2 := by
    show (ev ψ ((1 / 2 : ℝ) • (v.1 + w.1))).re = _
    rw [h, Complex.re_ofReal_mul, Complex.add_re]; ring
  have h4 : ((1 / 2 : ℝ) • (v + w)).2.2 = (1 / 2 : ℝ) * (v.2.2 + w.2.2) := rfl
  unfold val; rw [h2, h3, h4]; ring

theorem Cone_mid (Z : Matrix Λ Λ ℂ) : ∀ v ∈ Cone (n := n) Z, ∀ w ∈ Cone (n := n) Z, (1 / 2 : ℝ) • (v + w) ∈ Cone (n := n) Z := fun v hv w hw => by
  refine ⟨?_, fun g ψ => ?_⟩
  · show 0 ≤ (1 / 2 : ℝ) * (v.2.2 + w.2.2)
    have := hv.1; have := hw.1; positivity
  · rw [val_mid]; have := hv.2 g ψ; have := hw.2 g ψ; positivity

/-! ### Three kinds of maps -/
/-- `(u, v, z) ↦ (A u B, A v_x B, 0)`. -/
def T1 (A B : Matrix n n ℂ) : Tr n Λ →L[ℝ] Tr n Λ where
  toFun w := (A * w.1 * B, fun x => A * w.2.1 x * B, 0)
  map_add' v w := by
    refine Prod.ext ?_ (Prod.ext (funext fun x => ?_) (add_zero _).symm)
    · show A * (v.1 + w.1) * B = A * v.1 * B + A * w.1 * B
      rw [mul_add, add_mul]
    · show A * (v.2.1 x + w.2.1 x) * B = A * v.2.1 x * B + A * w.2.1 x * B
      rw [mul_add, add_mul]
  map_smul' c w := by
    refine Prod.ext ?_ (Prod.ext (funext fun x => ?_) (mul_zero _).symm)
    · show A * (c • w.1) * B = c • (A * w.1 * B)
      rw [mul_smul_comm, smul_mul_assoc]
    · show A * (c • w.2.1 x) * B = c • (A * w.2.1 x * B)
      rw [mul_smul_comm, smul_mul_assoc]
  cont := by
    refine ((continuous_const.mul continuous_fst).mul continuous_const).prodMk ((continuous_pi fun x => ?_).prodMk continuous_const)
    exact (continuous_const.mul ((continuous_apply x).comp (continuous_fst.comp continuous_snd))).mul continuous_const
/-- `(u, v, z) ↦ (∑ conj (t_x) A v_x B, 0, 0)`. -/
def T2 (t : Λ → ℂ) (A B : Matrix n n ℂ) : Tr n Λ →L[ℝ] Tr n Λ where
  toFun w := (∑ x, conj (t x) • (A * w.2.1 x * B), 0, 0)
  map_add' v w := by
    refine Prod.ext ?_ (Prod.ext (add_zero _).symm (add_zero _).symm)
    show ∑ x, conj (t x) • (A * (v.2.1 x + w.2.1 x) * B) = ∑ x, conj (t x) • (A * v.2.1 x * B) + ∑ x, conj (t x) • (A * w.2.1 x * B)
    rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => by rw [mul_add, add_mul, smul_add]
  map_smul' c w := by
    refine Prod.ext ?_ (Prod.ext (smul_zero _).symm (mul_zero _).symm)
    show ∑ x, conj (t x) • (A * (c • w.2.1 x) * B) = c • ∑ x, conj (t x) • (A * w.2.1 x * B)
    rw [smul_sum]; exact sum_congr rfl fun x _ => by rw [mul_smul_comm, smul_mul_assoc, smul_comm]
  cont := by
    refine (continuous_finset_sum _ fun x _ => ?_).prodMk continuous_const
    exact ((continuous_const.mul ((continuous_apply x).comp (continuous_fst.comp continuous_snd))).mul continuous_const).const_smul (conj (t x))
/-- `(u, v, z) ↦ (z M, z τ_x N, z r)`. -/
def T3 (M N : Matrix n n ℂ) (τ : Λ → ℂ) (r : ℝ) : Tr n Λ →L[ℝ] Tr n Λ where
  toFun w := (w.2.2 • M, fun x => w.2.2 • (τ x • N), w.2.2 * r)
  map_add' v w := by
    refine Prod.ext ?_ (Prod.ext (funext fun x => ?_) (add_mul _ _ _))
    · exact add_smul _ _ _
    · exact add_smul _ _ _
  map_smul' c w := by
    refine Prod.ext ?_ (Prod.ext (funext fun x => ?_) (mul_assoc _ _ _))
    · exact mul_smul _ _ _
    · exact mul_smul _ _ _
  cont := by
    have h : Continuous fun w : Tr n Λ => w.2.2 := continuous_snd.comp continuous_snd
    have h1 : Continuous fun w : Tr n Λ => w.2.2 • M := h.smul continuous_const
    have h2 : Continuous fun w : Tr n Λ => fun x : Λ => w.2.2 • (τ x • N) := continuous_pi fun x => h.smul continuous_const
    exact h1.prodMk (h2.prodMk (h.mul continuous_const))

variable (Z : Matrix Λ Λ ℂ) (Y : Matrix n n ℂ) (t : Λ → ℂ)
/-- **The generator of one weak measurement** of `Y`, after which `g` moves by `± ε t`. -/
def mode : Tr n Λ →L[ℝ] Tr n Λ :=
  T1 Y Y - (1 / 2 : ℝ) • (T1 (Y * Y) 1 + T1 1 (Y * Y)) + (2 : ℝ) • (T2 t 1 Y + T2 t Y 1) + T3 ((ev t Z).re • 1) ((2 : ℝ) • Y) (Z *ᵥ t) 0
/-- Higher orders. -/
def mode2 (c : ℝ) : Tr n Λ →L[ℝ] Tr n Λ := (1 / 4 : ℝ) • T1 (Y * Y) (Y * Y) - (T2 t (Y * Y) Y + T2 t Y (Y * Y)) + T3 0 (-(Y * Y * Y)) (Z *ᵥ t) (c / 4)
def mode3 : Tr n Λ →L[ℝ] Tr n Λ := T3 (((ev t Z).re / 4) • (Y * Y * (Y * Y))) 0 (Z *ᵥ t) 0
def Pd (c δ : ℝ) (w : Tr n Λ) : Tr n Λ := w + δ • mode Z Y t w + δ ^ 2 • mode2 Z Y t c w + δ ^ 3 • mode3 Z Y t w

/-- `B X B + δ Y X Y` and `B X Y + Y X B`, `B = 1 - δ Y²/2`. -/
def A0 (δ : ℝ) (X : Matrix n n ℂ) : Matrix n n ℂ := (1 - (δ / 2) • (Y * Y)) * X * (1 - (δ / 2) • (Y * Y)) + δ • (Y * X * Y)
def A1 (δ : ℝ) (X : Matrix n n ℂ) : Matrix n n ℂ := (1 - (δ / 2) • (Y * Y)) * X * Y + Y * X * (1 - (δ / 2) • (Y * Y))

theorem Pd_u (c δ : ℝ) (w : Tr n Λ) : (Pd Z Y t c δ w).1 = A0 Y δ w.1 + (2 * δ) • ∑ x, conj (t x) • A1 Y δ (w.2.1 x) + (w.2.2 * δ * (ev t Z).re) • A0 Y δ 1 := by
  have h : ∑ x, conj (t x) • A1 Y δ (w.2.1 x) = (∑ x, conj (t x) • (1 * w.2.1 x * Y) + ∑ x, conj (t x) • (Y * w.2.1 x * 1))
      - (δ / 2) • (∑ x, conj (t x) • (Y * Y * w.2.1 x * Y) + ∑ x, conj (t x) • (Y * w.2.1 x * (Y * Y))) := by
    rw [← sum_add_distrib, ← sum_add_distrib, smul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold A1
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add]
    simp only [smul_comm (conj (t x)) (δ / 2)]; abel
  rw [h]
  show w.1 + δ • ((Y * w.1 * Y - (1 / 2 : ℝ) • (Y * Y * w.1 * 1 + 1 * w.1 * (Y * Y))
      + (2 : ℝ) • (∑ x, conj (t x) • (1 * w.2.1 x * Y) + ∑ x, conj (t x) • (Y * w.2.1 x * 1))) + w.2.2 • ((ev t Z).re • 1))
    + δ ^ 2 • (((1 / 4 : ℝ) • (Y * Y * w.1 * (Y * Y)) - (∑ x, conj (t x) • (Y * Y * w.2.1 x * Y) + ∑ x, conj (t x) • (Y * w.2.1 x * (Y * Y)))) + w.2.2 • (0 : Matrix n n ℂ))
    + δ ^ 3 • (w.2.2 • (((ev t Z).re / 4) • (Y * Y * (Y * Y)))) = _
  unfold A0
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  module

theorem Pd_v (c δ : ℝ) (w : Tr n Λ) (x : Λ) : (Pd Z Y t c δ w).2.1 x = A0 Y δ (w.2.1 x) + (w.2.2 * δ) • ((Z *ᵥ t) x • A1 Y δ 1) := by
  show w.2.1 x + δ • ((Y * w.2.1 x * Y - (1 / 2 : ℝ) • (Y * Y * w.2.1 x * 1 + 1 * w.2.1 x * (Y * Y)) + (2 : ℝ) • ((0 : Matrix n n ℂ) + 0)) + w.2.2 • ((Z *ᵥ t) x • ((2 : ℝ) • Y)))
    + δ ^ 2 • (((1 / 4 : ℝ) • (Y * Y * w.2.1 x * (Y * Y)) - ((0 : Matrix n n ℂ) + 0)) + w.2.2 • ((Z *ᵥ t) x • -(Y * Y * Y)))
    + δ ^ 3 • (w.2.2 • ((Z *ᵥ t) x • (0 : Matrix n n ℂ))) = _
  unfold A0 A1
  generalize (Z *ᵥ t) x = τ
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  simp only [rsm]
  push_cast
  module

theorem Pd_z (c δ : ℝ) (w : Tr n Λ) : (Pd Z Y t c δ w).2.2 = w.2.2 * (1 + δ ^ 2 * c / 4) := by
  show w.2.2 + δ * (((0 : ℝ) - (1 / 2) * (0 + 0) + 2 * (0 + 0)) + w.2.2 * 0) + δ ^ 2 * (((1 / 4) * 0 - (0 + 0)) + w.2.2 * (c / 4)) + δ ^ 3 * (w.2.2 * 0) = _
  ring

/-- `K_± = 1 - ε²Y²/2 ± ε Y`. -/
def Ko (ε : ℝ) : Matrix n n ℂ := 1 - (ε ^ 2 / 2) • (Y * Y) + ε • Y

variable {Y} (hY : Yᴴ = Y)
include hY in
theorem Ko_H (ε : ℝ) : (Ko Y ε)ᴴ = Ko Y ε := by
  unfold Ko; simp only [rsm]
  simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, conjTranspose_mul, hY, RCLike.star_def, Complex.conj_ofReal]
theorem Ko_sand (ε : ℝ) (X : Matrix n n ℂ) : Ko Y ε * X * Ko Y ε = A0 Y (ε ^ 2) X + ε • A1 Y (ε ^ 2) X := by
  unfold Ko A0 A1
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
  rw [show ε ^ 2 = ε * ε by ring]; abel
theorem ev_sand {M : Matrix n n ℂ} (X : Matrix n n ℂ) (ψ : n → ℂ) : ev (M *ᵥ ψ) X = ev ψ (Mᴴ * X * M) := by
  unfold ev; rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
include hY in
theorem ev_Ko (ε : ℝ) (X : Matrix n n ℂ) (ψ : n → ℂ) : ev (Ko Y ε *ᵥ ψ) X = ev ψ (A0 Y (ε ^ 2) X) + ε * ev ψ (A1 Y (ε ^ 2) X) := by
  rw [ev_sand, Ko_H hY, Ko_sand, ev_add, rsm, ev_smul]

variable {Z} (hZ : Z.PosSemidef)
include hZ in
theorem ev_shift (g : Λ → ℂ) (ε : ℝ) : (ev (g + (ε : ℂ) • t) Z).re = (ev g Z).re + 2 * ε * (star g ⬝ᵥ (Z *ᵥ t)).re + ε ^ 2 * (ev t Z).re := by
  have h1 : star t ⬝ᵥ (Z *ᵥ g) = conj (star g ⬝ᵥ (Z *ᵥ t)) := by
    rw [starRingEnd_apply, ← star_dotProduct_star, star_star, star_mulVec, hZ.1.eq, ← dotProduct_mulVec]
  have h2 : ev (g + (ε : ℂ) • t) Z = ev g Z + ε * (star g ⬝ᵥ (Z *ᵥ t)) + ε * (star t ⬝ᵥ (Z *ᵥ g)) + ε * ε * ev t Z := by
    unfold ev
    simp only [star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, RCLike.star_def, Complex.conj_ofReal]
    ring
  rw [h2, h1]
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.conj_re, ← Complex.ofReal_mul]; ring

include hY hZ in
/-- **The two outcomes**: the new function is the average over the outcomes plus a term that is `≥ 0`. -/
theorem val_Pd (c ε : ℝ) (w : Tr n Λ) (g : Λ → ℂ) (ψ : n → ℂ) :
    val Z (Pd Z Y t c (ε ^ 2) w) g ψ = (val Z w (g + (ε : ℂ) • t) (Ko Y ε *ᵥ ψ) + val Z w (g + ((-ε : ℝ) : ℂ) • t) (Ko Y (-ε) *ᵥ ψ)) / 2
      + w.2.2 * (ev g Z).re * ((1 + (ε ^ 2) ^ 2 * c / 4) * (ev ψ 1).re - (ev ψ (A0 Y (ε ^ 2) 1)).re) := by
  have hm : (-ε) ^ 2 = ε ^ 2 := by ring
  unfold val
  simp only [ev_shift t hZ, ev_Ko hY, hm, Pd_z, Pd_u]
  have e1 : ∑ x, (conj (g x) * ev ψ ((Pd Z Y t c (ε ^ 2) w).2.1 x)).re = ∑ x, (conj (g x) * ev ψ (A0 Y (ε ^ 2) (w.2.1 x))).re
      + w.2.2 * ε ^ 2 * ((star g ⬝ᵥ (Z *ᵥ t)) * ev ψ (A1 Y (ε ^ 2) 1)).re := by
    rw [dotProduct, sum_mul, Complex.re_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [Pd_v, ev_add, rsm, ev_smul, ev_smul, mul_add, Complex.add_re, ← Complex.re_ofReal_mul, Pi.star_apply, RCLike.star_def]
    congr 2; ring
  have e2 : ∀ s : ℝ, ∑ x, (conj ((g + (s : ℂ) • t) x) * (ev ψ (A0 Y (ε ^ 2) (w.2.1 x)) + s * ev ψ (A1 Y (ε ^ 2) (w.2.1 x)))).re
      = ∑ x, (conj (g x) * ev ψ (A0 Y (ε ^ 2) (w.2.1 x))).re + s * (∑ x, (conj (g x) * ev ψ (A1 Y (ε ^ 2) (w.2.1 x))).re + ∑ x, (conj (t x) * ev ψ (A0 Y (ε ^ 2) (w.2.1 x))).re)
        + s ^ 2 * ∑ x, (conj (t x) * ev ψ (A1 Y (ε ^ 2) (w.2.1 x))).re := fun s => by
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, Complex.conj_ofReal]
    simp only [← Complex.re_ofReal_mul, ← Complex.add_re]
    congr 1; push_cast; ring
  have e3 : (ev ψ (∑ x, conj (t x) • A1 Y (ε ^ 2) (w.2.1 x))).re = ∑ x, (conj (t x) * ev ψ (A1 Y (ε ^ 2) (w.2.1 x))).re := by
    rw [ev_sum, Complex.re_sum]; exact sum_congr rfl fun x _ => by rw [ev_smul]
  have e4 : (star g ⬝ᵥ (Z *ᵥ t) * ev ψ (A1 Y (ε ^ 2) 1)).re = (star g ⬝ᵥ (Z *ᵥ t)).re * (ev ψ (A1 Y (ε ^ 2) 1)).re := by
    have h : (ev ψ (A1 Y (ε ^ 2) 1)).im = 0 := by
      have h1 : (A1 Y (ε ^ 2) 1)ᴴ = A1 Y (ε ^ 2) 1 := by
        unfold A1; simp only [rsm]
        simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, conjTranspose_mul, hY, RCLike.star_def, Complex.conj_ofReal, mul_one]
        rw [add_comm]
      have h2 := ev_H ψ (A1 Y (ε ^ 2) 1)
      rw [h1] at h2
      exact Complex.conj_eq_iff_im.1 h2.symm
    rw [Complex.mul_re, h, mul_zero, sub_zero]
  rw [e1, e2, e2, e4]
  simp only [ev_add, rsm, ev_smul, Complex.add_re, Complex.re_ofReal_mul, e3]
  ring

theorem A0_one (δ : ℝ) : A0 Y δ 1 = 1 + (δ ^ 2 / 4) • (Y * Y * (Y * Y)) := by
  unfold A0
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  module

theorem ev_re_le (ψ : n → ℂ) (X : Matrix n n ℂ) : (ev ψ X).re ≤ ‖X‖ * (ev ψ 1).re := by
  have h1 : ev ψ 1 = ((ev ψ 1).re : ℂ) := by
    refine (Complex.conj_eq_iff_re.1 ?_).symm
    rw [← ev_H, conjTranspose_one]
  have h2 : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ n)‖ ^ 2 = (ev ψ 1).re := by
    rw [EuclideanSpace.norm_sq_eq, ev_one]; exact sum_congr rfl fun i _ => (Complex.normSq_eq_norm_sq _).symm
  have h3 : ev ψ X = inner ℂ (WithLp.toLp 2 ψ : EuclideanSpace ℂ n) (WithLp.toLp 2 (X *ᵥ ψ) : EuclideanSpace ℂ n) := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]; rfl
  have h4 := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 ψ : EuclideanSpace ℂ n) (WithLp.toLp 2 (X *ᵥ ψ) : EuclideanSpace ℂ n)
  have h5 : ‖(WithLp.toLp 2 (X *ᵥ ψ) : EuclideanSpace ℂ n)‖ ≤ ‖X‖ * ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ n)‖ := Matrix.l2_opNorm_mulVec X (WithLp.toLp 2 ψ)
  have h6 := mul_le_mul_of_nonneg_left h5 (norm_nonneg (WithLp.toLp 2 ψ : EuclideanSpace ℂ n))
  rw [← h2]
  refine (Complex.re_le_norm _).trans ?_
  rw [h3]; exact h4.trans (h6.trans (le_of_eq (by ring)))

include hY hZ in
/-- **One weak measurement keeps the cone.** -/
theorem mode_tan : Tan (Cone (n := n) Z) (mode Z Y t) := by
  refine Tan.poly (L2 := mode2 Z Y t ‖Y * Y * (Y * Y)‖) (L3 := mode3 Z Y t) fun δ hδ w hw => ?_
  show Pd Z Y t ‖Y * Y * (Y * Y)‖ δ w ∈ Cone (n := n) Z
  refine ⟨?_, fun g ψ => ?_⟩
  · rw [Pd_z]; exact mul_nonneg hw.1 (by positivity)
  · have e : δ = Real.sqrt δ ^ 2 := (Real.sq_sqrt hδ).symm
    rw [e, val_Pd t hY hZ]
    generalize Real.sqrt δ = ε
    have h1 := hw.2 (g + (ε : ℂ) • t) (Ko Y ε *ᵥ ψ)
    have h2 := hw.2 (g + ((-ε : ℝ) : ℂ) • t) (Ko Y (-ε) *ᵥ ψ)
    have h3 : 0 ≤ (ev g Z).re := (Complex.le_def.1 (hZ.dotProduct_mulVec_nonneg g)).1
    have h4 : 0 ≤ (1 + (ε ^ 2) ^ 2 * ‖Y * Y * (Y * Y)‖ / 4) * (ev ψ 1).re - (ev ψ (A0 Y (ε ^ 2) 1)).re := by
      rw [A0_one, ev_add, rsm, ev_smul, Complex.add_re, Complex.re_ofReal_mul]
      have := mul_le_mul_of_nonneg_left (ev_re_le ψ (Y * Y * (Y * Y))) (show 0 ≤ (ε ^ 2) ^ 2 / 4 by positivity)
      linarith
    have := mul_nonneg (mul_nonneg hw.1 h3) h4
    linarith
end EM
