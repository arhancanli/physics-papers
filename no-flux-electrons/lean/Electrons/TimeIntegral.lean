/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.StepDerivative
import Electrons.RiemannSums

/-!
# Infinitely many time steps: the word `D_x` as a double time integral

`ee H t = e^{tH}`, `At H t Y = e^{tH} Y e^{-tH}`.
`Dw H ℓ lam r y = lam ∑_{ij} ∬_{-ℓ/2 < t' < t < ℓ/2} r_ij(t - t') y_i(t) y_j(t') dt' dt`: with `y_j = a_{x,j}` this is the word `D_x` of the paper (equation (5.2)).
`Dw_adj`: the word made of the adjoints is `-D_x*`.
`pair_lim`, `first_lim`: the linear part of the slot operator in the source converges to `e^{-ℓH/2} (∑_x v̄_x D_x + v_x D_x*) e^{-ℓH/2}`.
-/

open Matrix Finset MeasureTheory Filter Topology
open scoped ComplexConjugate Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section time
variable {n : Type} [Fintype n] [DecidableEq n]
theorem rsm (c : ℝ) (X : Matrix n n ℂ) : c • X = (c : ℂ) • X := (Complex.coe_smul c X).symm

/-- `e^{tH}`. -/
def ee (H : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ := NormedSpace.exp ((t : ℂ) • H)
/-- `Y` at the (imaginary) time `t`. -/
def At (H : Matrix n n ℂ) (t : ℝ) (Y : Matrix n n ℂ) : Matrix n n ℂ := ee H t * Y * ee H (-t)

variable (H : Matrix n n ℂ)
theorem ee_add (s t : ℝ) : ee H s * ee H t = ee H (s + t) := by
  unfold ee; rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left _).smul_right _), ← add_smul, Complex.ofReal_add]
theorem ee_zero : ee H 0 = 1 := by unfold ee; rw [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
theorem ee_cont : Continuous (ee H) := exp_contC.comp ((Complex.continuous_ofReal).smul continuous_const)
theorem ee_H {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) : (ee H t)ᴴ = ee H t := by
  unfold ee; rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hH.eq, RCLike.star_def, Complex.conj_ofReal]
theorem ee_neg (t : ℝ) : NormedSpace.exp (t • -H) = ee H (-t) := by unfold ee; rw [rsm, smul_neg, Complex.ofReal_neg, neg_smul]
theorem At_H {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) (Y : Matrix n n ℂ) : (At H t Y)ᴴ = At H (-t) Yᴴ := by
  unfold At; rw [conjTranspose_mul, conjTranspose_mul, ee_H hH, ee_H hH, neg_neg, mul_assoc]
theorem At_neg (t : ℝ) (Y : Matrix n n ℂ) : At H t (-Y) = -At H t Y := by unfold At; rw [mul_neg, neg_mul]
theorem At_cont (Y : Matrix n n ℂ) : Continuous fun t => At H t Y := ((ee_cont H).mul continuous_const).mul ((ee_cont H).comp continuous_neg)

/-- The operators of a slot, with the evolution of the whole slot taken out on both sides. -/
theorem slot_At (ℓ t t' : ℝ) (Y Y' : Matrix n n ℂ) :
    ee H (-(ℓ / 2 - t)) * Y * ee H (-(t - t')) * Y' * ee H (-(t' + ℓ / 2)) = ee H (-(ℓ / 2)) * (At H t Y * At H t' Y') * ee H (-(ℓ / 2)) := by
  have e1 : ee H (-(ℓ / 2 - t)) = ee H (-(ℓ / 2)) * ee H t := by rw [ee_add]; congr 1; ring
  have e2 : ee H (-(t - t')) = ee H (-t) * ee H t' := by rw [ee_add]; congr 1; ring
  have e3 : ee H (-(t' + ℓ / 2)) = ee H (-t') * ee H (-(ℓ / 2)) := by rw [ee_add]; congr 1; ring
  rw [e1, e2, e3]; unfold At; simp only [mul_assoc]

theorem tri_meas (ℓ : ℝ) : MeasurableSet (Tri ℓ) :=
  (measurableSet_lt measurable_const measurable_snd).inter ((measurableSet_lt measurable_snd measurable_fst).inter (measurableSet_lt measurable_fst measurable_const))
theorem tri_int {E : Type} [NormedAddCommGroup E] {f : ℝ × ℝ → E} (hf : Continuous f) (ℓ : ℝ) : IntegrableOn f (Tri ℓ) := by
  refine (hf.continuousOn.integrableOn_compact ((isCompact_Icc (a := -(ℓ / 2)) (b := ℓ / 2)).prod (isCompact_Icc (a := -(ℓ / 2)) (b := ℓ / 2)))).mono_set ?_
  rintro p ⟨h1, h2, h3⟩
  exact ⟨⟨(h1.trans h2).le, h3.le⟩, ⟨h1.le, (h2.trans h3).le⟩⟩

variable {J : Type} [Fintype J]
/-- **The word `D_x` of the paper** (equation (5.2)), for `y_j = a_{x,j}`. -/
def Dw (H : Matrix n n ℂ) (ℓ lam : ℝ) (r : J → J → ℝ → ℝ) (y : J → Matrix n n ℂ) : Matrix n n ℂ :=
  (lam : ℂ) • ∑ i, ∑ j, ∫ p in Tri ℓ, r i j (p.1 - p.2) • (At H p.1 (y i) * At H p.2 (y j))

theorem dw_cont {r : J → J → ℝ → ℝ} (hr : ∀ i j, Continuous (r i j)) (Y Y' : Matrix n n ℂ) (i j : J) :
    Continuous fun p : ℝ × ℝ => r i j (p.1 - p.2) • (At H p.1 Y * At H p.2 Y') :=
  ((hr i j).comp (continuous_fst.sub continuous_snd)).smul (((At_cont H Y).comp continuous_fst).mul ((At_cont H Y').comp continuous_snd))

theorem Dw_neg (ℓ lam : ℝ) (r : J → J → ℝ → ℝ) (y : J → Matrix n n ℂ) : Dw H ℓ lam r (fun j => -y j) = Dw H ℓ lam r y := by
  unfold Dw; simp only [At_neg, neg_mul_neg]

/-- The constant factors go into the integral. -/
theorem Dw_out {r : J → J → ℝ → ℝ} (hr : ∀ i j, Continuous (r i j)) (ℓ lam : ℝ) (y : J → Matrix n n ℂ) :
    (lam : ℂ) • ∑ i, ∑ j, ∫ p in Tri ℓ, r i j (p.1 - p.2) • (ee H (-(ℓ / 2 - p.1)) * y i * ee H (-(p.1 - p.2)) * y j * ee H (-(p.2 + ℓ / 2)))
      = ee H (-(ℓ / 2)) * Dw H ℓ lam r y * ee H (-(ℓ / 2)) := by
  unfold Dw
  rw [mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]; congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have h1 := tri_int (dw_cont H hr (y i) (y j) i j) ℓ
  rw [← integral_const_mul_of_integrable h1, ← integral_mul_const_of_integrable (h1.const_mul _)]
  refine setIntegral_congr_fun (tri_meas ℓ) fun p _ => ?_
  show _ = ee H (-(ℓ / 2)) * (r i j (p.1 - p.2) • (At H p.1 (y i) * At H p.2 (y j))) * ee H (-(ℓ / 2))
  rw [mul_smul_comm, smul_mul_assoc, slot_At]

/-- The reversal of time on the triangle. -/
theorem tri_rev {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ × ℝ → E) (ℓ : ℝ) : ∫ p in Tri ℓ, f (-p.2, -p.1) = ∫ p in Tri ℓ, f p := by
  have h1 : MeasurePreserving (fun p : ℝ × ℝ => (-p.2, -p.1)) := by
    have a1 : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) := Measure.measurePreserving_swap
    have a2 : MeasurePreserving (Prod.map Neg.neg Neg.neg : ℝ × ℝ → ℝ × ℝ) := (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)
    exact a2.comp a1
  have h2 : MeasurableEmbedding (fun p : ℝ × ℝ => (-p.2, -p.1)) :=
    (MeasurableEquiv.prodComm.trans ((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.neg ℝ))).measurableEmbedding
  have h3 := h1.setIntegral_preimage_emb h2 f (Tri ℓ)
  rw [← h3]
  congr 2
  ext p
  constructor
  · rintro ⟨b1, b2, b3⟩; exact ⟨neg_lt_neg b3, neg_lt_neg b2, by show -p.2 < ℓ / 2; linarith⟩
  · rintro ⟨b1, b2, b3⟩
    have c1 : -(ℓ / 2) < -p.1 := b1
    have c2 : -p.1 < -p.2 := b2
    have c3 : -p.2 < ℓ / 2 := b3
    exact ⟨by linarith, by linarith, by linarith⟩

/-- **The word made of the adjoints is `-D_x*`** (so `D'_x = D_x*`, as in the paper). -/
theorem Dw_adj {H : Matrix n n ℂ} (hH : H.IsHermitian) {r : J → J → ℝ → ℝ} (hr : ∀ i j, Continuous (r i j)) (ha : ∀ i j u, r j i u = -r i j u) (ℓ lam : ℝ)
    (y : J → Matrix n n ℂ) : Dw H ℓ lam r (fun j => (y j)ᴴ) = -(Dw H ℓ lam r y)ᴴ := by
  let ct : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := LinearMap.toContinuousLinearMap ⟨⟨conjTranspose, conjTranspose_add⟩, fun c X => by
    show (c • X)ᴴ = c • Xᴴ
    rw [rsm, rsm, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]⟩
  unfold Dw
  rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, ← smul_neg, conjTranspose_sum, ← sum_neg_distrib, sum_comm]; congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [conjTranspose_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h1 : (∫ p in Tri ℓ, r j i (p.1 - p.2) • (At H p.1 (y j) * At H p.2 (y i)))ᴴ = ∫ p in Tri ℓ, ct (r j i (p.1 - p.2) • (At H p.1 (y j) * At H p.2 (y i))) :=
    (ct.integral_comp_comm (tri_int (dw_cont H hr (y j) (y i) j i) ℓ)).symm
  rw [h1, ← tri_rev, ← integral_neg]
  refine setIntegral_congr_fun (tri_meas ℓ) fun p _ => ?_
  show r i j (-p.2 - -p.1) • (At H (-p.2) (y i)ᴴ * At H (-p.1) (y j)ᴴ) = -(r j i (p.1 - p.2) • (At H p.1 (y j) * At H p.2 (y i)))ᴴ
  rw [rsm, rsm, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, conjTranspose_mul, At_H hH, At_H hH, ha j i, neg_sub_neg, Complex.ofReal_neg, neg_smul]
end time

/-! ### The sum over pairs of letters -/
section pairs
variable {Λ A₀ J B : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype J] [LinearOrder J] [Fintype B]
  (p q' : B → Λ) (s : B → ℝ) (d : B → ℂ × ℂ) (κ : FreeAlgebra ℝ (A₀ × A₀)) (ω : J → A₀ → ℝ) (lam ℓ : ℝ) (r : J → J → ℝ → ℝ)

/-- The weight at the times of the steps. -/
def rN (N : ℕ) (k l : Fin (N + 1) × J) : ℝ := r k.2 l.2 (((k.1.val : ℝ) - l.1.val) * (ℓ / ((N : ℝ) + 1)))

/-- The slot of `N + 1` steps with two letters. -/
def Ttwo (x : Λ) (τ : Bool) (N : ℕ) (k l : Fin (N + 1) × J) : Mat (Λ ×ₗ A₀) :=
  TR ω (cst κ (ℓ / ((N : ℝ) + 1) / 2)) (lb x k.1 k.2 τ * lb x l.1 l.2 τ * NormedSpace.exp (Kin p q' s d fun _ : Fin (N + 1) × J => ℓ / ((N : ℝ) + 1) * lam))

theorem Ttwo_lt (x : Λ) (τ : Bool) (N : ℕ) {k l : Fin (N + 1) × J} (h : k.1 < l.1) : Ttwo p q' s d κ ω lam ℓ x τ N k l
    = tm (Sd p q' s d κ ω lam) (Qd p q' s d κ ω lam x k.2 τ) (Qd p q' s d κ ω lam x l.2 τ) (ℓ / ((N : ℝ) + 1)) N k.1.val l.1.val :=
  TR_pair p q' s d ω _ _ x h k.2 l.2 τ
theorem Ttwo_gt (x : Λ) (τ : Bool) (N : ℕ) {k l : Fin (N + 1) × J} (h : k.1 ≠ l.1) : Ttwo p q' s d κ ω lam ℓ x τ N k l = -Ttwo p q' s d κ ω lam ℓ x τ N l k := by
  unfold Ttwo
  have h1 : lb (A₀ := A₀) x k.1 k.2 τ * lb x l.1 l.2 τ = -(lb x l.1 l.2 τ * lb x k.1 k.2 τ) := wl_anti (letter_ne fun e => h (Prod.mk.inj e).1) _ _
  rw [h1, neg_mul, ← neg_one_smul ℂ, TR_smul, neg_one_smul]
theorem Ttwo_eq (x : Λ) (τ : Bool) (N : ℕ) (n : Fin (N + 1)) (i j : J) : Ttwo p q' s d κ ω lam ℓ x τ N (n, i) (n, j)
    = Sd p q' s d κ ω lam (ℓ / ((N : ℝ) + 1)) ^ n.val * Q2d p q' s d κ ω lam x i j τ (ℓ / ((N : ℝ) + 1)) * Sd p q' s d κ ω lam (ℓ / ((N : ℝ) + 1)) ^ (N + 1 - n.val - 1) :=
  TR_same p q' s d ω _ _ x n i j τ

/-- The part `n < m`: the letter `i` at the position `n`, the letter `j` at the position `m`. -/
def Fkl (x : Λ) (τ : Bool) (N : ℕ) (i j : J) (n m : ℕ) : Mat (Λ ×ₗ A₀) := (ℓ / ((N : ℝ) + 1)) ^ 2 •
  (if n < m then r i j (((m : ℝ) - n) * (ℓ / ((N : ℝ) + 1))) • tm (Sd p q' s d κ ω lam) (Qd p q' s d κ ω lam x i τ) (Qd p q' s d κ ω lam x j τ) (ℓ / ((N : ℝ) + 1)) N n m else 0)

variable {r} (ha : ∀ i j u, r j i u = -r i j u) (he : ∀ i j u, r i j (-u) = r i j u)
include ha he
theorem Ttwo_split (x : Λ) (τ : Bool) (N : ℕ) (k l : Fin (N + 1) × J) :
    (((ℓ / ((N : ℝ) + 1)) ^ 2 * lam * rN ℓ r N k l : ℝ) : ℂ) • Ttwo p q' s d κ ω lam ℓ x τ N k l
      = (lam : ℂ) • Fkl p q' s d κ ω lam ℓ r x τ N k.2 l.2 k.1.val l.1.val + (lam : ℂ) • Fkl p q' s d κ ω lam ℓ r x τ N l.2 k.2 l.1.val k.1.val
        + if k.1 = l.1 then (((ℓ / ((N : ℝ) + 1)) ^ 2 * lam * r k.2 l.2 0 : ℝ) : ℂ) • Ttwo p q' s d κ ω lam ℓ x τ N k l else 0 := by
  unfold Fkl
  rcases lt_trichotomy k.1 l.1 with h | h | h
  · have h' : k.1.val < l.1.val := h
    rw [if_pos h', if_neg h'.not_gt, if_neg h.ne, smul_zero, smul_zero, add_zero, add_zero, ← Ttwo_lt p q' s d κ ω lam ℓ x τ N h, rsm, rsm, smul_smul, smul_smul]
    congr 1
    have e : rN ℓ r N k l = r k.2 l.2 (((l.1.val : ℝ) - k.1.val) * (ℓ / ((N : ℝ) + 1))) := by unfold rN; rw [← he]; congr 1; ring
    rw [e]; push_cast; ring
  · have h' : k.1.val = l.1.val := congrArg Fin.val h
    rw [if_neg (by omega), if_neg (by omega), if_pos h, smul_zero, smul_zero, zero_add, zero_add]
    have e : rN ℓ r N k l = r k.2 l.2 0 := by unfold rN; rw [h', sub_self, zero_mul]
    rw [e]
  · have h' : l.1.val < k.1.val := h
    rw [if_neg h'.not_gt, if_pos h', if_neg h.ne', smul_zero, smul_zero, zero_add, add_zero, ← Ttwo_lt p q' s d κ ω lam ℓ x τ N h, Ttwo_gt p q' s d κ ω lam ℓ x τ N h.ne', rsm, rsm, smul_smul,
      smul_smul, smul_neg, ← neg_smul]
    congr 1
    have e : rN ℓ r N k l = -r l.2 k.2 (((k.1.val : ℝ) - l.1.val) * (ℓ / ((N : ℝ) + 1))) := by unfold rN; exact ha _ _ _
    rw [e]; push_cast; ring

omit ha he [LinearOrder J] in
theorem reorg {E : Type} [AddCommMonoid E] (N : ℕ) (f : J → J → ℕ → ℕ → E) :
    ∑ k : Fin (N + 1) × J, ∑ l : Fin (N + 1) × J, f k.2 l.2 k.1.val l.1.val = ∑ i, ∑ j, ∑ n ∈ range (N + 1), ∑ m ∈ range (N + 1), f i j n m := by
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun i _ => ?_
  have h : ∀ n : Fin (N + 1), ∑ l : Fin (N + 1) × J, f i l.2 n.val l.1.val = ∑ j, ∑ m ∈ range (N + 1), f i j n.val m := fun n => by
    rw [Fintype.sum_prod_type_right]; exact sum_congr rfl fun j _ => (Finset.sum_range fun m => f i j n.val m).symm
  rw [sum_congr rfl fun n _ => h n, sum_comm]
  exact sum_congr rfl fun j _ => (Finset.sum_range fun n => ∑ m ∈ range (N + 1), f i j n m).symm

variable (hℓ : 0 < ℓ) (hpq : ∀ β, p β ≠ q' β) (hr : ∀ i j, Continuous (r i j))
include hℓ hpq hr
/-- **The sum over pairs of letters converges to the double time integral.** -/
theorem pair_lim (x : Λ) (τ : Bool) : Tendsto (fun N : ℕ => (1 / 2 : ℂ) • ∑ k : Fin (N + 1) × J, ∑ l : Fin (N + 1) × J,
      (((ℓ / ((N : ℝ) + 1)) ^ 2 * lam * rN ℓ r N k l : ℝ) : ℂ) • Ttwo p q' s d κ ω lam ℓ x τ N k l) atTop
    (𝓝 (ee (Hb κ ω (fun _ => lam) p q' s fun β => (d β).1) (-(ℓ / 2)) * Dw (Hb κ ω (fun _ => lam) p q' s fun β => (d β).1) ℓ lam r (fun j => qE ω ((0, x) : Fin 1 × Λ) (toLex (j, τ)))
      * ee (Hb κ ω (fun _ => lam) p q' s fun β => (d β).1) (-(ℓ / 2)))) := by
  set H := Hb κ ω (fun _ => lam) p q' s fun β => (d β).1 with hH
  have S0 := Sd_zero (Λ := Λ) p q' s d κ ω lam
  have S1 := Sd_deriv (Λ := Λ) p q' s d κ ω lam hpq
  have Qc := fun j => Qd_cont (Λ := Λ) p q' s d κ ω lam x j τ
  rw [← Dw_out H hr]
  -- the main part
  have m1 : ∀ i j, Tendsto (fun N : ℕ => ∑ n ∈ range (N + 1), ∑ m ∈ range (N + 1), Fkl p q' s d κ ω lam ℓ r x τ N i j n m) atTop
      (𝓝 (∫ p in Tri ℓ, r i j (p.1 - p.2) • (ee H (-(ℓ / 2 - p.1)) * qE ω ((0, x) : Fin 1 × Λ) (toLex (i, τ)) * ee H (-(p.1 - p.2)) * qE ω ((0, x) : Fin 1 × Λ) (toLex (j, τ))
        * ee H (-(p.2 + ℓ / 2))))) := fun i j => by
    have h := sum_lim hℓ S0 S1 (Qc i) (Qc j) (hr i j)
    simp only [Qd_zero, ee_neg] at h
    exact h
  -- the diagonal
  have m2 : ∀ i j, Tendsto (fun N : ℕ => ∑ n : Fin (N + 1), (((ℓ / ((N : ℝ) + 1)) ^ 2 * lam * r i j 0 : ℝ) : ℂ) • Ttwo p q' s d κ ω lam ℓ x τ N (n, i) (n, j)) atTop (𝓝 0) := fun i j => by
    obtain ⟨C, hC, h1⟩ := one_bd hℓ S0 S1 (Q2d_cont (Λ := Λ) p q' s d κ ω lam x i j τ)
    have h2 : Tendsto (fun N : ℕ => ℓ / ((N : ℝ) + 1) * (ℓ * |lam * r i j 0| * C)) atTop (𝓝 0) := by simpa using (dl_lim (ℓ := ℓ)).mul_const (ℓ * |lam * r i j 0| * C)
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [h1] with N hN
    have h3 := dl_pos hℓ N
    calc _ ≤ ∑ _n : Fin (N + 1), (ℓ / ((N : ℝ) + 1)) ^ 2 * |lam * r i j 0| * C := (norm_sum_le _ _).trans (sum_le_sum fun n _ => by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc ((ℓ / ((N : ℝ) + 1)) ^ 2), abs_mul, abs_of_nonneg (sq_nonneg _), Ttwo_eq]
          exact mul_le_mul_of_nonneg_left (hN n.val n.2) (by positivity))
      _ = (((N : ℝ) + 1) * (ℓ / ((N : ℝ) + 1))) * (ℓ / ((N : ℝ) + 1)) * |lam * r i j 0| * C := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ = _ := by rw [dl_mul hℓ]; ring
  have t1 := (tendsto_finset_sum univ fun i _ => tendsto_finset_sum univ fun j _ => m1 i j).const_smul (lam : ℂ)
  have t2 := (tendsto_finset_sum univ fun i _ => tendsto_finset_sum univ fun j _ => m2 i j).const_smul (1 / 2 : ℂ)
  have t3 := t1.add t2
  rw [sum_const_zero, sum_const_zero, smul_zero, add_zero] at t3
  refine t3.congr fun N => ?_
  have e1 : ∑ k : Fin (N + 1) × J, ∑ l : Fin (N + 1) × J, (((ℓ / ((N : ℝ) + 1)) ^ 2 * lam * rN ℓ r N k l : ℝ) : ℂ) • Ttwo p q' s d κ ω lam ℓ x τ N k l
      = (lam : ℂ) • ∑ i, ∑ j, ∑ n ∈ range (N + 1), ∑ m ∈ range (N + 1), Fkl p q' s d κ ω lam ℓ r x τ N i j n m
        + (lam : ℂ) • ∑ i, ∑ j, ∑ n ∈ range (N + 1), ∑ m ∈ range (N + 1), Fkl p q' s d κ ω lam ℓ r x τ N i j n m
        + ∑ i, ∑ j, ∑ n : Fin (N + 1), (((ℓ / ((N : ℝ) + 1)) ^ 2 * lam * r i j 0 : ℝ) : ℂ) • Ttwo p q' s d κ ω lam ℓ x τ N (n, i) (n, j) := by
    rw [sum_congr rfl fun k _ => sum_congr rfl fun l _ => Ttwo_split p q' s d κ ω lam ℓ ha he x τ N k l]
    simp only [sum_add_distrib]
    have b1 := reorg (J := J) N fun i j n m => (lam : ℂ) • Fkl p q' s d κ ω lam ℓ r x τ N i j n m
    congr 1
    · congr 1
      · rw [b1]; simp only [smul_sum]
      · rw [sum_comm, b1]; simp only [smul_sum]
    · rw [Fintype.sum_prod_type_right]
      refine sum_congr rfl fun i _ => ?_
      have : ∀ n : Fin (N + 1), ∑ l : Fin (N + 1) × J, (if ((n, i) : Fin (N + 1) × J).1 = l.1 then (((ℓ / ((N : ℝ) + 1)) ^ 2 * lam * r i l.2 0 : ℝ) : ℂ) • Ttwo p q' s d κ ω lam ℓ x τ N (n, i) l else 0)
          = ∑ j, (((ℓ / ((N : ℝ) + 1)) ^ 2 * lam * r i j 0 : ℝ) : ℂ) • Ttwo p q' s d κ ω lam ℓ x τ N (n, i) (n, j) := fun n => by
        rw [Fintype.sum_prod_type_right]
        refine sum_congr rfl fun j _ => ?_
        exact (sum_ite_eq univ n fun m => (((ℓ / ((N : ℝ) + 1)) ^ 2 * lam * r i j 0 : ℝ) : ℂ) • Ttwo p q' s d κ ω lam ℓ x τ N (n, i) (m, j)).trans (if_pos (mem_univ _))
      rw [sum_congr rfl fun n _ => this n, sum_comm]
  rw [e1, smul_add, ← two_smul ℂ ((lam : ℂ) • _), smul_smul]
  norm_num

/-- **The linear order in the source.** -/
theorem first_lim : Tendsto (fun N : ℕ => TR ω (cst κ (ℓ / ((N : ℝ) + 1) / 2)) ((∑ x, sig p q' d (fun k l => (ℓ / ((N : ℝ) + 1)) ^ 2 * lam * rN ℓ r N k l) x)
      * NormedSpace.exp (Kin p q' s d fun _ : Fin (N + 1) × J => ℓ / ((N : ℝ) + 1) * lam))) atTop
    (𝓝 (ee (Hb κ ω (fun _ => lam) p q' s fun β => (d β).1) (-(ℓ / 2)) * (∑ x, (conj (vsum p q' d x) • Dw (Hb κ ω (fun _ => lam) p q' s fun β => (d β).1) ℓ lam r (orb ω x)
        - vsum p q' d x • Dw (Hb κ ω (fun _ => lam) p q' s fun β => (d β).1) ℓ lam r (fun j => (orb ω x j)ᴴ)))
      * ee (Hb κ ω (fun _ => lam) p q' s fun β => (d β).1) (-(ℓ / 2)))) := by
  set H := Hb κ ω (fun _ => lam) p q' s fun β => (d β).1 with hH
  have o1 : ∀ x : Λ, (fun j => qE ω ((0, x) : Fin 1 × Λ) (toLex (j, false))) = (orb ω x : J → Mat (Λ ×ₗ A₀)) := fun x => rfl
  have o2 : ∀ x : Λ, (fun j => qE ω ((0, x) : Fin 1 × Λ) (toLex (j, true))) = fun j => -(orb ω x j : Mat (Λ ×ₗ A₀))ᴴ := fun x => funext fun j => by
    show -oE ω x j true = _
    unfold orb oE; rw [conjTranspose_sum]; congr 1
    exact sum_congr rfl fun α _ => by rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]; rfl
  have h1 : ∀ x : Λ, Tendsto (fun N : ℕ => TR ω (cst κ (ℓ / ((N : ℝ) + 1) / 2)) (sig p q' d (fun k l => (ℓ / ((N : ℝ) + 1)) ^ 2 * lam * rN ℓ r N k l) x
      * NormedSpace.exp (Kin p q' s d fun _ : Fin (N + 1) × J => ℓ / ((N : ℝ) + 1) * lam))) atTop
      (𝓝 (ee H (-(ℓ / 2)) * (conj (vsum p q' d x) • Dw H ℓ lam r (orb ω x) - vsum p q' d x • Dw H ℓ lam r (fun j => (orb ω x j)ᴴ)) * ee H (-(ℓ / 2)))) := fun x => by
    have a1 := (pair_lim p q' s d κ ω lam ℓ ha he hℓ hpq hr x false).const_smul (conj (vsum p q' d x))
    have a2 := (pair_lim p q' s d κ ω lam ℓ ha he hℓ hpq hr x true).const_smul (vsum p q' d x)
    rw [o1] at a1
    rw [o2, Dw_neg] at a2
    have a3 := a1.sub a2
    rw [← hH] at a3
    have e2 : conj (vsum p q' d x) • (ee H (-(ℓ / 2)) * Dw H ℓ lam r (orb ω x) * ee H (-(ℓ / 2))) - vsum p q' d x • (ee H (-(ℓ / 2)) * Dw H ℓ lam r (fun j => (orb ω x j)ᴴ) * ee H (-(ℓ / 2)))
        = ee H (-(ℓ / 2)) * (conj (vsum p q' d x) • Dw H ℓ lam r (orb ω x) - vsum p q' d x • Dw H ℓ lam r (fun j => (orb ω x j)ᴴ)) * ee H (-(ℓ / 2)) := by
      rw [mul_sub, sub_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
    rw [e2] at a3
    refine a3.congr fun N => ?_
    have key : ∀ τ : Bool, TR ω (cst κ (ℓ / ((N : ℝ) + 1) / 2)) ((1 / 2 : ℂ) • (∑ k : Fin (N + 1) × J, ∑ l : Fin (N + 1) × J,
        (((ℓ / ((N : ℝ) + 1)) ^ 2 * lam * rN ℓ r N k l : ℝ) : ℂ) • (lb x k.1 k.2 τ * lb x l.1 l.2 τ)) * NormedSpace.exp (Kin p q' s d fun _ : Fin (N + 1) × J => ℓ / ((N : ℝ) + 1) * lam))
        = (1 / 2 : ℂ) • ∑ k : Fin (N + 1) × J, ∑ l : Fin (N + 1) × J, (((ℓ / ((N : ℝ) + 1)) ^ 2 * lam * rN ℓ r N k l : ℝ) : ℂ) • Ttwo p q' s d κ ω lam ℓ x τ N k l := fun τ => by
      rw [smul_mul_assoc, TR_smul, sum_mul, TR_sum]; congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [sum_mul, TR_sum]
      exact sum_congr rfl fun l _ => by rw [smul_mul_assoc, TR_smul]; rfl
    rw [← key false, ← key true, ← TR_smul, ← TR_smul, sub_eq_add_neg, ← neg_one_smul ℂ (TR _ _ (vsum p q' d x • _)), ← TR_smul, ← TR_add]
    congr 1
    rw [← smul_mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, ← add_mul]; congr 1
    unfold sig; congr 1
    rw [neg_one_smul, ← smul_neg]; rfl
  have h2 := tendsto_finset_sum univ fun x _ => h1 x
  rw [← sum_mul, ← mul_sum] at h2
  refine h2.congr fun N => ?_
  rw [← TR_sum, ← sum_mul]
end pairs
end EF
