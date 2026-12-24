/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TwoCopies.Energy

/-!
# The comparison inequality for every state and every field

A state `ρ` in the copy `0` and a reference state `φ` with `φ(S_x) = m` in the copy `1` are put into `2 E(0) ≤ K(U)`, where `U_b` rotates the
two copies into each other by an angle proportional to `D_b = v_x - e^{iA_b} v_y`, `v = ρ(S)`.
-/

open Matrix Finset Function
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace TwoCopies

section val
variable {n : Type} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}

/-- The value of `X` in the state `ρ`. -/
def val (ρ : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] ℂ where
  toFun X := (ρ * X).trace
  map_add' X Y := by rw [mul_add, trace_add]
  map_smul' c X := by rw [mul_smul_comm, trace_smul]; rfl
theorem val_apply (ρ X : Matrix n n ℂ) : val ρ X = (ρ * X).trace := rfl

theorem trace_mul_psd {M Q : Matrix n n ℂ} (hM : M.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ trace (M * Q) := by
  have e1 : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self _ hM.nonneg
  have h1 : (CFC.sqrt M)ᴴ = CFC.sqrt M := (CFC.sqrt_nonneg M).posSemidef.1
  have := (hQ.mul_mul_conjTranspose_same (CFC.sqrt M)).trace_nonneg
  rwa [h1, trace_mul_comm, ← mul_assoc, e1] at this

theorem val_nonneg (h : IsState ρ) {X : Matrix n n ℂ} (hX : X.PosSemidef) : 0 ≤ (val ρ X).re :=
  (Complex.le_def.1 (trace_mul_psd h.1 hX)).1
theorem val_one (h : IsState ρ) : val ρ 1 = 1 := by rw [val_apply, mul_one, h.2]
theorem val_conj (h : IsState ρ) (X : Matrix n n ℂ) : val ρ Xᴴ = conj (val ρ X) := by
  rw [val_apply, val_apply, starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul, h.1.1.eq, trace_mul_comm]

theorem E_le_val [Nonempty n] (h : IsState ρ) {M : Matrix n n ℂ} (hM : M.IsHermitian) : E M ≤ (val ρ M).re := by
  have := val_nonneg h (psd_sub_E hM)
  rw [map_sub, map_smul, val_one h, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at this
  linarith
end val

section ladder
variable {W : Type} [Fintype W] [DecidableEq W]

theorem ext_vec {A B : Matrix (W → Bool) (W → Bool) ℂ} (h : ∀ f, A *ᵥ f = B *ᵥ f) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa using this
/-- `a a* + a* a = 1`: at most one particle on every site. -/
theorem S_anti (x : W) : S x * (S x)ᴴ + (S x)ᴴ * S x = 1 := ext_vec fun f => funext fun m => by
  rw [add_mulVec, Pi.add_apply, ← mulVec_mulVec, number_act, S_act, SH_act, one_mulVec]
  by_cases h : m x = true
  · rw [ite_eq_left h, ite_eq_left h, zero_add]
  · rw [ite_eq_right h, ite_eq_right h, update_self, ite_eq_left rfl, update_idem, ← Bool.eq_false_iff.mpr h, update_eq_self, add_zero]
theorem S_comm {x y : W} (h : x ≠ y) : S x * S y = S y * S x := ext_vec fun f => funext fun m => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, S_act, S_act, S_act, S_act, update_of_ne h.symm, update_of_ne h, update_comm h]
  split_ifs <;> rfl
theorem S_comm' {x y : W} (h : x ≠ y) : S x * (S y)ᴴ = (S y)ᴴ * S x := ext_vec fun f => funext fun m => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, S_act, SH_act, SH_act, S_act, update_of_ne h.symm, update_of_ne h, update_comm h]
  split_ifs <;> rfl

theorem alg_sq {R : Type} [Ring R] [Algebra ℂ R] {a a' b b' : R} (h1 : a * a' + a' * a = 1) (h2 : b * b' + b' * b = 1)
    (c1 : a * b' = b' * a) (c2 : b * a' = a' * b) {e f : ℂ} (he : f * e = 1) :
    (a' - f • b') * (a - e • b) + (a - e • b) * (a' - f • b') = (2 : ℂ) • (1 - (e • (a' * b) + f • (b' * a))) := by
  have he' : e * f = 1 := by rw [mul_comm, he]
  have e1 : (a' - f • b') * (a - e • b) + (a - e • b) * (a' - f • b') =
      (a * a' + a' * a) + (b * b' + b' * b) - (2 : ℂ) • (e • (a' * b) + f • (b' * a)) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, he, he', one_smul, c1, c2, smul_sub]
    module
  rw [e1, h1, h2]; module
theorem alg_sub {R : Type} [Ring R] [Algebra ℂ R] (a a' : R) (v f : ℂ) :
    (a' - f • 1) * (a - v • 1) = a' * a - v • a' - f • a + (f * v) • 1 := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

/-- `2 - 2(e S⁺_x S⁻_y + h.c.)` is a sum of two squares. -/
theorem hop_sq {x y : W} (h : x ≠ y) {e : ℂ} (he : star e * e = 1) :
    (S x - e • S y)ᴴ * (S x - e • S y) + (S x - e • S y) * (S x - e • S y)ᴴ =
      (2 : ℂ) • (1 - (e • ((S x)ᴴ * S y) + star e • ((S y)ᴴ * S x))) := by
  rw [conjTranspose_sub, conjTranspose_smul]
  exact alg_sq (S_anti x) (S_anti y) (S_comm' h) (S_comm' h.symm) he

variable {ρ : Matrix (W → Bool) (W → Bool) ℂ}

theorem hop_le_one (hρ : IsState ρ) {x y : W} (h : x ≠ y) {e : ℂ} (he : star e * e = 1) :
    (val ρ (e • ((S x)ᴴ * S y) + star e • ((S y)ᴴ * S x))).re ≤ 1 := by
  have h1 := val_nonneg hρ ((posSemidef_conjTranspose_mul_self (S x - e • S y)).add (posSemidef_self_mul_conjTranspose (S x - e • S y)))
  rw [hop_sq h he, map_smul, map_sub, val_one hρ, smul_eq_mul] at h1
  have e2 : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z => by simp
  rw [e2, Complex.sub_re, Complex.one_re] at h1
  linarith

theorem number_le_one (hρ : IsState ρ) (x : W) : (val ρ ((S x)ᴴ * S x)).re ≤ 1 := by
  have h1 := val_nonneg hρ (posSemidef_self_mul_conjTranspose (S x))
  have h2 := congrArg (fun X => (val ρ X).re) (S_anti x)
  simp only [map_add, val_one hρ, Complex.add_re, Complex.one_re] at h2
  linarith

theorem norm_val_S (hρ : IsState ρ) (x : W) : ‖val ρ (S x)‖ ≤ 1 := by
  set v := val ρ (S x) with hv
  have h1 := val_nonneg hρ (posSemidef_conjTranspose_mul_self (S x - v • 1))
  have e : (S x - v • 1)ᴴ * (S x - v • 1) = (S x)ᴴ * S x - v • (S x)ᴴ - star v • S x + (star v * v) • 1 := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one]; exact alg_sub _ _ _ _
  have e2 : star v * v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.star_def, Complex.conj_mul']; push_cast; try rfl
  rw [e, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, val_conj hρ, val_one hρ, ← hv, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_one, ← Complex.star_def, mul_comm v, e2, Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.ofReal_re] at h1
  have := number_le_one hρ x
  nlinarith [norm_nonneg v]
end ladder

/-- A rotation of the two copies. -/
theorem con_rot {c : ℝ} {β e : ℂ} (he : star e * e = 1) (hc : c ^ 2 + ‖β‖ ^ 2 = 1) : Con !![c * e, β; -(star β * e), c] := fun v => by
  refine le_of_eq ?_
  have hw : ‖e * v 0‖ ^ 2 = ‖v 0‖ ^ 2 := by
    have : ‖e‖ ^ 2 = 1 := by
      have : ((‖e‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [← he, Complex.star_def, Complex.conj_mul']; push_cast; try rfl
      exact_mod_cast this
    rw [norm_mul, mul_pow, this, one_mul]
  have e0 : (!![(c : ℂ) * e, β; -(star β * e), (c : ℂ)] *ᵥ v) 0 = c * (e * v 0) + β * v 1 := by
    simp [mulVec, dotProduct, Fin.sum_univ_two, mul_assoc]
  have e1 : (!![(c : ℂ) * e, β; -(star β * e), (c : ℂ)] *ᵥ v) 1 = -(star β * (e * v 0)) + c * v 1 := by
    simp [mulVec, dotProduct, Fin.sum_univ_two, mul_assoc]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, e0, e1, ← hw]
  generalize e * v 0 = w
  generalize v 1 = u
  simp only [Complex.sq_norm, Complex.normSq_apply] at hc ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  linear_combination (w.re * w.re + w.im * w.im + (u.re * u.re + u.im * u.im)) * hc

section main
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B]

theorem tens_state {ρ φ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : IsState ρ) (hφ : IsState φ) : IsState (tens ρ φ) :=
  ⟨tens_psd hρ.1 hφ.1, by rw [trace_tens, hρ.2, hφ.2, mul_one]⟩
theorem val_tens (ρ φ X Y : Matrix (V → Bool) (V → Bool) ℂ) : val (tens ρ φ) (tens X Y) = val ρ X * val φ Y := by
  rw [val_apply, tens_mul, trace_tens]; rfl

/-- The value of one hop term of `K(U)` in the state `ρ ⊗ φ`, for the rotation `U`. -/
theorem val_bond {ρ φ : Matrix (V → Bool) (V → Bool) ℂ} (hρ : IsState ρ) (hφ : IsState φ) {m : ℝ} (hm : ∀ x, val φ (S x) = m)
    (x y : V) (c : ℝ) (e : ℂ) :
    let D := val ρ (S x) - e * val ρ (S y)
    let β := ((m / 2 : ℝ) : ℂ) * D
    val (tens ρ φ) (∑ a : Fin 2, ∑ d : Fin 2, (!![c * e, β; -(star β * e), c] a d • ((S (x, a))ᴴ * S (y, d)) +
        star (!![c * e, β; -(star β * e), (c : ℂ)] a d) • ((S (y, d))ᴴ * S (x, a)))) =
      c * val ρ (e • ((S x)ᴴ * S y) + star e • ((S y)ᴴ * S x)) + c * val φ ((S x)ᴴ * S y + (S y)ᴴ * S x) + ((m ^ 2 * ‖D‖ ^ 2 : ℝ) : ℂ) := by
  intro D β
  have hD : ((m ^ 2 * ‖D‖ ^ 2 : ℝ) : ℂ) = m * (β * star D + star β * D) := by
    push_cast
    rw [← Complex.conj_mul' D]
    simp only [β, star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  rw [hD]
  simp only [Fin.sum_univ_two, hop00, hop01, hop10, hop11, left_apply, right_apply, map_add, map_smul, val_tens, val_one hρ, val_one hφ,
    val_conj hρ, val_conj hφ, hm, smul_eq_mul, Complex.conj_ofReal]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_mul', star_neg,
    star_star, Complex.star_def, Complex.conj_ofReal, D, map_sub, map_mul, map_neg, Complex.conj_conj]
  ring

/-- **The comparison inequality** on a finite graph, for a reference state `φ` with `φ(S_x) = m`. -/
theorem state_inequality : StateInequality := by
  intro V B _ _ _ s t μ A ρ φ m hst hρ hφ hm
  change ∀ x, val φ (S x) = (m : ℂ) at hm
  change m ^ 2 / 2 * ∑ b, ‖val ρ (S (s b)) - Complex.exp (Complex.I * A b) * val ρ (S (t b))‖ ^ 2 ≤
    (val ρ (H s t μ A)).re - E (H s t μ 0) + ((val φ (H s t μ 0)).re - E (H s t μ 0))
  set e : B → ℂ := fun b => Complex.exp (Complex.I * A b) with he
  have he' : ∀ b, star (e b) = Complex.exp (-(Complex.I * A b)) := fun b => by
    rw [he, Complex.star_def, ← Complex.exp_conj]; congr 1; simp
  have he1 : ∀ b, star (e b) * e b = 1 := fun b => by rw [he', he, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have he2 : ∀ b, ‖e b‖ = 1 := fun b => by
    show ‖Complex.exp (Complex.I * A b)‖ = 1
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  set D : B → ℂ := fun b => val ρ (S (s b)) - e b * val ρ (S (t b)) with hD
  set β : B → ℂ := fun b => ((m / 2 : ℝ) : ℂ) * D b with hβ
  have hD2 : ∀ b, ‖D b‖ ≤ 2 := fun b => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, he2, one_mul]
    linarith [norm_val_S hρ (s b), norm_val_S hρ (t b)]
  have hβn : ∀ b, ‖β b‖ ^ 2 = m ^ 2 / 4 * ‖D b‖ ^ 2 := fun b => by
    rw [hβ, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  set c : B → ℝ := fun b => √(1 - ‖β b‖ ^ 2) with hc
  set U : B → Matrix (Fin 2) (Fin 2) ℂ := fun b => !![c b * e b, β b; -(star (β b) * e b), c b] with hU
  have hβ1 : ∀ b, ‖β b‖ ^ 2 ≤ 1 := fun b => by
    have h1 := norm_val_S hφ (s b)
    rw [hm, Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 : m ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1
    have h3 : ‖D b‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hD2 b) 2
    rw [hβn]
    nlinarith [sq_nonneg m, sq_nonneg ‖D b‖]
  have hc2 : ∀ b, c b ^ 2 = 1 - ‖β b‖ ^ 2 := fun b => Real.sq_sqrt (by linarith [hβ1 b])
  have hcU : ∀ b, Con (U b) := fun b => con_rot (he1 b) (by rw [hc2]; ring)
  have key := (energy_le hst μ hcU).trans (E_le_val (tens_state hρ hφ) (K_herm s t μ U))
  have e1 : ∀ b, val (tens ρ φ) (∑ a : Fin 2, ∑ d : Fin 2, (U b a d • ((S (s b, a))ᴴ * S (t b, d)) +
      star (U b a d) • ((S (t b, d))ᴴ * S (s b, a)))) = c b * val ρ (e b • ((S (s b))ᴴ * S (t b)) + star (e b) • ((S (t b))ᴴ * S (s b))) +
        c b * val φ ((S (s b))ᴴ * S (t b) + (S (t b))ᴴ * S (s b)) + ((m ^ 2 * ‖D b‖ ^ 2 : ℝ) : ℂ) := fun b =>
    val_bond hρ hφ hm (s b) (t b) (c b) (e b)
  have e2 : ∀ x, val (tens ρ φ) (∑ a : Fin 2, (μ x : ℂ) • ((S (x, a))ᴴ * S (x, a))) =
      μ x * (val ρ ((S x)ᴴ * S x) + val φ ((S x)ᴴ * S x)) := fun x => by
    rw [Fin.sum_univ_two, hop00, hop11, left_apply, right_apply, map_add, map_smul, map_smul, val_tens, val_tens, val_one hρ, val_one hφ,
      smul_eq_mul, smul_eq_mul]
    ring
  have e3 : val ρ (H s t μ A) = -∑ b, val ρ (e b • ((S (s b))ᴴ * S (t b)) + star (e b) • ((S (t b))ᴴ * S (s b)))
      - ∑ x, μ x * val ρ ((S x)ᴴ * S x) := by
    simp only [H, map_sub, map_neg, map_sum, he', map_smul, smul_eq_mul]; rfl
  have e4 : val φ (H s t μ 0) = -∑ b, val φ ((S (s b))ᴴ * S (t b) + (S (t b))ᴴ * S (s b)) - ∑ x, μ x * val φ ((S x)ᴴ * S x) := by
    simp only [H, map_sub, map_neg, map_sum, map_smul, smul_eq_mul]; simp
  rw [K, map_sub, map_neg, map_sum, map_sum] at key
  simp only [e1, e2] at key
  rw [e3, e4]
  simp only [Complex.sub_re, Complex.neg_re, Complex.re_sum, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, sum_add_distrib,
    mul_add] at key ⊢
  have hb : ∀ b, 0 ≤ (1 - c b) * (val ρ (e b • ((S (s b))ᴴ * S (t b)) + star (e b) • ((S (t b))ᴴ * S (s b)))).re → True := fun _ _ => trivial
  have hbond : ∀ b, m ^ 2 / 2 * ‖D b‖ ^ 2 ≤
      c b * (val ρ (e b • ((S (s b))ᴴ * S (t b)) + star (e b) • ((S (t b))ᴴ * S (s b)))).re +
      c b * (val φ ((S (s b))ᴴ * S (t b) + (S (t b))ᴴ * S (s b))).re + m ^ 2 * ‖D b‖ ^ 2 -
      (val ρ (e b • ((S (s b))ᴴ * S (t b)) + star (e b) • ((S (t b))ᴴ * S (s b)))).re -
      (val φ ((S (s b))ᴴ * S (t b) + (S (t b))ᴴ * S (s b))).re := fun b => by
    have t1 := hop_le_one hρ (hst b) (he1 b)
    have t2 := hop_le_one hφ (hst b) (e := 1) (by simp)
    rw [star_one, one_smul, one_smul] at t2
    have c0 : 0 ≤ c b := Real.sqrt_nonneg _
    have c1 : c b ≤ 1 := Real.sqrt_le_one.2 (by linarith [sq_nonneg ‖β b‖]) 
    have c2 : 1 - c b ≤ m ^ 2 / 4 * ‖D b‖ ^ 2 := by rw [← hβn]; nlinarith [hc2 b]
    generalize (val ρ (e b • ((S (s b))ᴴ * S (t b)) + star (e b) • ((S (t b))ᴴ * S (s b)))).re = p at t1 ⊢
    generalize (val φ ((S (s b))ᴴ * S (t b) + (S (t b))ᴴ * S (s b))).re = q at t2 ⊢
    nlinarith [mul_le_mul_of_nonneg_left t1 (sub_nonneg.2 c1), mul_le_mul_of_nonneg_left t2 (sub_nonneg.2 c1)]
  have hs := sum_le_sum fun b (_ : b ∈ univ) => hbond b
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hs key ⊢
  simp only [map_add, Complex.add_re, sum_add_distrib] at hs key ⊢
  linarith
end main
end TwoCopies
