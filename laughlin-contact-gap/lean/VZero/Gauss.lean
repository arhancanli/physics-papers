/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VZero.Cross
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Complex.Isometry

/-! Evaluation at a point along a direction `v`: `ev v t = f(z with component t v along v)`, a polynomial in `t`, its Gaussian integral
over `t ∈ ℂ`, and the vector `qv v t M f` (the coherent projector at `t v` applied to `f`, with the exponential series cut at `M`). -/

namespace VZero
open Finset Matrix MeasureTheory Real
open scoped ComplexConjugate InnerProductSpace

/-! ### Gaussian integrals over `ℂ` -/
theorem gauss_integrable (m : ℕ) {s : ℝ} (hs : 0 < s) : Integrable fun t : ℂ => ‖t‖ ^ m * Real.exp (-s * ‖t‖ ^ 2) := by
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (m : ℝ)) (b := s) (by norm_num) (by linarith) hs
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  refine Integrable.of_integral_ne_zero ?_
  rw [h]
  have h1 := Real.Gamma_pos_of_pos (s := ((m : ℝ) + 2) / 2) (by linarith)
  have h2 := Real.rpow_pos_of_pos hs (-((m : ℝ) + 2) / 2)
  have h3 := Real.pi_pos
  positivity

theorem gauss_pow (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ t : ℂ, ‖t‖ ^ (2 * k) * Real.exp (-s * ‖t‖ ^ 2) = π * (k.factorial / s ^ (k + 1)) := by
  have h0 : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((2 * k : ℕ) : ℝ)) (b := s) (by norm_num) (by linarith) hs
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  have e1 : (((2 * k : ℕ) : ℝ) + 2) / 2 = k + 1 := by push_cast; ring
  have e2 : -(((2 * k : ℕ) : ℝ) + 2) / 2 = -((k + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [h, e1, e2, Real.rpow_neg hs.le, Real.rpow_natCast, Real.Gamma_nat_eq_factorial]
  field_simp

theorem rot_int (c : Circle) (F : ℂ → ℂ) : ∫ t : ℂ, F (c * t) = ∫ t : ℂ, F t := by
  have := (rotation c).measurePreserving.integral_comp (rotation c).toHomeomorph.measurableEmbedding F
  simpa [rotation_apply] using this

theorem int_ofReal (f : ℂ → ℝ) : ∫ t : ℂ, ((f t : ℝ) : ℂ) = ((∫ t : ℂ, f t : ℝ) : ℂ) := integral_ofReal (𝕜 := ℂ)

/-- `e^{-s|t|²} t̄^k t^l`. -/
noncomputable def Jt (s : ℝ) (k l : ℕ) (t : ℂ) : ℂ := (Real.exp (-s * ‖t‖ ^ 2) : ℂ) * (conj t ^ k * t ^ l)

theorem Jt_integrable {s : ℝ} (hs : 0 < s) (k l : ℕ) : Integrable (Jt s k l) := by
  refine (gauss_integrable (k + l) hs).mono' (Continuous.aestronglyMeasurable ?_) (Filter.Eventually.of_forall fun t => ?_)
  · unfold Jt; fun_prop
  · rw [Jt, norm_mul, norm_mul, norm_pow, norm_pow, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), pow_add]
    exact le_of_eq (mul_comm _ _)

theorem Jt_int {s : ℝ} (hs : 0 < s) (k l : ℕ) : ∫ t, Jt s k l t = if k = l then ((π * (k.factorial / s ^ (k + 1)) : ℝ) : ℂ) else 0 := by
  split_ifs with h
  · subst h
    rw [← gauss_pow k hs, ← int_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [Jt]
    rw [← mul_pow, Complex.conj_mul']; push_cast; ring
  · set c : Circle := Circle.exp (π / ((l : ℝ) - k)) with hc
    have hlk : ((l : ℂ) - k) ≠ 0 := sub_ne_zero.2 fun h' => h (by exact_mod_cast h'.symm)
    have hc1 : (conj (c : ℂ)) ^ k * (c : ℂ) ^ l = -1 := by
      rw [hc, Circle.coe_exp, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_pi_mul_I]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; field_simp; ring
    have e : ∀ t, Jt s k l (c * t) = -Jt s k l t := fun t => by
      simp only [Jt]
      rw [norm_mul, Circle.norm_coe, one_mul, map_mul, mul_pow, mul_pow]
      linear_combination ((Real.exp (-s * ‖t‖ ^ 2) : ℂ) * (conj t ^ k * t ^ l)) * hc1
    have h2 := rot_int c (Jt s k l)
    rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_neg] at h2
    exact self_eq_neg.1 h2.symm

theorem self_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

/-- **Gaussian integral of the square of a polynomial in `t`** with coefficients in an inner product space. -/
theorem gauss_form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u : ℕ → E) (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun t : ℂ => Real.exp (-s * ‖t‖ ^ 2) * ‖∑ k ∈ range N, t ^ k • u k‖ ^ 2) ∧
    ∫ t : ℂ, Real.exp (-s * ‖t‖ ^ 2) * ‖∑ k ∈ range N, t ^ k • u k‖ ^ 2 = π * ∑ k ∈ range N, (k.factorial / s ^ (k + 1)) * ‖u k‖ ^ 2 := by
  have e : ∀ t : ℂ, ((Real.exp (-s * ‖t‖ ^ 2) * ‖∑ k ∈ range N, t ^ k • u k‖ ^ 2 : ℝ) : ℂ)
      = ∑ k ∈ range N, ∑ l ∈ range N, Jt s k l t * ⟪u k, u l⟫_ℂ := fun t => by
    have : ((‖∑ k ∈ range N, t ^ k • u k‖ ^ 2 : ℝ) : ℂ) = ⟪∑ k ∈ range N, t ^ k • u k, ∑ k ∈ range N, t ^ k • u k⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [Complex.ofReal_mul, this, sum_inner, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [inner_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [inner_smul_left, inner_smul_right, map_pow, Jt]; ring
  have hi : ∀ k ∈ range N, ∀ l ∈ range N, Integrable fun t => Jt s k l t * ⟪u k, u l⟫_ℂ := fun k _ l _ => (Jt_integrable hs k l).mul_const _
  have hi' : ∀ k ∈ range N, Integrable fun t => ∑ l ∈ range N, Jt s k l t * ⟪u k, u l⟫_ℂ := fun k hk => integrable_finset_sum _ (hi k hk)
  have hI : Integrable fun t : ℂ => ((Real.exp (-s * ‖t‖ ^ 2) * ‖∑ k ∈ range N, t ^ k • u k‖ ^ 2 : ℝ) : ℂ) := by
    simp only [e]; exact integrable_finset_sum _ hi'
  refine ⟨by have h := hI.re; exact h, Complex.ofReal_injective ?_⟩
  rw [← int_ofReal, integral_congr_ae (Filter.Eventually.of_forall e), integral_finset_sum _ hi', mul_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [integral_finset_sum _ (hi k hk), sum_eq_single k]
  · rw [integral_mul_const, Jt_int hs, if_pos rfl, self_inner, ← Complex.ofReal_mul]; congr 1; ring
  · intro l _ hl; rw [integral_mul_const, Jt_int hs, if_neg (Ne.symm hl), zero_mul]
  · intro h; exact absurd hk h

/-! ### Evaluation along a direction -/
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The component along `v` is set to `t v`. -/
noncomputable def ev (v : ι → ℝ) (t : ℂ) : Module.End ℂ (Fock ι) := Sb (scM v 0) fun x => t * v x

omit [DecidableEq ι] in
theorem shift (A : Matrix ι ι ℝ) (t : ℂ) (v : ι → ℝ) (x : ι) : ∑ y, (A x y : ℂ) * (t * v y) = t * ((A *ᵥ v) x : ℝ) := by
  rw [mulVec, dotProduct]; push_cast; rw [mul_sum]; exact sum_congr rfl fun y _ => by ring

theorem ev_dV_orth {v w : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0) (h : v ⬝ᵥ w = 0) (t : ℂ) (f : Fock ι) : ev v t (dV w f) = dV w (ev v t f) := by
  have e : ∑ x, (w x : ℂ) * (t * v x) = 0 := by
    have : ∑ x, (w x : ℂ) * (t * v x) = t * ((v ⬝ᵥ w : ℝ) : ℂ) := by
      rw [dotProduct]; push_cast; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    rw [this, h]; simp
  rw [ev, Sb_dV, vecMul_scM, scM_orth hv h, e, zero_smul, add_zero]
theorem cV_ev_orth {v w : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0) (h : v ⬝ᵥ w = 0) (t : ℂ) (f : Fock ι) : cV w (ev v t f) = ev v t (cV w f) := by
  rw [ev, cV_Sb, scM_orth hv h]
theorem cV_ev {v : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0) (t : ℂ) (f : Fock ι) : cV v (ev v t f) = 0 := by
  rw [ev, cV_Sb, scM_self hv, zero_smul, cV_zero, map_zero]
theorem ev_dV {v : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0) (t : ℂ) (f : Fock ι) : ev v t (dV v f) = (t * ((v ⬝ᵥ v : ℝ) : ℂ)) • ev v t f := by
  have e : ∑ x, (v x : ℂ) * (t * v x) = t * ((v ⬝ᵥ v : ℝ) : ℂ) := by
    rw [dotProduct]; push_cast; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [ev, Sb_dV, vecMul_scM, scM_self hv, zero_smul, dV_zero, zero_add, e]
theorem ev_zero (v : ι → ℝ) : ev v 0 = P0 v := by
  rw [ev, P0, Sc]; congr 1; funext x; simp

theorem scM_idem {v : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0) : scM v 0 * scM v 0 = scM v 0 := by
  refine Matrix.mulVec_injective (funext fun w => ?_)
  rw [← mulVec_mulVec]
  refine scM_orth hv ?_ 0
  rw [scM_mulVec hv, dotProduct_sub, dotProduct_smul, smul_eq_mul]; field_simp; ring

theorem ev_P0 {v : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0) (t : ℂ) (f : Fock ι) : ev v t (P0 v f) = P0 v f := by
  rw [ev, P0, Sc, Sb_Sb, scM_idem hv]
  congr 2; funext x
  rw [shift, scM_self hv, zero_smul]; simp

theorem ev_sum {v : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0) {M : ℕ} {f : Fock ι} (hM : ∀ m, M ≤ m → (cV v ^ m) f = 0) (t : ℂ) :
    ev v t f = ∑ k ∈ range M, t ^ k • ((1 / (k.factorial : ℂ)) • P0 v ((cV v ^ k) f)) := by
  have e : f = ∑ k ∈ range M, (((1 / (v ⬝ᵥ v)) ^ k / k.factorial : ℝ) : ℂ) • (dV v ^ k) (P0 v ((cV v ^ k) f)) := by
    obtain ⟨n₀, h⟩ := taylor hv 1 f
    conv_lhs => rw [← Sc_one (v := v) f, ← h (max n₀ M) (le_max_left _ _), tay_apply]
    symm
    refine sum_subset (fun x hx => mem_range.2 (lt_of_lt_of_le (mem_range.1 hx) (le_max_right _ _))) fun k _ hk => ?_
    rw [hM k (not_lt.1 fun h => hk (mem_range.2 h)), map_zero, map_zero, smul_zero]
  have p : ∀ (k : ℕ) (g : Fock ι), ev v t ((dV v ^ k) g) = (t * ((v ⬝ᵥ v : ℝ) : ℂ)) ^ k • ev v t g := fun k => by
    induction k with
    | zero => intro g; simp
    | succ k ih => intro g; rw [pow_succ', Module.End.mul_apply, ev_dV hv, ih, smul_smul, ← pow_succ']
  conv_lhs => rw [e]
  rw [map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul, p, ev_P0 hv, smul_smul, smul_smul]
  congr 1
  have h1 : ((v ⬝ᵥ v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hv
  have h2 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  push_cast; rw [mul_pow, div_pow]; field_simp; simp

/-- **Gaussian integral of `|ev v t f|²`.** -/
theorem ev_int {v : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0) {M : ℕ} {f : Fock ι} (hM : ∀ m, M ≤ m → (cV v ^ m) f = 0) {s : ℝ} (hs : 0 < s) :
    Integrable (fun t : ℂ => Real.exp (-s * ‖t‖ ^ 2) * ‖ev v t f‖ ^ 2) ∧
    ∫ t : ℂ, Real.exp (-s * ‖t‖ ^ 2) * ‖ev v t f‖ ^ 2 = π * ∑ k ∈ range M, 1 / (k.factorial * s ^ (k + 1)) * ‖P0 v ((cV v ^ k) f)‖ ^ 2 := by
  have h := gauss_form (fun k => (1 / (k.factorial : ℂ)) • P0 v ((cV v ^ k) f)) M hs
  simp only [ev_sum hv hM]
  refine ⟨h.1, h.2.trans ?_⟩
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [norm_smul, mul_pow, norm_div, norm_one, Complex.norm_natCast]
  field_simp

/-- With the weight of the coherent states the integral is the norm: resolution of the identity. -/
theorem ev_int_norm {v : ι → ℝ} (hv : 0 < v ⬝ᵥ v) (f : Fock ι) :
    Integrable (fun t : ℂ => Real.exp (-(v ⬝ᵥ v) * ‖t‖ ^ 2) * ‖ev v t f‖ ^ 2) ∧
    ∫ t : ℂ, Real.exp (-(v ⬝ᵥ v) * ‖t‖ ^ 2) * ‖ev v t f‖ ^ 2 = π / (v ⬝ᵥ v) * ‖f‖ ^ 2 := by
  obtain ⟨M, hM⟩ := exists_deg f
  obtain ⟨n₀, h⟩ := norm_form hv.ne' f
  have h1 := ev_int hv.ne' (M := max n₀ M) (fun m hm => hM.eq_zero (le_of_max_le_right hm) v) hv
  refine ⟨h1.1, h1.2.trans ?_⟩
  rw [h _ (le_max_left n₀ M), div_mul_eq_mul_div, mul_div_assoc, sum_div]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [one_div_pow, pow_succ]; field_simp

/-! ### The coherent projector -/
/-- `e^{-|v|²|t|²} ∑_{m<M} (t̄ d)^m/m! ev v t f`. -/
noncomputable def qv (v : ι → ℝ) (t : ℂ) (M : ℕ) (f : Fock ι) : Fock ι :=
  (Real.exp (-(v ⬝ᵥ v) * ‖t‖ ^ 2) : ℂ) • ∑ m ∈ range M, (conj t ^ m / (m.factorial : ℂ)) • (dV v ^ m) (ev v t f)

theorem qv_inner {v : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0) {M : ℕ} {h : Fock ι} (hM : ∀ m, M ≤ m → (cV v ^ m) h = 0) (t : ℂ) (f : Fock ι) :
    ⟪qv v t M f, h⟫_ℂ = (Real.exp (-(v ⬝ᵥ v) * ‖t‖ ^ 2) : ℂ) * ⟪ev v t f, ev v t h⟫_ℂ := by
  rw [qv, inner_smul_left, Complex.conj_ofReal, sum_inner, ev_sum hv hM, inner_sum]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  have e : P0 v (ev v t f) = ev v t f := Sc_ker hv (cV_ev hv t f) 0
  rw [inner_smul_left, pow_adj, inner_smul_right, inner_smul_right, ← P0_adj, e, map_div₀, map_pow, Complex.conj_conj, Complex.conj_natCast]
  ring

theorem qv_norm {v : ι → ℝ} (hv : 0 < v ⬝ᵥ v) (M : ℕ) (t : ℂ) (f : Fock ι) :
    ‖qv v t M f‖ ^ 2 ≤ Real.exp (-(v ⬝ᵥ v) * ‖t‖ ^ 2) * ‖ev v t f‖ ^ 2 := by
  set E := Real.exp (-(v ⬝ᵥ v) * ‖t‖ ^ 2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set P := ∑ m ∈ range M, ((v ⬝ᵥ v) * ‖t‖ ^ 2) ^ m / m.factorial with hP
  have h1 : E * P ≤ 1 := by
    have : P ≤ Real.exp ((v ⬝ᵥ v) * ‖t‖ ^ 2) := Real.sum_le_exp_of_nonneg (by positivity) M
    calc E * P ≤ E * Real.exp ((v ⬝ᵥ v) * ‖t‖ ^ 2) := by gcongr
      _ = 1 := by rw [hE, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have h2 : ((‖∑ m ∈ range M, (conj t ^ m / (m.factorial : ℂ)) • (dV v ^ m) (ev v t f)‖ ^ 2 : ℝ) : ℂ) = ((P * ‖ev v t f‖ ^ 2 : ℝ) : ℂ) := by
    have e1 : ∀ x : Fock ι, ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := fun x => by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [Complex.ofReal_mul, e1, e1, sum_inner, hP, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun m hm => ?_
    rw [inner_sum, sum_eq_single m]
    · rw [inner_smul_left, inner_smul_right, mode_orth (cV_ev hv.ne' t f) (cV_ev hv.ne' t f), if_pos rfl, map_div₀, map_pow, Complex.conj_conj,
        Complex.conj_natCast]
      have h3 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      have h4 : conj t * t = ((‖t‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul']; norm_cast
      have h5 : conj t ^ m * t ^ m = ((‖t‖ ^ 2 : ℝ) : ℂ) ^ m := by rw [← mul_pow, h4]
      push_cast at h5 ⊢
      rw [mul_pow, ← h5]; field_simp
    · intro l _ hl
      rw [inner_smul_left, inner_smul_right, mode_orth (cV_ev hv.ne' t f) (cV_ev hv.ne' t f), if_neg (Ne.symm hl), mul_zero, mul_zero]
    · intro h; exact absurd hm h
  have h3 := Complex.ofReal_injective h2
  rw [qv, norm_smul, mul_pow, h3, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE0]
  have : E ^ 2 * (P * ‖ev v t f‖ ^ 2) = (E * P) * (E * ‖ev v t f‖ ^ 2) := by ring
  rw [this]
  exact mul_le_of_le_one_left (by positivity) h1

theorem ev_norm_le {v : ι → ℝ} (hv : 0 < v ⬝ᵥ v) (t : ℂ) (f : Fock ι) :
    Real.exp (-(v ⬝ᵥ v) * ‖t‖ ^ 2) * ‖ev v t f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  obtain ⟨M, hM⟩ := exists_deg f
  have h1 := qv_norm hv M t f
  have h2 := qv_inner hv.ne' (fun m hm => hM.eq_zero hm v) t f
  have h3 := norm_sub_sq (𝕜 := ℂ) (qv v t M f) f
  have h4 : RCLike.re ⟪qv v t M f, f⟫_ℂ = Real.exp (-(v ⬝ᵥ v) * ‖t‖ ^ 2) * ‖ev v t f‖ ^ 2 := by
    rw [h2]; show Complex.re _ = _
    rw [Complex.re_ofReal_mul]; congr 1; exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [h4] at h3
  nlinarith [sq_nonneg ‖qv v t M f - f‖]
end
end VZero
