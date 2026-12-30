/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoChargedOrder.Extract

/-!
# Capacity and permanent (Gurvits 2008)

`gurvits_poly`: let `p` be a homogeneous polynomial of degree `n` in `n` variables with coefficients `≥ 0` and without zeros with all variables in the right half plane.  If
`C ∏ f_i ≤ p(f)` for all `f > 0`, then `C n! / n^n` is at most the coefficient of `∏ x_i`.  For products of linear forms, `gurvits`: if
`C ∏ f_j ≤ ∏_i ∑_j a_ij f_j` for all `f > 0`, then `C ≤ (n^n / n!) ∑_σ ∏_i a_{i,σ(i)}`.  The proof is the one of Gurvits, with one variable removed at a time.
-/

open Finset Filter Topology
open scoped Nat

namespace NoChargedOrder

section Slices
open MvPolynomial

/-- All variables but one are fixed. -/
noncomputable def sl {m : ℕ} (u : Fin m → ℂ) (i : Fin m) (p : MvPolynomial (Fin m) ℝ) : Polynomial ℂ :=
  aeval (fun v => if v = i then Polynomial.X else Polynomial.C (u v)) p

theorem sl_eval {m : ℕ} (u : Fin m → ℂ) (i : Fin m) (s : ℂ) (p : MvPolynomial (Fin m) ℝ) :
    (sl u i p).eval s = aeval (Function.update u i s) p := by
  unfold sl
  induction p using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq, IsScalarTower.algebraMap_apply ℝ ℂ (Polynomial ℂ)]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, aeval_X, Polynomial.eval_mul, hp]
    congr 1
    by_cases h : v = i
    · subst h; simp
    · simp [h]

theorem sl_derivative {m : ℕ} (u : Fin m → ℂ) (i : Fin m) (p : MvPolynomial (Fin m) ℝ) :
    (sl u i p).derivative = sl u i (pderiv i p) := by
  unfold sl
  induction p using MvPolynomial.induction_on with
  | C a => simp [IsScalarTower.algebraMap_apply ℝ ℂ (Polynomial ℂ)]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, aeval_X]
    by_cases h : v = i
    · subst h
      rw [pderiv_X_self]
      simp only [if_true, Polynomial.derivative_X, map_one]
      ring
    · rw [pderiv_X_of_ne h]
      simp only [if_neg h, Polynomial.derivative_C, map_zero]
      ring

theorem sl_natDegree {m : ℕ} (u : Fin m → ℂ) (i : Fin m) (p : MvPolynomial (Fin m) ℝ) : (sl u i p).natDegree ≤ p.totalDegree := by
  unfold sl
  rw [aeval_def, eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  have hdm : ∑ x, d x ≤ p.totalDegree := by
    have := le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  rw [IsScalarTower.algebraMap_apply ℝ ℂ (Polynomial ℂ), Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) hdm
  by_cases h : x = i
  · simp [h]
  · rw [if_neg h, ← Polynomial.C_pow, Polynomial.natDegree_C]
    exact Nat.zero_le _

theorem aeval_polyEach {m : ℕ} (p : MvPolynomial (Fin m) ℝ) : PolyEach p.totalDegree fun u : Fin m → ℂ => aeval u p := fun u i =>
  ⟨sl u i p, sl_natDegree u i p, fun z => (sl_eval u i z p).symm⟩

theorem aeval_cont {m : ℕ} (p : MvPolynomial (Fin m) ℝ) : Continuous fun u : Fin m → ℂ => aeval u p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq => exact (hp.add hq).congr fun u => by simp
  | mul_X p v hp => exact (hp.mul (continuous_apply v)).congr fun u => by simp

/-- The first variable is kept. -/
theorem fse_eval {n : ℕ} (x : Fin n → ℂ) (t : ℂ) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    ((finSuccEquiv ℝ n p).map (aeval x : MvPolynomial (Fin n) ℝ →ₐ[ℝ] ℂ).toRingHom).eval t = aeval (Fin.cons t x : Fin (n + 1) → ℂ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, aeval_X]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) v
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]

/-- The coefficient of the first power of the first variable. -/
noncomputable def q1 {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ) : MvPolynomial (Fin n) ℝ := (finSuccEquiv ℝ n p).coeff 1

theorem q1_eval {n : ℕ} (x : Fin n → ℂ) (p : MvPolynomial (Fin (n + 1)) ℝ) : aeval (Fin.cons 0 x : Fin (n + 1) → ℂ) (pderiv 0 p) = aeval x (q1 p) := by
  have e : ((finSuccEquiv ℝ n p).map (aeval x : MvPolynomial (Fin n) ℝ →ₐ[ℝ] ℂ).toRingHom) = sl (Fin.cons 0 x) 0 p := by
    refine Polynomial.funext fun t => ?_
    rw [fse_eval, sl_eval, Fin.update_cons_zero]
  have h1 : (sl (Fin.cons 0 x : Fin (n + 1) → ℂ) 0 p).derivative.eval 0 = aeval (Fin.cons 0 x : Fin (n + 1) → ℂ) (pderiv 0 p) := by
    rw [sl_derivative, sl_eval, Fin.update_cons_zero]
  rw [← h1, ← e, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, Polynomial.coeff_map, q1]
  simp

theorem q1_real {n : ℕ} (f : Fin n → ℝ) (p : MvPolynomial (Fin (n + 1)) ℝ) : ((finSuccEquiv ℝ n p).map (eval f)).coeff 1 = eval f (q1 p) := by
  rw [Polynomial.coeff_map, q1]

end Slices

/-! ### One variable -/

theorem one_var (N : ℕ) (r : Polynomial ℝ) (hd : r.natDegree ≤ N + 1) (h0 : ∀ k, 0 ≤ r.coeff k) (hz : ∀ s ∈ Complex.slitPlane, Polynomial.aeval s r ≠ 0)
    (C : ℝ) (hC : ∀ t : ℝ, 0 < t → C * t ≤ r.eval t) : C * ((N : ℝ) / (N + 1)) ^ N ≤ r.coeff 1 := by
  have hg0 : 0 ≤ ((N : ℝ) / (N + 1)) ^ N := by positivity
  have hg1 : ((N : ℝ) / (N + 1)) ^ N ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; linarith)
  rcases le_or_gt C 0 with hC0 | hC0
  · exact (mul_nonpos_of_nonpos_of_nonneg hC0 hg0).trans (h0 1)
  rcases (h0 0).eq_or_lt with hr | hr
  · -- the constant term is zero
    obtain ⟨r', hr'⟩ : Polynomial.X ∣ r := Polynomial.X_dvd_iff.2 hr.symm
    have h1 : ∀ t : ℝ, 0 < t → C ≤ r'.eval t := fun t ht => by
      have := hC t ht
      rw [hr', Polynomial.eval_mul, Polynomial.eval_X, mul_comm C] at this
      exact le_of_mul_le_mul_left this ht
    have h2 : C ≤ r'.eval 0 := ge_of_tendsto ((r'.continuous.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun t ht => h1 t ht)
    have h3 : r.coeff 1 = r'.eval 0 := by rw [hr', Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]
    rw [h3]
    calc _ ≤ C * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; exact h2
  · set c0 := r.coeff 0 with hc0
    set s := r.coeff 1 / c0 with hs
    have hs0 : 0 ≤ s := div_nonneg (h0 1) hr.le
    set r' := Polynomial.C c0⁻¹ * r with hr'
    have hb := coeff_le (N + 1) r' (by rw [hr', Polynomial.natDegree_C_mul (inv_ne_zero hr.ne')]; exact hd)
      (by rw [hr', Polynomial.coeff_C_mul]; exact inv_mul_cancel₀ hr.ne') (fun z hz' => by
        rw [hr', map_mul, Polynomial.aeval_C]
        exact mul_ne_zero (by simpa using hr.ne') (hz z hz'))
    have e1 : r'.coeff 1 = s := by rw [hr', Polynomial.coeff_C_mul, hs]; ring
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have up : ∀ t : ℝ, 0 < t → r.eval t ≤ c0 * (1 + s * t / (N + 1)) ^ (N + 1) := by
      intro t ht
      have e2 : r.eval t = c0 * r'.eval t := by rw [hr', Polynomial.eval_mul, Polynomial.eval_C, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
      have e3 : r'.eval t ≤ (1 + s * t / (N + 1)) ^ (N + 1) := by
        have hd' : r'.natDegree < N + 1 + 1 := by rw [hr', Polynomial.natDegree_C_mul (inv_ne_zero hr.ne')]; omega
        rw [Polynomial.eval_eq_sum_range' hd', add_comm (1 : ℝ), add_pow]
        refine sum_le_sum fun k _ => ?_
        have := hb k
        rw [e1] at this
        push_cast at this
        calc _ ≤ (((N + 1).choose k : ℕ) : ℝ) * (s / (N + 1)) ^ k * t ^ k := by gcongr
          _ = _ := by rw [one_pow, mul_one, mul_div_assoc, mul_comm s, div_mul_eq_mul_div, mul_div_assoc, mul_pow]; ring
      rw [e2]; gcongr
    have key : ∀ t : ℝ, 0 < t → C * t ≤ c0 * (1 + s * t / (N + 1)) ^ (N + 1) := fun t ht => (hC t ht).trans (up t ht)
    have e4 : r.coeff 1 = c0 * s := by rw [hs]; field_simp
    rw [e4]
    rcases hs0.eq_or_lt with hs1 | hs1
    · exfalso
      have := key (c0 / C + 1) (by positivity)
      rw [← hs1] at this
      have h5 : C * (c0 / C + 1) = c0 + C := by field_simp
      rw [h5] at this
      simp at this
      linarith
    · rcases Nat.eq_zero_or_pos N with rfl | hN1
      · simp only [CharP.cast_eq_zero, zero_div, pow_zero, mul_one]
        by_contra hc
        have hc : 0 < C - c0 * s := by linarith
        have := key (c0 / (C - c0 * s) + 1) (by positivity)
        have h5 : (C - c0 * s) * (c0 / (C - c0 * s) + 1) = c0 + (C - c0 * s) := by field_simp
        simp at this
        nlinarith
      · have hN2 : (0 : ℝ) < N := by exact_mod_cast hN1
        have := key ((N + 1) / (s * N)) (by positivity)
        have h5 : 1 + s * (((N : ℝ) + 1) / (s * N)) / (N + 1) = (N + 1) / N := by field_simp
        rw [h5, pow_succ] at this
        have h6 : (((N : ℝ) + 1) / N) ^ N * ((N : ℝ) / (N + 1)) ^ N = 1 := by rw [← mul_pow]; field_simp; simp
        have h7 : C ≤ c0 * s * (((N : ℝ) + 1) / N) ^ N := by
          have h8 : C * (((N : ℝ) + 1) / (s * N)) = (C / s) * (((N : ℝ) + 1) / N) := by field_simp
          rw [h8, ← mul_assoc] at this
          have h9 := le_of_mul_le_mul_right this (by positivity)
          rw [div_le_iff₀ hs1] at h9
          linarith
        calc _ ≤ c0 * s * (((N : ℝ) + 1) / N) ^ N * ((N : ℝ) / (N + 1)) ^ N := by gcongr
          _ = _ := by rw [mul_assoc, h6, mul_one]

/-! ### The induction -/

section Poly
open MvPolynomial

theorem hom_smul {m k : ℕ} (p : MvPolynomial (Fin m) ℝ) (hp : p.IsHomogeneous k) (z : ℂ) (u : Fin m → ℂ) :
    aeval (fun i => z * u i) p = z ^ k * aeval u p := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have h1 : ∑ i, d i = k := by
    have := hp (mem_support_iff.1 hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]; simp
  simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, h1]
  ring

/-- All exponents equal to one. -/
noncomputable def ones (n : ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1

theorem ones_cons (n : ℕ) : (ones n).cons 1 = ones (n + 1) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [ones]

theorem coeff_nonneg_eval {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (h0 : ∀ d, 0 ≤ p.coeff d) (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) : 0 ≤ eval f p := by
  rw [eval_eq']
  exact sum_nonneg fun d _ => mul_nonneg (h0 d) (prod_nonneg fun i _ => pow_nonneg (hf i) _)

theorem aeval_real {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (f : Fin m → ℝ) : aeval (fun i => (f i : ℂ)) p = ((eval f p : ℝ) : ℂ) := by
  have := aeval_algebraMap_apply ℂ f p
  simpa [Function.comp_def, coe_aeval_eq_eval] using this

/-- One variable is removed: the coefficient `q1 p` has no zeros in the half planes, or it vanishes at `(1, …, 1)`. -/
theorem q1_ne {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ) (h0 : ∀ d, 0 ≤ p.coeff d) (hz : ∀ u : Fin (n + 1) → ℂ, Pos u → aeval u p ≠ 0)
    (h1 : 0 < eval (fun _ => 1) (q1 p)) (x : Fin n → ℂ) (hx : Pos x) : aeval x (q1 p) ≠ 0 := by
  have pone : Pos (fun _ : Fin n => (1 : ℂ)) := fun _ => by simp
  have hcmp := cmp_of_ne (aeval_polyEach p) hz
  -- the derivative in the first variable
  have hd : ∀ u : Fin (n + 1) → ℂ, Pos u → aeval u (pderiv 0 p) ≠ 0 := by
    intro u hu
    have h2 := derivative_ne (sl u 0 p) (fun z hz' => by rw [sl_eval]; exact hz _ (hu.update 0 hz')) (fun hdeg => by
      rw [Polynomial.natDegree_eq_zero] at hdeg
      obtain ⟨a, ha⟩ := hdeg
      set B : ℝ := (∏ i : Fin n, cq (u i.succ) 1 ^ p.totalDegree) * ‖a‖ with hB
      have hB0 : 0 ≤ B := mul_nonneg (prod_nonneg fun i _ => pow_nonneg (cq_nonneg (hu i.succ) _) _) (norm_nonneg _)
      set t : ℝ := B / eval (fun _ => 1) (q1 p) + 1 with ht
      have ht0 : 0 < t := by positivity
      have ht' : 0 < ((t : ℝ) : ℂ).re := by simpa using ht0
      have h3 := hcmp (Function.update u 0 (t : ℂ)) (Fin.cons (t : ℂ) fun _ => 1) (hu.update 0 ht') (fun i => by
        refine Fin.cases ?_ (fun k => ?_) i
        · simpa using ht0
        · simp)
      rw [Fin.prod_univ_succ] at h3
      beta_reduce at h3
      rw [← sl_eval u 0 (t : ℂ) p, ← ha] at h3
      simp only [Function.update_self, Fin.cons_zero, Fin.cons_succ, cq_self, one_pow, one_mul, Polynomial.eval_C, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
        Function.update_of_ne] at h3
      have h4 : ‖aeval (Fin.cons (t : ℂ) fun _ => 1 : Fin (n + 1) → ℂ) p‖ = eval (Fin.cons t fun _ => 1 : Fin (n + 1) → ℝ) p := by
        have e : (Fin.cons (t : ℂ) fun _ => 1 : Fin (n + 1) → ℂ) = fun i => (((Fin.cons t fun _ => 1 : Fin (n + 1) → ℝ) i : ℝ) : ℂ) := by
          ext i; refine Fin.cases ?_ (fun k => ?_) i <;> simp
        rw [e, aeval_real, Complex.norm_real, Real.norm_of_nonneg]
        refine coeff_nonneg_eval p h0 _ fun i => ?_
        refine Fin.cases ?_ (fun k => ?_) i
        · simpa using ht0.le
        · simp
      have h5 : t * eval (fun _ => 1) (q1 p) ≤ eval (Fin.cons t fun _ => 1 : Fin (n + 1) → ℝ) p := by
        rw [eval_eq_eval_mv_eval', ← q1_real]
        set r := (finSuccEquiv ℝ n p).map (eval fun _ => (1 : ℝ)) with hr
        have hr0 : ∀ k, 0 ≤ r.coeff k := fun k => by
          rw [hr, Polynomial.coeff_map]
          exact coeff_nonneg_eval _ (fun d => by rw [finSuccEquiv_coeff_coeff]; exact h0 _) _ fun _ => zero_le_one
        rw [Polynomial.eval_eq_sum_range' (n := r.natDegree + 2) (by omega)]
        calc _ = r.coeff 1 * t ^ 1 := by rw [pow_one, mul_comm]
          _ ≤ _ := single_le_sum (f := fun k => r.coeff k * t ^ k) (fun k _ => mul_nonneg (hr0 k) (pow_nonneg ht0.le k)) (mem_range.2 (by omega))
      rw [h4] at h3
      have h6 : t * eval (fun _ => 1) (q1 p) = B + eval (fun _ => 1) (q1 p) := by rw [ht]; field_simp
      linarith) (u 0) (hu 0)
    rw [sl_derivative, sl_eval, Function.update_eq_self] at h2
    exact h2
  have h2 := (cmp_of_ne (aeval_polyEach (pderiv 0 p)) hd).drop (aeval_cont _)
  have e : (fun θ : Fin n → ℂ => aeval (Fin.cons 0 θ : Fin (n + 1) → ℂ) (pderiv 0 p)) = fun θ => aeval θ (q1 p) := funext fun θ => q1_eval θ p
  rw [e] at h2
  refine h2.ne (aeval_cont _) (fun _ => 1) (fun _ => by simp) ?_ x hx
  have := aeval_real (q1 p) (fun _ => 1)
  simp only [Complex.ofReal_one] at this
  rw [this]
  exact_mod_cast h1.ne'

theorem gurvits_poly : ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℝ), p.IsHomogeneous n → (∀ d, 0 ≤ p.coeff d) → (∀ u : Fin n → ℂ, Pos u → aeval u p ≠ 0) →
    ∀ C : ℝ, (∀ f : Fin n → ℝ, (∀ i, 0 < f i) → C * ∏ i, f i ≤ eval f p) → C * ((n ! : ℝ) / n ^ n) ≤ p.coeff (ones n) := by
  intro n
  induction n with
  | zero =>
    intro p _ _ _ C hC
    have h1 := hC (fun _ => 1) (fun i => i.elim0)
    have h2 : p = MvPolynomial.C (p.coeff 0) := eq_C_of_isEmpty p
    have h3 : ones 0 = 0 := Subsingleton.elim _ _
    rw [h2] at h1
    simpa [h3] using h1
  | succ n ih =>
    intro p hh h0 hz C hC
    set q := q1 p with hq
    have q0 : ∀ d, 0 ≤ q.coeff d := fun d => by rw [hq, q1, finSuccEquiv_coeff_coeff]; exact h0 _
    have qh : q.IsHomogeneous n := hh.finSuccEquiv_coeff_isHomogeneous 1 n (by ring)
    -- the inequality for the coefficient
    have hC' : ∀ f : Fin n → ℝ, (∀ i, 0 < f i) → (C * ((n : ℝ) / (n + 1)) ^ n) * ∏ i, f i ≤ eval f q := by
      intro f hf
      set r := (finSuccEquiv ℝ n p).map (eval f) with hr
      have re : ∀ t : ℝ, r.eval t = eval (Fin.cons t f : Fin (n + 1) → ℝ) p := fun t => by rw [eval_eq_eval_mv_eval']
      have := one_var n r (by
          refine (Polynomial.natDegree_map_le).trans ?_
          rw [natDegree_finSuccEquiv]
          exact (degreeOf_le_totalDegree _ _).trans hh.totalDegree_le) (fun k => by
          rw [hr, Polynomial.coeff_map]
          exact coeff_nonneg_eval _ (fun d => by rw [finSuccEquiv_coeff_coeff]; exact h0 _) _ fun i => (hf i).le) (fun s hs => by
          obtain ⟨z, hz1, rfl⟩ := exists_sqrt s hs
          have hz0 : z ≠ 0 := by rintro rfl; simp at hz1
          have e1 : Polynomial.aeval (z * z) r = aeval (Fin.cons (z * z) fun i => (f i : ℂ) : Fin (n + 1) → ℂ) p := by
            rw [← fse_eval, hr, ← Polynomial.eval_map_algebraMap, Polynomial.map_map]
            congr 1
            congr 1
            ext i
            · simp
            · simp
          have e2 : (Fin.cons (z * z) fun i => (f i : ℂ) : Fin (n + 1) → ℂ) = fun i => z * (Fin.cons z fun i => z⁻¹ * (f i : ℂ) : Fin (n + 1) → ℂ) i := by
            ext i; refine Fin.cases ?_ (fun k => ?_) i
            · simp
            · simp [← mul_assoc, mul_inv_cancel₀ hz0]
          rw [e1, e2, hom_smul p hh]
          refine mul_ne_zero (pow_ne_zero _ hz0) (hz _ fun i => ?_)
          refine Fin.cases ?_ (fun k => ?_) i
          · simpa using hz1
          · simp only [Fin.cons_succ]
            rw [mul_comm, Complex.re_ofReal_mul, Complex.inv_re]
            exact mul_pos (hf k) (div_pos hz1 (Complex.normSq_pos.2 hz0))) (C * ∏ i, f i) (fun t ht => by
          rw [re]
          have := hC (Fin.cons t f) (fun i => by
            refine Fin.cases ?_ (fun k => ?_) i
            · simpa using ht
            · simpa using hf k)
          rw [Fin.prod_univ_succ] at this
          simp only [Fin.cons_zero, Fin.cons_succ] at this
          linarith)
      rw [hr, q1_real, ← hq] at this
      linarith
    have hfac : ((n + 1) ! : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (n + 1) = ((n : ℝ) / (n + 1)) ^ n * ((n ! : ℝ) / n ^ n) := by
      have h1 : ((n : ℝ) / (n + 1)) ^ n * ((n ! : ℝ) / n ^ n) = (n ! : ℝ) / (n + 1) ^ n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have : (n : ℝ) ^ n ≠ 0 := by positivity
          rw [div_pow]; field_simp
      rw [h1, Nat.factorial_succ]
      push_cast
      have : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    have hco : q.coeff (ones n) = p.coeff (ones (n + 1)) := by rw [hq, q1, finSuccEquiv_coeff_coeff, ones_cons]
    rw [hfac, ← hco]
    have e0 := coeff_nonneg_eval q q0 (fun _ => 1) (fun _ => zero_le_one)
    rcases e0.eq_or_lt with h1 | h1
    · have h2 := hC' (fun _ => 1) (fun _ => one_pos)
      rw [← h1, prod_const_one, mul_one] at h2
      have h3 : 0 ≤ (n ! : ℝ) / n ^ n := by positivity
      calc _ = C * ((n : ℝ) / (n + 1)) ^ n * ((n ! : ℝ) / n ^ n) := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2 h3
        _ ≤ _ := q0 _
    · have := ih q qh q0 (fun u hu => q1_ne p h0 hz h1 u hu) _ hC'
      calc _ = C * ((n : ℝ) / (n + 1)) ^ n * ((n ! : ℝ) / n ^ n) := by ring
        _ ≤ _ := this

/-! ### Products of linear forms -/

/-- `∏_i ∑_j a_ij x_j`. -/
noncomputable def forms {n : ℕ} (a : Fin n → Fin n → ℝ) : MvPolynomial (Fin n) ℝ := ∏ i, ∑ j, C (a i j) * X j

theorem forms_coeff {n : ℕ} (a : Fin n → Fin n → ℝ) (d : Fin n →₀ ℕ) :
    (forms a).coeff d = ∑ k : Fin n → Fin n, if (∑ i, Finsupp.single (k i) 1) = d then ∏ i, a i (k i) else 0 := by
  classical
  rw [forms, Finset.prod_univ_sum, coeff_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun k _ => ?_
  have h1 : ∏ i, (C (a i (k i)) * X (k i) : MvPolynomial (Fin n) ℝ) = monomial (∑ i, Finsupp.single (k i) 1) (∏ i, a i (k i)) := by
    have h2 : ∀ i, (C (a i (k i)) * X (k i) : MvPolynomial (Fin n) ℝ) = monomial (Finsupp.single (k i) 1) (a i (k i)) := fun i => by
      rw [X, C_mul_monomial, mul_one]
    simp only [h2]
    exact (monomial_sum_prod _ _ _).symm
  rw [h1, coeff_monomial]

theorem forms_ones {n : ℕ} (a : Fin n → Fin n → ℝ) : (forms a).coeff (ones n) = ∑ σ : Equiv.Perm (Fin n), ∏ i, a i (σ i) := by
  classical
  rw [forms_coeff]
  have h1 : ∀ k : Fin n → Fin n, (∑ i, Finsupp.single (k i) 1) = ones n ↔ Function.Bijective k := by
    intro k
    have h2 : ∀ j, (∑ i, Finsupp.single (k i) 1 : Fin n →₀ ℕ) j = (univ.filter fun i => k i = j).card := fun j => by
      rw [Finsupp.finsetSum_apply, card_filter]
      exact sum_congr rfl fun i _ => by rw [Finsupp.single_apply]
    constructor
    · intro h
      have h3 : ∀ j, (univ.filter fun i => k i = j).card = 1 := fun j => by rw [← h2, h]; simp [ones]
      refine Finite.surjective_iff_bijective.1 fun j => ?_
      obtain ⟨i, hi⟩ := card_pos.1 (by rw [h3 j]; exact one_pos)
      exact ⟨i, (mem_filter.1 hi).2⟩
    · intro h
      ext j
      rw [h2]
      obtain ⟨i, hi⟩ := h.2 j
      have : (univ.filter fun i => k i = j) = {i} := by
        ext i'; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun h' => h.1 (h'.trans hi.symm), fun h' => by rw [h', hi]⟩
      rw [this]; simp [ones]
  simp only [h1]
  rw [← sum_filter]
  symm
  refine sum_bij (fun σ _ => (σ : Fin n → Fin n)) (fun σ _ => mem_filter.2 ⟨mem_univ _, σ.bijective⟩) (fun σ _ τ _ h => Equiv.coe_fn_injective h) (fun k hk => ?_) (fun σ _ => rfl)
  exact ⟨Equiv.ofBijective k (mem_filter.1 hk).2, mem_univ _, rfl⟩

theorem forms_hom {n : ℕ} (a : Fin n → Fin n → ℝ) : (forms a).IsHomogeneous n := by
  have h1 : ∀ i ∈ (univ : Finset (Fin n)), (∑ j, C (a i j) * X j : MvPolynomial (Fin n) ℝ).IsHomogeneous 1 := fun i _ => by
    refine IsHomogeneous.sum _ _ _ fun j _ => ?_
    have := (isHomogeneous_C (Fin n) (a i j)).mul (isHomogeneous_X ℝ j)
    rwa [zero_add] at this
  have := IsHomogeneous.prod univ (fun i => (∑ j, C (a i j) * X j : MvPolynomial (Fin n) ℝ)) (fun _ => 1) h1
  rwa [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this

theorem forms_nonneg {n : ℕ} (a : Fin n → Fin n → ℝ) (ha : ∀ i j, 0 ≤ a i j) (d : Fin n →₀ ℕ) : 0 ≤ (forms a).coeff d := by
  rw [forms_coeff]
  refine sum_nonneg fun k _ => ?_
  split_ifs
  · exact prod_nonneg fun i _ => ha _ _
  · exact le_rfl

theorem forms_ne {n : ℕ} (a : Fin n → Fin n → ℝ) (ha : ∀ i j, 0 ≤ a i j) (hrow : ∀ i, ∃ j, 0 < a i j) (u : Fin n → ℂ) (hu : Pos u) :
    aeval u (forms a) ≠ 0 := by
  have e : aeval u (forms a) = ∏ i, ∑ j, (a i j : ℂ) * u j := by simp [forms, map_prod, map_sum]
  rw [e]
  refine prod_ne_zero_iff.2 fun i _ h0 => ?_
  have h1 := congrArg Complex.re h0
  rw [Complex.re_sum, Complex.zero_re] at h1
  obtain ⟨j, hj⟩ := hrow i
  have h2 : ∀ j, 0 ≤ ((a i j : ℂ) * u j).re := fun j => by rw [Complex.re_ofReal_mul]; exact mul_nonneg (ha i j) (hu j).le
  have h3 := (sum_eq_zero_iff_of_nonneg fun j _ => h2 j).1 h1 j (mem_univ j)
  rw [Complex.re_ofReal_mul] at h3
  exact (mul_pos hj (hu j)).ne' h3

/-- **The inequality of Gurvits for a matrix with entries `≥ 0`.** -/
theorem gurvits {n : ℕ} (a : Fin n → Fin n → ℝ) (ha : ∀ i j, 0 ≤ a i j) (D : ℝ)
    (hD : ∀ f : Fin n → ℝ, (∀ i, 0 < f i) → D * ∏ j, f j ≤ ∏ i, ∑ j, a i j * f j) : D ≤ (n : ℝ) ^ n / n ! * ∑ σ : Equiv.Perm (Fin n), ∏ i, a i (σ i) := by
  have hperm : 0 ≤ ∑ σ : Equiv.Perm (Fin n), ∏ i, a i (σ i) := sum_nonneg fun σ _ => prod_nonneg fun i _ => ha _ _
  have hnn : (0 : ℝ) < (n ! : ℝ) / n ^ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · positivity
  by_cases hrow : ∀ i, ∃ j, 0 < a i j
  · have ev : ∀ f : Fin n → ℝ, eval f (forms a) = ∏ i, ∑ j, a i j * f j := fun f => by simp [forms, eval_prod, eval_sum]
    have h1 := gurvits_poly n (forms a) (forms_hom a) (forms_nonneg a ha) (forms_ne a ha hrow) D (fun f hf => by rw [ev]; exact hD f hf)
    rw [forms_ones] at h1
    have h2 : (n : ℝ) ^ n / n ! = ((n ! : ℝ) / n ^ n)⁻¹ := (inv_div _ _).symm
    rw [h2, inv_mul_eq_div, le_div_iff₀ hnn]
    exact h1
  · push Not at hrow
    obtain ⟨i, hi⟩ := hrow
    have h1 := hD (fun _ => 1) (fun _ => one_pos)
    have h2 : ∑ j, a i j * 1 = 0 := sum_eq_zero fun j _ => by rw [le_antisymm (hi j) (ha i j), zero_mul]
    rw [prod_const_one, mul_one, prod_eq_zero (mem_univ i) h2] at h1
    exact h1.trans (by positivity)

end Poly

end NoChargedOrder
