/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoChargedOrder.Model

/-!
# The generating function of the correlations of pairs

`src f g f' g' z w = exp (w ∑ f_x b*_x) exp (z ∑ g_x b_x) exp (w ∑ f'_x b*_x) exp (z ∑ g'_x b_x)` with weights `≥ 0`.
`ineq_rho`: the trace with `e^{-βH}` satisfies the inequality of `eval_le`, in both variables in the right half plane.  Expansion
in words gives a real polynomial `R` with `Tr (e^{-βH} src) = R(z w) Tr e^{-βH}`, with coefficients `≥ 0`, `R(0) = 1` and without zeros outside of the
negative axis.  `coeff_bound` is the resulting inequality for its coefficients.
-/

open Matrix Finset NormedSpace Filter Topology
open scoped ComplexConjugate Kronecker ComplexOrder Matrix.Norms.Operator Nat

namespace NoChargedOrder

/-! ### Nilpotent sums -/

section Nil
variable {Λ : Type} [DecidableEq Λ] {n : Type} [Fintype n] [DecidableEq n]

theorem sum_pow_zero (a : Λ → Matrix n n ℂ) (h : ∀ x y, a x * a y = a y * a x) (h2 : ∀ x, a x * a x = 0) (f : Λ → ℂ) (s : Finset Λ) :
    ∀ k, s.card < k → (∑ x ∈ s, f x • a x) ^ k = 0 := by
  induction s using Finset.induction_on with
  | empty => intro k hk; rw [sum_empty, zero_pow (by simpa using hk.ne')]
  | insert x s hx ih =>
    intro k hk
    rw [card_insert_of_notMem hx] at hk
    have hc : Commute (f x • a x) (∑ y ∈ s, f y • a y) :=
      Commute.sum_right _ _ _ fun y _ => (Commute.smul_right (h x y) _).smul_left _
    rw [sum_insert hx, hc.add_pow]
    refine sum_eq_zero fun i hi => ?_
    rcases Nat.lt_or_ge i 2 with h1 | h1
    · rw [ih (k - i) (by omega), mul_zero, zero_mul]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [pow_add, sq, smul_mul_smul_comm, h2, smul_zero, zero_mul, zero_mul, zero_mul]

/-- `(∑_{x ∈ s} f_x a_x)^|s| = |s|! ∏ f_x a_x`, for a list of the sites. -/
theorem sum_pow_card (a : Λ → Matrix n n ℂ) (h : ∀ x y, a x * a y = a y * a x) (h2 : ∀ x, a x * a x = 0) (f : Λ → ℂ) :
    ∀ l : List Λ, l.Nodup → (∑ x ∈ l.toFinset, f x • a x) ^ l.length = ((l.length ! : ℂ) * (l.map f).prod) • (l.map a).prod := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro hl
    obtain ⟨hx, hl⟩ := List.nodup_cons.1 hl
    have hx' : x ∉ l.toFinset := by simpa using hx
    have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hl
    have hc : Commute (f x • a x) (∑ y ∈ l.toFinset, f y • a y) :=
      Commute.sum_right _ _ _ fun y _ => (Commute.smul_right (h x y) _).smul_left _
    rw [List.toFinset_cons, sum_insert hx', hc.add_pow, List.length_cons]
    rw [sum_eq_single 1]
    · rw [Nat.choose_one_right, pow_one, Nat.add_sub_cancel, ih hl, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        smul_mul_smul_comm, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.factorial_succ]
      congr 1; push_cast; ring
    · intro i hi h1
      rcases Nat.lt_or_ge i 2 with h3 | h3
      · have : i = 0 := by omega
        subst this
        rw [sum_pow_zero a h h2 f l.toFinset (l.length + 1 - 0) (by omega), mul_zero, zero_mul]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h3
        rw [pow_add, sq, smul_mul_smul_comm, h2, smul_zero, zero_mul, zero_mul, zero_mul]
    · intro h1; simp at h1

theorem exp_eq_sum (X : Matrix n n ℂ) (K : ℕ) (h : X ^ K = 0) : exp X = ∑ k ∈ range K, ((k ! : ℂ)⁻¹) • X ^ k := by
  refine (exp_series_hasSum_exp' (𝕂 := ℂ) X).unique (hasSum_sum_of_ne_finset_zero fun k hk => ?_)
  rw [mem_range, not_lt] at hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, h, zero_mul, smul_zero]

end Nil

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-- `∑ f_x b_x`, real weights. -/
def An (f : Λ → ℝ) : Matrix (Conf Λ) (Conf Λ) ℂ := ann cE fun x => (f x : ℂ)
/-- `∑ f_x b*_x`, real weights. -/
def Cr (f : Λ → ℝ) : Matrix (Conf Λ) (Conf Λ) ℂ := cre dE fun x => (f x : ℂ)

theorem An_pow_zero (f : Λ → ℝ) (s : Finset Λ) (hs : ∀ x ∉ s, f x = 0) (k : ℕ) (hk : s.card < k) : An f ^ k = 0 := by
  have : An f = ∑ x ∈ s, (f x : ℂ) • pa cE x := by
    rw [An, ann, lin_apply]
    exact (sum_subset (subset_univ s) fun x _ hx => by rw [hs x hx]; simp).symm
  rw [this]
  exact sum_pow_zero _ (pa_comm car) (pa_sq car) _ s k hk

theorem Cr_pow_zero (f : Λ → ℝ) (s : Finset Λ) (hs : ∀ x ∉ s, f x = 0) (k : ℕ) (hk : s.card < k) : Cr f ^ k = 0 := by
  have : Cr f = ∑ x ∈ s, (f x : ℂ) • pc dE x := by
    rw [Cr, cre, lin_apply]
    exact (sum_subset (subset_univ s) fun x _ hx => by rw [hs x hx]; simp).symm
  rw [this]
  exact sum_pow_zero _ (pc_comm car) (pc_sq car) _ s k hk

/-- The four sources. -/
noncomputable def src (f g f' g' : Λ → ℝ) (z w : ℂ) : Matrix (Conf Λ) (Conf Λ) ℂ :=
  exp (w • Cr f) * exp (z • An g) * exp (w • Cr f') * exp (z • An g')

theorem smul_An (f : Λ → ℝ) (z : ℂ) : z • An f = ann cE fun x => z * f x := by
  rw [An, ann, ann, ← map_smul]; rfl

theorem smul_Cr (f : Λ → ℝ) (z : ℂ) : z • Cr f = cre dE fun x => z * f x := by
  rw [Cr, cre, cre, ← map_smul]; rfl

/-- The expansion of the sources. -/
theorem src_eq (f g f' g' : Λ → ℝ) (z w : ℂ) : src f g f' g' z w
    = ∑ i ∈ range (Fintype.card Λ + 2), ∑ j ∈ range (Fintype.card Λ + 2), ∑ i' ∈ range (Fintype.card Λ + 2), ∑ j' ∈ range (Fintype.card Λ + 2),
      ((i ! : ℂ)⁻¹ * (j ! : ℂ)⁻¹ * (i' ! : ℂ)⁻¹ * (j' ! : ℂ)⁻¹ * w ^ (i + i') * z ^ (j + j')) • (Cr f ^ i * An g ^ j * Cr f' ^ i' * An g' ^ j') := by
  have h1 : ∀ (f : Λ → ℝ) (z : ℂ), exp (z • An f) = ∑ k ∈ range (Fintype.card Λ + 2), ((k ! : ℂ)⁻¹ * z ^ k) • An f ^ k := fun f z => by
    rw [exp_eq_sum _ (Fintype.card Λ + 2) (by rw [smul_pow, An_pow_zero f univ (by simp) _ (by simp), smul_zero])]
    exact sum_congr rfl fun k _ => by rw [smul_pow, smul_smul]
  have h2 : ∀ (f : Λ → ℝ) (z : ℂ), exp (z • Cr f) = ∑ k ∈ range (Fintype.card Λ + 2), ((k ! : ℂ)⁻¹ * z ^ k) • Cr f ^ k := fun f z => by
    rw [exp_eq_sum _ (Fintype.card Λ + 2) (by rw [smul_pow, Cr_pow_zero f univ (by simp) _ (by simp), smul_zero])]
    exact sum_congr rfl fun k _ => by rw [smul_pow, smul_smul]
  rw [src, h1, h1, h2, h2, sum_mul_sum, sum_mul, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i' _ => sum_congr rfl fun j' _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm]
  congr 1
  rw [pow_add, pow_add]; ring

/-! ### Zeros -/

section Zeros
variable {A : Matrix Λ Λ ℂ} {U : Λ → ℝ} {J : Λ → Λ → ℝ} (h : Attractive A U J) (f g f' g' : Λ → ℝ)

/-- The property that is kept in limits. -/
def Ineq (f g f' g' : Λ → ℝ) (Y : Matrix (Conf Λ) (Conf Λ) ℂ) : Prop :=
  ∀ z z₁ w : ℂ, 0 < z.re → 0 < w.re →
    ‖trace (Y * src f g f' g' z₁ w)‖ ≤ (1 + ‖z₁ - z‖ / z.re) ^ (2 * Fintype.card Λ + 2) * ‖trace (Y * src f g f' g' z w)‖

theorem ineq_of_ne (Y : Matrix (Conf Λ) (Conf Λ) ℂ)
    (hY : ∀ z w : ℂ, 0 < z.re → 0 < w.re → trace (Y * src f g f' g' z w) ≠ 0) : Ineq f g f' g' Y := by
  intro z z₁ w hz hw
  let p : Polynomial ℂ := ∑ i ∈ range (Fintype.card Λ + 2), ∑ j ∈ range (Fintype.card Λ + 2), ∑ i' ∈ range (Fintype.card Λ + 2),
    ∑ j' ∈ range (Fintype.card Λ + 2), Polynomial.C ((i ! : ℂ)⁻¹ * (j ! : ℂ)⁻¹ * (i' ! : ℂ)⁻¹ * (j' ! : ℂ)⁻¹ * w ^ (i + i')
      * trace (Y * (Cr f ^ i * An g ^ j * Cr f' ^ i' * An g' ^ j'))) * Polynomial.X ^ (j + j')
  have hp : ∀ z, p.eval z = trace (Y * src f g f' g' z w) := by
    intro z
    rw [src_eq]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_sum, trace_sum,
      mul_smul_comm, trace_smul, smul_eq_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun i' _ => sum_congr rfl fun j' _ => ?_
    ring
  have hd : p.natDegree ≤ 2 * Fintype.card Λ + 2 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun i' _ => Polynomial.natDegree_sum_le_of_forall_le _ _ fun j' hj' => ?_
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    rw [mem_range] at hj hj'
    omega
  have := eval_le p _ hd (fun z hz => by rw [hp]; exact hY z w hz hw) z z₁ hz
  rwa [hp, hp] at this

theorem Ineq.lim {ι : Type} {F : Filter ι} [F.NeBot] {X : ι → Matrix (Conf Λ) (Conf Λ) ℂ} {Y : Matrix (Conf Λ) (Conf Λ) ℂ}
    (hX : ∀ᶠ i in F, Ineq f g f' g' (X i)) (hl : Tendsto X F (𝓝 Y)) : Ineq f g f' g' Y := by
  have tr : ∀ w, Tendsto (fun N => trace (X N * w)) F (𝓝 (trace (Y * w))) := fun w =>
    ((continuous_id.matrix_mul continuous_const).matrix_trace.tendsto Y).comp hl
  intro z z₁ w hz hw
  exact le_of_tendsto_of_tendsto (tr _).norm ((tr _).norm.const_mul _) (hX.mono fun i hi => hi z z₁ w hz hw)

include h in
theorem zf_slices (e t : ℝ) (he : 0 < e) (ht : 0 ≤ t) (N : ℕ) (T : Matrix (Conf Λ) (Conf Λ) ℂ) (hT : ZF cE dE T) :
    ZF cE dE (slice A U J e t ^ N * T) := by
  have one : ∀ T, ZF cE dE T → ZF cE dE (slice A U J e t * T) := by
    intro T hT
    rw [slice, mul_assoc]
    refine ZF.good car ?_ (good_kin car A h.herm t)
    induction allPairs Λ with
    | nil => simpa using hT
    | cons p l ih =>
      rw [List.map_cons, List.prod_cons, mul_assoc]
      exact ZF.gate car ih _ _ (fun _ => by simpa using he) (fun _ => by simpa using he) _ (mul_nonneg ht (cpl_nonneg h p)) _ _
  induction N with
  | zero => simpa using hT
  | succ N ih => rw [pow_succ', mul_assoc]; exact one _ ih

variable (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hf' : ∀ x, 0 ≤ f' x) (hg' : ∀ x, 0 ≤ g' x)
include hf hg hf' hg'

theorem zf_src (z w : ℂ) (hz : 0 < z.re) (hw : 0 < w.re) : ZF cE dE (src f g f' g' z w) := by
  have h1 : ∀ (f : Λ → ℝ) (z : ℂ), (∀ x, 0 ≤ f x) → 0 < z.re → Good cE dE (exp (z • An f)) := fun f z hf hz => by
    rw [smul_An]; exact good_ann car _ fun x => by simpa using mul_nonneg hz.le (hf x)
  have h2 : ∀ (f : Λ → ℝ) (z : ℂ), (∀ x, 0 ≤ f x) → 0 < z.re → Good cE dE (exp (z • Cr f)) := fun f z hf hz => by
    rw [smul_Cr]; exact good_cre car _ fun x => by simpa using mul_nonneg hz.le (hf x)
  have h3 := ZF.good car (ZF.one car) (((h2 f w hf hw).mul (h1 g z hg hz)).mul (h2 f' w hf' hw) |>.mul (h1 g' z hg' hz))
  rwa [mul_one] at h3

include h in
theorem ineq_rho (β : ℝ) (hβ : 0 < β) : Ineq f g f' g' (rho β A U J) := by
  refine Ineq.lim f g f' g' (Eventually.of_forall fun N => ?_) (rho_limit β hβ A U J)
  set t := β / ((N : ℝ) + 1)
  have ht : 0 ≤ t := by positivity
  have hc : Continuous fun e : ℝ => exp (cre (dE : Λ → _) fun _ => (e : ℂ)) * exp (ann (cE : Λ → _) fun _ => (e : ℂ)) * slice A U J e t ^ (N + 1) := by
    have c1 : Continuous fun e : ℝ => exp (cre (dE : Λ → _) fun _ => (e : ℂ)) :=
      exp_continuous.comp ((lin (pc (dE : Λ → _))).continuous_of_finiteDimensional.comp (continuous_pi fun _ => Complex.continuous_ofReal))
    have c2 : Continuous fun e : ℝ => exp (ann (cE : Λ → _) fun _ => (e : ℂ)) :=
      exp_continuous.comp ((lin (pa (cE : Λ → _))).continuous_of_finiteDimensional.comp (continuous_pi fun _ => Complex.continuous_ofReal))
    refine (c1.mul c2).mul (Continuous.pow (continuous_const.mul (continuous_list_prod _ fun p _ => ?_)) _)
    exact (c1.mul continuous_const).mul c2
  have hl := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h0 : exp (cre (dE : Λ → _) fun _ => ((0 : ℝ) : ℂ)) * exp (ann (cE : Λ → _) fun _ => ((0 : ℝ) : ℂ)) = 1 := by
    simp [cre, ann, lin_apply]
  rw [h0, one_mul] at hl
  refine Ineq.lim f g f' g' (eventually_nhdsWithin_of_forall fun e he => ineq_of_ne f g f' g' _ fun z w hz hw => ?_) hl
  have he : 0 < e := he
  rw [mul_assoc]
  exact zf_slices h e t he ht (N + 1) _ (zf_src f g f' g' hf hg hf' hg' z w hz hw) _
    (strict_src car _ _ (fun _ => by simpa using he) (fun _ => by simpa using he))

end Zeros

end NoChargedOrder
