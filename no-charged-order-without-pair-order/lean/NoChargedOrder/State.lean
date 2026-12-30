/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoChargedOrder.Gen

/-!
# Expectation values, and the inequality for the coefficients of the generating function

`avg` is the expectation in the equilibrium state.  Sums of words with coefficients `≥ 0` have expectations `≥ 0` (`NN.nonneg`).
`coeff_bound`: the coefficients `R_k` of the generating function satisfy `R_k ≤ binom(n,k) (R_1 / n)^k` if at most `n` pairs can be removed.
-/

open Matrix Finset NormedSpace Filter Topology
open scoped ComplexConjugate Kronecker ComplexOrder Matrix.Norms.Operator Nat

namespace NoChargedOrder

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-- What is used of a state with the (not normalised) density `ρ`: it is positive, not zero, positive under the exchange of the spins, it conserves the number
of up electrons, and the sources of pairs have no zeros.  The equilibrium states (`equilibrium_pairState`) and the ground states with fixed equal
numbers of electrons (file `Ground`) have these properties. -/
structure PairState (ρ : Matrix (Conf Λ) (Conf Λ) ℂ) : Prop where
  psd : ρ.PosSemidef
  ne : trace ρ ≠ 0
  mp : MP ρ
  cons : Commute Gn ρ
  zeros : ∀ f g f' g' : Λ → ℝ, (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → (∀ x, 0 ≤ f' x) → (∀ x, 0 ≤ g' x) → Ineq f g f' g' ρ

theorem equilibrium_pairState {A : Matrix Λ Λ ℂ} {U : Λ → ℝ} {J : Λ → Λ → ℝ} (h : Attractive A U J) {β : ℝ} (hβ : 0 < β) : PairState (rho β A U J) where
  psd := by
    set E := exp (-(((β / 2 : ℝ) : ℂ) • Ham A U J)) with hE
    have hEh : Eᴴ = E := by
      rw [hE, ← Matrix.exp_conjTranspose, conjTranspose_neg, conjTranspose_smul, Ham_herm h]; simp
    have e : rho β A U J = E * Eᴴ := by
      rw [hEh, hE, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), rho, ← neg_add, ← add_smul]
      congr 3; push_cast; ring
    rw [e]; exact posSemidef_self_mul_conjTranspose E
  ne := (trace_rho_pos h hβ).ne'
  mp := rho_mp h hβ
  cons := Gn_rho β A U J
  zeros f g f' g' hf hg hf' hg' := ineq_rho h f g f' g' hf hg hf' hg' β hβ

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem PairState.root {ρ : Matrix (Conf Λ) (Conf Λ) ℂ} (h : PairState ρ) : ∃ E, ρ = E * Eᴴ := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (nonneg_iff_posSemidef.2 h.psd)
  exact ⟨Bᴴ, by rw [conjTranspose_conjTranspose]; exact hB⟩

theorem trace_pos {ρ : Matrix (Conf Λ) (Conf Λ) ℂ} (h : PairState ρ) : 0 < trace ρ := lt_of_le_of_ne h.psd.trace_nonneg h.ne.symm

/-- **The expectation value** `⟨X⟩ = Tr (ρ X) / Tr ρ` in the state with the density `ρ`. -/
noncomputable def avg (ρ : Matrix (Conf Λ) (Conf Λ) ℂ) (X : Matrix (Conf Λ) (Conf Λ) ℂ) : ℂ :=
  trace (ρ * X) / trace (ρ)

/-- **The correlation of on-site pairs** `G(y,x) = ⟨b*_y b_x⟩` (a real number `≥ 0`, see `avg_pair`). -/
noncomputable def G (ρ : Matrix (Conf Λ) (Conf Λ) ℂ) (y x : Λ) : ℝ := (avg ρ ((b y)ᴴ * b x)).re

/-- Sums of words in the pair operators with coefficients `≥ 0`. -/
inductive NN : Matrix (Conf Λ) (Conf Λ) ℂ → Prop
  | zero : NN 0
  | word (l : Word Λ) : NN (w2 l)
  | add {X Y} : NN X → NN Y → NN (X + Y)
  | smul (r : ℝ) (hr : 0 ≤ r) {X} : NN X → NN ((r : ℂ) • X)

theorem NN.mul {X Y : Matrix (Conf Λ) (Conf Λ) ℂ} (hX : NN X) (hY : NN Y) : NN (X * Y) := by
  induction hX with
  | zero => rw [zero_mul]; exact .zero
  | word l =>
    induction hY with
    | zero => rw [mul_zero]; exact .zero
    | word l' => rw [w2, w2, ← List.prod_append, ← List.map_append]; exact .word _
    | add _ _ h1 h2 => rw [mul_add]; exact h1.add h2
    | smul r hr _ h1 => rw [mul_smul_comm]; exact h1.smul r hr
  | add _ _ h1 h2 => rw [add_mul]; exact h1.add h2
  | smul r hr _ h1 => rw [smul_mul_assoc]; exact h1.smul r hr

theorem NN.one : NN (1 : Matrix (Conf Λ) (Conf Λ) ℂ) := by simpa [w2] using NN.word (Λ := Λ) []

theorem NN.pow {X : Matrix (Conf Λ) (Conf Λ) ℂ} (hX : NN X) (k : ℕ) : NN (X ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact .one
  | succ k ih => rw [pow_succ]; exact ih.mul hX

theorem NN.sum {ι : Type} (s : Finset ι) (X : ι → Matrix (Conf Λ) (Conf Λ) ℂ) (h : ∀ i, NN (X i)) : NN (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero
  | insert i s hi ih => rw [sum_insert hi]; exact (h i).add ih

theorem NN.b (x : Λ) : NN (b x) := by have := NN.word [(x, false)]; simpa [w2, pa_cE] using this
theorem NN.bd (x : Λ) : NN (NoChargedOrder.b x)ᴴ := by have := NN.word [(x, true)]; simpa [w2, pc_dE] using this

theorem An_eq (f : Λ → ℝ) : An f = ∑ x, (f x : ℂ) • b x := rfl
theorem Cr_eq (f : Λ → ℝ) : Cr f = ∑ x, (f x : ℂ) • (b x)ᴴ := by
  rw [Cr, cre, lin_apply]; exact sum_congr rfl fun x _ => by rw [pc_dE]

theorem NN.An (f : Λ → ℝ) (hf : ∀ x, 0 ≤ f x) : NN (An f) := by rw [An_eq]; exact .sum _ _ fun x => (NN.b x).smul _ (hf x)
theorem NN.Cr (f : Λ → ℝ) (hf : ∀ x, 0 ≤ f x) : NN (Cr f) := by rw [Cr_eq]; exact .sum _ _ fun x => (NN.bd x).smul _ (hf x)

theorem An_zero : An (0 : Λ → ℝ) = 0 := by simp [An_eq]
theorem Cr_zero : Cr (0 : Λ → ℝ) = 0 := by simp [Cr_eq]

theorem Gn_An (f : Λ → ℝ) : Gn * An f = (2⁻¹ : ℂ) • (An f * Gn) := by
  simp only [An_eq, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, ← pa_cE, Gn_pa, smul_sum]
  exact sum_congr rfl fun x _ => smul_comm _ _ _

theorem Gn_Cr (f : Λ → ℝ) : Gn * Cr f = (2 : ℂ) • (Cr f * Gn) := by
  simp only [Cr_eq, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, ← pc_dE, Gn_pc, smul_sum]
  exact sum_congr rfl fun x _ => smul_comm _ _ _

theorem scale_mul {X Y : Matrix (Conf Λ) (Conf Λ) ℂ} {r s : ℂ} (hX : Gn * X = r • (X * Gn)) (hY : Gn * Y = s • (Y * Gn)) :
    Gn * (X * Y) = (r * s) • (X * Y * Gn) := by
  rw [← mul_assoc, hX, smul_mul_assoc, mul_assoc, hY, mul_smul_comm, smul_smul, mul_assoc]

theorem scale_pow {X : Matrix (Conf Λ) (Conf Λ) ℂ} {r : ℂ} (hX : Gn * X = r • (X * Gn)) (k : ℕ) : Gn * X ^ k = (r ^ k) • (X ^ k * Gn) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ]; exact scale_mul ih hX

/-- The product of powers of the four sources. -/
def four (f g f' g' : Λ → ℝ) (i j i' j' : ℕ) : Matrix (Conf Λ) (Conf Λ) ℂ := Cr f ^ i * An g ^ j * Cr f' ^ i' * An g' ^ j'

variable {ρ : Matrix (Conf Λ) (Conf Λ) ℂ} (h : PairState ρ)

theorem four_unbalanced (hc : Commute Gn ρ) (f g f' g' : Λ → ℝ) (i j i' j' : ℕ) (hij : i + i' ≠ j + j') : trace (ρ * four f g f' g' i j i' j') = 0 := by
  refine trace_scale hc _ ((2 : ℂ) ^ (i + i') * (2⁻¹ : ℂ) ^ (j + j')) (by positivity) (two_pow_ne _ _ hij) ?_
  have := scale_mul (scale_mul (scale_mul (scale_pow (Gn_Cr f) i) (scale_pow (Gn_An g) j)) (scale_pow (Gn_Cr f') i')) (scale_pow (Gn_An g') j')
  rw [four, this]
  congr 1
  rw [pow_add, pow_add]; ring

section
include h

theorem NN.trace_nonneg {X : Matrix (Conf Λ) (Conf Λ) ℂ} (hX : NN X) : 0 ≤ trace (ρ * X) := by
  induction hX with
  | zero => simp
  | word l =>
    by_cases hl : nc l = na l
    · rw [word_eq l hl]; exact (h.mp _ _ (w1_real l) (w1_real l)).1
    · rw [trace_unbalanced h.cons l hl]
  | add _ _ h1 h2 => rw [mul_add, trace_add]; exact add_nonneg h1 h2
  | smul r hr _ h1 => rw [mul_smul_comm, trace_smul, smul_eq_mul]; exact mul_nonneg (Complex.zero_le_real.2 hr) h1

theorem NN.nonneg {X : Matrix (Conf Λ) (Conf Λ) ℂ} (hX : NN X) : 0 ≤ avg ρ X := by
  have h1 := hX.trace_nonneg h
  have h2 := (trace_pos h)
  rw [Complex.le_def] at h1
  rw [Complex.lt_def] at h2
  simp only [Complex.zero_re, Complex.zero_im] at h1 h2
  have e1 : trace (ρ * X) = ((trace (ρ * X)).re : ℂ) := by apply Complex.ext <;> simp [← h1.2]
  have e2 : trace (ρ) = ((trace (ρ)).re : ℂ) := by apply Complex.ext <;> simp [← h2.2]
  rw [avg, e1, e2, ← Complex.ofReal_div]
  exact Complex.zero_le_real.2 (div_nonneg h1.1 h2.1.le)

theorem NN.re_nonneg {X : Matrix (Conf Λ) (Conf Λ) ℂ} (hX : NN X) : 0 ≤ (avg ρ X).re := by
  have := hX.nonneg h
  rw [Complex.le_def] at this
  simpa using this.1

theorem NN.ofReal {X : Matrix (Conf Λ) (Conf Λ) ℂ} (hX : NN X) : avg ρ X = ((avg ρ X).re : ℂ) := by
  have := hX.nonneg h
  rw [Complex.le_def] at this
  apply Complex.ext <;> simp [← this.2]

theorem avg_pair (y x : Λ) : avg ρ ((b y)ᴴ * b x) = (G ρ y x : ℂ) := ((NN.bd y).mul (NN.b x)).ofReal h

theorem G_nonneg (y x : Λ) : 0 ≤ G ρ y x := ((NN.bd y).mul (NN.b x)).re_nonneg h

theorem avg_one : avg ρ 1 = 1 := by
  rw [avg, mul_one, div_self h.ne]

end

theorem avg_add (X Y : Matrix (Conf Λ) (Conf Λ) ℂ) : avg ρ (X + Y) = avg ρ X + avg ρ Y := by
  rw [avg, avg, avg, mul_add, trace_add, add_div]

theorem avg_smul (r : ℂ) (X : Matrix (Conf Λ) (Conf Λ) ℂ) : avg ρ (r • X) = r * avg ρ X := by
  rw [avg, avg, mul_smul_comm, trace_smul, smul_eq_mul, mul_div_assoc]

theorem avg_sum {ι : Type} (s : Finset ι) (X : ι → Matrix (Conf Λ) (Conf Λ) ℂ) : avg ρ (∑ i ∈ s, X i) = ∑ i ∈ s, avg ρ (X i) := by
  simp only [avg, mul_sum, trace_sum, sum_div]

theorem avg_zero : avg ρ 0 = 0 := by simp [avg]

/-! ### The generating polynomial -/

/-- Expectation of `four`, divided by the factorials. -/
noncomputable def tm (ρ : Matrix (Conf Λ) (Conf Λ) ℂ) (f g f' g' : Λ → ℝ) (i j i' j' : ℕ) : ℝ :=
  (i ! : ℝ)⁻¹ * (j ! : ℝ)⁻¹ * (i' ! : ℝ)⁻¹ * (j' ! : ℝ)⁻¹ * (avg ρ (four f g f' g' i j i' j')).re

/-- The generating polynomial. -/
noncomputable def R (ρ : Matrix (Conf Λ) (Conf Λ) ℂ) (f g f' g' : Λ → ℝ) : Polynomial ℝ :=
  ∑ i ∈ range (Fintype.card Λ + 2), ∑ j ∈ range (Fintype.card Λ + 2), ∑ i' ∈ range (Fintype.card Λ + 2), ∑ j' ∈ range (Fintype.card Λ + 2),
    Polynomial.C (tm ρ f g f' g' i j i' j') * Polynomial.X ^ (j + j')

theorem tm_unbalanced (hc : Commute Gn ρ) (f g f' g' : Λ → ℝ) (i j i' j' : ℕ) (hij : i + i' ≠ j + j') : tm ρ f g f' g' i j i' j' = 0 := by
  rw [tm, avg, four_unbalanced hc f g f' g' i j i' j' hij]; simp

theorem R_coeff (f g f' g' : Λ → ℝ) (k : ℕ) : (R ρ f g f' g').coeff k
    = ∑ i ∈ range (Fintype.card Λ + 2), ∑ j ∈ range (Fintype.card Λ + 2), ∑ i' ∈ range (Fintype.card Λ + 2), ∑ j' ∈ range (Fintype.card Λ + 2),
      if j + j' = k then tm ρ f g f' g' i j i' j' else 0 := by
  simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  simp only [eq_comm]

theorem sum_two (m : ℕ) (F : ℕ → ℝ) (hF : ∀ i, 2 ≤ i → F i = 0) : ∑ i ∈ range (m + 2), F i = F 0 + F 1 := by
  rw [sum_range_succ', sum_range_succ', sum_eq_zero fun i _ => hF _ (by omega)]; ring

theorem sum_one (m : ℕ) (F : ℕ → ℝ) (hF : ∀ i, 1 ≤ i → F i = 0) : ∑ i ∈ range (m + 2), F i = F 0 := by
  rw [sum_two m F fun i hi => hF i (by omega), hF 1 le_rfl, add_zero]

section
include h

theorem R_zero (f g f' g' : Λ → ℝ) : (R ρ f g f' g').coeff 0 = 1 := by
  have key : ∀ i j i' j', (if j + j' = 0 then tm ρ f g f' g' i j i' j' else 0) ≠ 0 → i = 0 ∧ j = 0 ∧ i' = 0 ∧ j' = 0 := by
    intro i j i' j' h1
    split_ifs at h1 with h2
    · by_contra hc
      exact h1 (tm_unbalanced h.cons f g f' g' i j i' j' (by omega))
    · exact absurd rfl h1
  have z : ∀ i j i' j', (1 ≤ i ∨ 1 ≤ j ∨ 1 ≤ i' ∨ 1 ≤ j') → (if j + j' = 0 then tm ρ f g f' g' i j i' j' else 0) = 0 := by
    intro i j i' j' h1
    by_contra hc
    have := key i j i' j' hc
    omega
  rw [R_coeff, sum_one, sum_one, sum_one, sum_one]
  · simp [tm, four, avg_one h]
  · exact fun i hi => z _ _ _ _ (by omega)
  · exact fun i hi => sum_eq_zero fun j' _ => z _ _ _ _ (by omega)
  · exact fun i hi => sum_eq_zero fun i' _ => sum_eq_zero fun j' _ => z _ _ _ _ (by omega)
  · exact fun i hi => sum_eq_zero fun j _ => sum_eq_zero fun i' _ => sum_eq_zero fun j' _ => z _ _ _ _ (by omega)

omit h in
theorem R_one (hc : Commute Gn ρ) (f g f' g' : Λ → ℝ) : (R ρ f g f' g').coeff 1
    = (avg ρ (Cr f * An g)).re + (avg ρ (Cr f * An g')).re + (avg ρ (An g * Cr f')).re + (avg ρ (Cr f' * An g')).re := by
  have z : ∀ i j i' j', (2 ≤ i ∨ 2 ≤ j ∨ 2 ≤ i' ∨ 2 ≤ j') → (if j + j' = 1 then tm ρ f g f' g' i j i' j' else 0) = 0 := by
    intro i j i' j' h1
    split_ifs with h2
    · exact tm_unbalanced hc f g f' g' i j i' j' (by omega)
    · rfl
  rw [R_coeff, sum_two, sum_two, sum_two, sum_two, sum_two, sum_two, sum_two, sum_two, sum_two, sum_two, sum_two, sum_two, sum_two, sum_two, sum_two]
  · rw [tm_unbalanced hc f g f' g' 0 0 0 1 (by simp), tm_unbalanced hc f g f' g' 0 1 0 0 (by simp), tm_unbalanced hc f g f' g' 1 0 1 1 (by simp),
      tm_unbalanced hc f g f' g' 1 1 1 0 (by simp)]
    simp [tm, four]
    ring
  all_goals first
    | exact fun i hi => z _ _ _ _ (by omega)
    | exact fun i hi => sum_eq_zero fun j' _ => z _ _ _ _ (by omega)
    | exact fun i hi => sum_eq_zero fun i' _ => sum_eq_zero fun j' _ => z _ _ _ _ (by omega)
    | exact fun i hi => sum_eq_zero fun j _ => sum_eq_zero fun i' _ => sum_eq_zero fun j' _ => z _ _ _ _ (by omega)

variable (f g f' g' : Λ → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hf' : ∀ x, 0 ≤ f' x) (hg' : ∀ x, 0 ≤ g' x)
include hf hg hf' hg'

theorem four_NN (i j i' j' : ℕ) : NN (four f g f' g' i j i' j') :=
  ((((NN.Cr f hf).pow i).mul ((NN.An g hg).pow j)).mul ((NN.Cr f' hf').pow i')).mul ((NN.An g' hg').pow j')

theorem tm_nonneg (i j i' j' : ℕ) : 0 ≤ tm ρ f g f' g' i j i' j' := by
  have := (four_NN h f g f' g' hf hg hf' hg' i j i' j').re_nonneg h
  rw [tm]; positivity

theorem R_aeval (z w : ℂ) : Polynomial.aeval (z * w) (R ρ f g f' g') * trace (ρ) = trace (ρ * src f g f' g' z w) := by
  rw [src_eq]
  simp only [R, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, sum_mul, mul_sum, trace_sum, mul_smul_comm, trace_smul, smul_eq_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun i' _ => sum_congr rfl fun j' _ => ?_
  change _ = _ * trace (ρ * four f g f' g' i j i' j')
  have h0 := h.ne
  by_cases hij : i + i' = j + j'
  · have e := (four_NN h f g f' g' hf hg hf' hg' i j i' j').ofReal h
    have e2 : trace (ρ * four f g f' g' i j i' j') = avg ρ (four f g f' g' i j i' j') * trace (ρ) := by
      rw [avg, div_mul_cancel₀ _ h0]
    rw [e2, e, hij, tm, mul_pow]
    simp only [Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
    ring
  · rw [four_unbalanced h.cons f g f' g' i j i' j' hij, tm_unbalanced h.cons f g f' g' i j i' j' hij]; simp

theorem R_ne (s : ℂ) (hs : s ∈ Complex.slitPlane) : Polynomial.aeval s (R ρ f g f' g') ≠ 0 := by
  intro h0
  obtain ⟨r, hr, rfl⟩ := exists_sqrt s hs
  have h1 := h.zeros f g f' g' hf hg hf' hg' r 0 r hr hr
  rw [← R_aeval h f g f' g' hf hg hf' hg' r r, h0, zero_mul, norm_zero, mul_zero, ← R_aeval h f g f' g' hf hg hf' hg' 0 r, zero_mul] at h1
  have h2 : Polynomial.aeval (0 : ℂ) (R ρ f g f' g') = 1 := by
    rw [← map_zero (algebraMap ℝ ℂ), Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, ← Polynomial.coeff_zero_eq_eval_zero, R_zero h, map_one]
  rw [h2, one_mul] at h1
  exact h.ne (norm_le_zero_iff.1 h1)

/-- **The inequality for the coefficients.** -/
theorem coeff_bound (n : ℕ) (hn : ∀ i j i' j', n < j + j' → i + i' = j + j' → avg ρ (four f g f' g' i j i' j') = 0) (k : ℕ) :
    (R ρ f g f' g').coeff k ≤ n.choose k * ((R ρ f g f' g').coeff 1 / n) ^ k := by
  refine coeff_le n _ (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_) (R_zero h f g f' g') (R_ne h f g f' g' hf hg hf' hg') k
  rw [R_coeff]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun i' _ => sum_eq_zero fun j' _ => ?_
  split_ifs with hj
  · by_cases hij : i + i' = j + j'
    · rw [tm, hn i j i' j' (by omega) hij]; simp
    · exact tm_unbalanced h.cons f g f' g' i j i' j' hij
  · rfl

/-- One term is at most the coefficient. -/
theorem tm_le (i j i' j' : ℕ) (hi : i ≤ Fintype.card Λ) (hj : j ≤ Fintype.card Λ) (hi' : i' ≤ Fintype.card Λ) (hj' : j' ≤ Fintype.card Λ) :
    tm ρ f g f' g' i j i' j' ≤ (R ρ f g f' g').coeff (j + j') := by
  have p : ∀ a c a' c', 0 ≤ (if c + c' = j + j' then tm ρ f g f' g' a c a' c' else 0) := by
    intro a c a' c'; split_ifs
    · exact tm_nonneg h f g f' g' hf hg hf' hg' _ _ _ _
    · exact le_rfl
  have m : ∀ {a}, a ≤ Fintype.card Λ → a ∈ range (Fintype.card Λ + 2) := fun ha => mem_range.2 (by omega)
  rw [R_coeff]
  calc _ = if j + j' = j + j' then tm ρ f g f' g' i j i' j' else 0 := by rw [if_pos rfl]
    _ ≤ _ := single_le_sum (f := fun c' => if j + c' = j + j' then tm ρ f g f' g' i j i' c' else 0) (fun c' _ => p i j i' c') (m hj')
    _ ≤ _ := single_le_sum (f := fun a' => ∑ c' ∈ range (Fintype.card Λ + 2), if j + c' = j + j' then tm ρ f g f' g' i j a' c' else 0)
        (fun a' _ => sum_nonneg fun c' _ => p i j a' c') (m hi')
    _ ≤ _ := single_le_sum (f := fun c => ∑ a' ∈ range (Fintype.card Λ + 2), ∑ c' ∈ range (Fintype.card Λ + 2),
          if c + c' = j + j' then tm ρ f g f' g' i c a' c' else 0)
        (fun c _ => sum_nonneg fun a' _ => sum_nonneg fun c' _ => p i c a' c') (m hj)
    _ ≤ _ := single_le_sum (f := fun a => ∑ c ∈ range (Fintype.card Λ + 2), ∑ a' ∈ range (Fintype.card Λ + 2), ∑ c' ∈ range (Fintype.card Λ + 2),
          if c + c' = j + j' then tm ρ f g f' g' a c a' c' else 0)
        (fun a _ => sum_nonneg fun c _ => sum_nonneg fun a' _ => sum_nonneg fun c' _ => p a c a' c') (m hi)

end

end NoChargedOrder
