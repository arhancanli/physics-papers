import Mathlib
import BoseConvex.OneVar

/-! Real polynomials in several variables without zeros in the product of upper half planes, and the operations `f + c z_x ∂_y f`. -/

open MvPolynomial

namespace BoseConvex

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The coefficient of `z ^ n`. -/
noncomputable def cf (n : V →₀ ℕ) (f : MvPolynomial V ℝ) : ℝ := f.coeff n

lemma cf_add (n : V →₀ ℕ) (f g : MvPolynomial V ℝ) : cf n (f + g) = cf n f + cf n g := by simp [cf]

lemma cf_sub (n : V →₀ ℕ) (f g : MvPolynomial V ℝ) : cf n (f - g) = cf n f - cf n g := by simp [cf]

lemma cf_smul (n : V →₀ ℕ) (c : ℝ) (f : MvPolynomial V ℝ) : cf n (c • f) = c • cf n f := by simp [cf]

lemma cf_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial V ℝ) (n : V →₀ ℕ) :
    cf n (∑ i ∈ s, f i) = ∑ i ∈ s, cf n (f i) := MvPolynomial.coeff_sum s f n

lemma cf_monomial (m n : V →₀ ℕ) (a : ℝ) : cf m (monomial n a : MvPolynomial V ℝ) = if n = m then a else 0 :=
  MvPolynomial.coeff_monomial m n a

lemma cf_one (m : V →₀ ℕ) : cf m (1 : MvPolynomial V ℝ) = if 0 = m then 1 else 0 := MvPolynomial.coeff_one m

lemma cf_X_mul' (n : V →₀ ℕ) (x : V) (f : MvPolynomial V ℝ) :
    cf n (X x * f) = if x ∈ n.support then cf (n - Finsupp.single x 1) f else 0 := MvPolynomial.coeff_X_mul' n x f

lemma cf_pderiv (y : V) (f : MvPolynomial V ℝ) (n : V →₀ ℕ) :
    cf n (pderiv y f) = cf (n + Finsupp.single y 1) f * (n y + 1) := MvPolynomial.coeff_pderiv f n

/-- No zero with all variables in the open upper half plane. -/
def Stable (f : MvPolynomial V ℝ) : Prop :=
  ∀ z : V → ℂ, (∀ x, 0 < (z x).im) → aeval z f ≠ 0

/-- All monomials have total degree at most `m`. -/
def DegLe (m : ℕ) (f : MvPolynomial V ℝ) : Prop :=
  ∀ n : V →₀ ℕ, m < ∑ x, n x → cf n f = 0

/-- The operator `f ↦ f + c z_x ∂_y f`. -/
noncomputable def G (c : ℝ) (x y : V) : Module.End ℝ (MvPolynomial V ℝ) :=
  LinearMap.id + c • ((LinearMap.mulLeft ℝ (X x)) ∘ₗ (pderiv y).toLinearMap)

lemma G_apply (c : ℝ) (x y : V) (f : MvPolynomial V ℝ) : G c x y f = f + c • (X x * pderiv y f) := by
  simp [G]

/-- All variables but `y` are fixed. -/
noncomputable def slice (z : V → ℂ) (y : V) (f : MvPolynomial V ℝ) : Polynomial ℂ :=
  aeval (fun v => if v = y then Polynomial.X else Polynomial.C (z v)) f

lemma slice_eval (z : V → ℂ) (y : V) (s : ℂ) (f : MvPolynomial V ℝ) :
    (slice z y f).eval s = aeval (Function.update z y s) f := by
  unfold slice
  induction f using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq, IsScalarTower.algebraMap_apply ℝ ℂ (Polynomial ℂ)]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, aeval_X, Polynomial.eval_mul, hp]
    congr 1
    by_cases h : v = y
    · subst h; simp
    · simp [h]

lemma slice_derivative (z : V → ℂ) (y : V) (f : MvPolynomial V ℝ) :
    (slice z y f).derivative = slice z y (pderiv y f) := by
  unfold slice
  induction f using MvPolynomial.induction_on with
  | C a => simp [IsScalarTower.algebraMap_apply ℝ ℂ (Polynomial ℂ)]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, aeval_X]
    by_cases h : v = y
    · subst h
      rw [pderiv_X_self]
      simp only [if_true, Polynomial.derivative_X, map_one]
      ring
    · rw [pderiv_X_of_ne h]
      simp only [if_neg h, Polynomial.derivative_C, map_zero]
      ring

lemma slice_natDegree (z : V → ℂ) (y : V) (f : MvPolynomial V ℝ) (m : ℕ) (hf : DegLe m f) :
    (slice z y f).natDegree ≤ m := by
  unfold slice
  rw [aeval_def, eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  have hdm : ∑ x, d x ≤ m := by
    by_contra hc
    exact (mem_support_iff.mp hd) (hf d (not_le.mp hc))
  rw [IsScalarTower.algebraMap_apply ℝ ℂ (Polynomial ℂ), Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) hdm
  by_cases h : x = y
  · simp [h]
  · rw [if_neg h, ← Polynomial.C_pow, Polynomial.natDegree_C]
    exact Nat.zero_le _

lemma slice_ne (z : V → ℂ) (y : V) (f : MvPolynomial V ℝ) (hf : Stable f) (hz : ∀ x, 0 < (z x).im) (s : ℂ)
    (hs : 0 < s.im) : (slice z y f).eval s ≠ 0 := by
  rw [slice_eval]
  refine hf _ fun x => ?_
  by_cases h : x = y
  · subst h; simpa using hs
  · simpa [h] using hz x

lemma aeval_G (z : V → ℂ) (c : ℝ) (x y : V) (f : MvPolynomial V ℝ) :
    aeval z (G c x y f) = (slice z y f).eval (z y) + (c : ℂ) * (z x * (slice z y f).derivative.eval (z y)) := by
  rw [G_apply, slice_derivative, slice_eval, slice_eval, Function.update_eq_self, map_add, map_smul, map_mul, aeval_X]
  simp

lemma Stable.G_nonneg {f : MvPolynomial V ℝ} (hf : Stable f) (c : ℝ) (hc : 0 ≤ c) (x y : V) : Stable (G c x y f) := by
  intro z hz
  rw [aeval_G]
  exact hop_ne_zero _ (fun s hs => slice_ne z y f hf hz s hs) _ _ (hz y) (hz x) c hc

lemma Stable.G_num {f : MvPolynomial V ℝ} (hf : Stable f) (m : ℕ) (hm : DegLe m f) (e : ℝ) (he : 0 ≤ e) (hem : e * m < 1)
    (x : V) : Stable (G (-e) x x f) := by
  intro z hz
  rw [aeval_G]
  have := num_ne_zero (slice z x f) (fun s hs => slice_ne z x f hf hz s hs) (z x) (hz x) e (by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ he) hem
    exact_mod_cast slice_natDegree z x f m hm)
  convert this using 1
  push_cast
  ring

/-! ### Coefficients -/

lemma coeff_G_diag (c : ℝ) (x : V) (f : MvPolynomial V ℝ) (n : V →₀ ℕ) :
    cf n (G c x x f) = (1 + c * n x) * cf n f := by
  rw [G_apply, cf_add, cf_smul, cf_X_mul', smul_eq_mul]
  split_ifs with h
  · have h1 : 1 ≤ n x := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)
    have h2 : n - Finsupp.single x 1 + Finsupp.single x 1 = n := by
      ext v
      by_cases hv : v = x
      · subst hv; simp; omega
      · simp [Finsupp.single_apply, Ne.symm hv]
    have h3 : (((n - Finsupp.single x 1 : V →₀ ℕ) x : ℕ) : ℝ) + 1 = n x := by
      simp [Nat.cast_sub h1]
    rw [cf_pderiv, h2, h3]
    ring
  · have : n x = 0 := by simpa using h
    simp [this]

/-- The configuration from which `n` arises by a hop from `y` to `x`. -/
noncomputable def back (x y : V) (n : V →₀ ℕ) : V →₀ ℕ := n - Finsupp.single x 1 + Finsupp.single y 1

/-- The coefficient of `z_x ∂_y f` at `n`. -/
noncomputable def hopCoeff (x y : V) (f : MvPolynomial V ℝ) (n : V →₀ ℕ) : ℝ :=
  if n x = 0 then 0 else cf (back x y n) f * (((n - Finsupp.single x 1 : V →₀ ℕ) y : ℕ) + 1)

lemma coeff_hop (x y : V) (f : MvPolynomial V ℝ) (n : V →₀ ℕ) :
    cf n (X x * pderiv y f) = hopCoeff x y f n := by
  rw [cf_X_mul', hopCoeff]
  by_cases h : n x = 0
  · simp [h]
  · rw [if_pos (Finsupp.mem_support_iff.mpr h), if_neg h, cf_pderiv, back]

lemma coeff_G (c : ℝ) (x y : V) (f : MvPolynomial V ℝ) (n : V →₀ ℕ) :
    cf n (G c x y f) = cf n f + c * hopCoeff x y f n := by
  rw [G_apply, cf_add, cf_smul, coeff_hop, smul_eq_mul]

lemma sum_back (x y : V) (n : V →₀ ℕ) (h : n x ≠ 0) : ∑ v, back x y n v = ∑ v, n v := by
  have h1 : (n - Finsupp.single x 1) + Finsupp.single x 1 = n := by
    ext v
    by_cases hv : v = x
    · subst hv; simp; omega
    · simp [Finsupp.single_apply, Ne.symm hv]
  have h2 : ∑ v, n v = ∑ v, (n - Finsupp.single x 1 : V →₀ ℕ) v + 1 := by
    conv_lhs => rw [← h1]
    simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    simp [Finsupp.single_apply]
  rw [h2]
  simp only [back, Finsupp.add_apply, Finset.sum_add_distrib]
  simp [Finsupp.single_apply]

lemma DegLe.G {m : ℕ} {f : MvPolynomial V ℝ} (hf : DegLe m f) (c : ℝ) (x y : V) : DegLe m (G c x y f) := by
  intro n hn
  rw [coeff_G, hf n hn, hopCoeff]
  split_ifs with h
  · simp
  · rw [hf _ (by rwa [sum_back x y n h])]
    simp

/-- The coefficients of total degree `N` are nonnegative. -/
def Pos (N : ℕ) (f : MvPolynomial V ℝ) : Prop := ∀ n : V →₀ ℕ, ∑ x, n x = N → 0 ≤ cf n f

lemma hopCoeff_nonneg {N : ℕ} {f : MvPolynomial V ℝ} (hf : Pos N f) (x y : V) (n : V →₀ ℕ) (hn : ∑ x, n x = N) :
    0 ≤ hopCoeff x y f n := by
  rw [hopCoeff]
  split_ifs with h
  · exact le_rfl
  · exact mul_nonneg (hf _ (by rw [sum_back x y n h, hn])) (by positivity)

lemma Pos.G_nonneg {N : ℕ} {f : MvPolynomial V ℝ} (hf : Pos N f) (c : ℝ) (hc : 0 ≤ c) (x y : V) : Pos N (G c x y f) := by
  intro n hn
  rw [coeff_G]
  exact add_nonneg (hf n hn) (mul_nonneg hc (hopCoeff_nonneg hf x y n hn))

lemma Pos.G_num {N : ℕ} {f : MvPolynomial V ℝ} (hf : Pos N f) (e : ℝ) (he : 0 ≤ e) (heN : e * N < 1) (x : V) :
    Pos N (G (-e) x x f) := by
  intro n hn
  rw [coeff_G_diag]
  refine mul_nonneg ?_ (hf n hn)
  have h1 : n x ≤ N := by
    rw [← hn]
    exact Finset.single_le_sum (f := fun x => n x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  have h2 : (n x : ℝ) ≤ N := by exact_mod_cast h1
  nlinarith [mul_le_mul_of_nonneg_left h2 he]

/-! ### The starting polynomial -/

/-- `(1 + ∑ x, z_x) ^ m`. -/
noncomputable def start (V : Type*) [Fintype V] (m : ℕ) : MvPolynomial V ℝ := (1 + ∑ x, X x) ^ m

lemma start_stable [Nonempty V] (m : ℕ) : Stable (start V m) := by
  intro z hz h
  have h1 : (1 + ∑ x, z x) ^ m = 0 := by simpa [start] using h
  have h2 : 1 + ∑ x, z x = 0 := by
    by_contra hc
    exact pow_ne_zero m hc h1
  have h3 := congrArg Complex.im h2
  simp only [Complex.add_im, Complex.one_im, Complex.im_sum, Complex.zero_im, zero_add] at h3
  exact (Finset.sum_pos (fun x _ => hz x) Finset.univ_nonempty).ne' h3

lemma coeff_start_succ (m : ℕ) (n : V →₀ ℕ) : cf n (start V (m + 1))
    = cf n (start V m) + ∑ x, if n x = 0 then 0 else cf (n - Finsupp.single x 1) (start V m) := by
  rw [start, pow_succ', add_mul, one_mul, cf_add, Finset.sum_mul, cf_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [cf_X_mul']
  by_cases h : n x = 0
  · simp [h]
  · rw [if_pos (Finsupp.mem_support_iff.mpr h), if_neg h]
    rfl

lemma start_coeff (m : ℕ) : ∀ n : V →₀ ℕ, 0 ≤ cf n (start V m) ∧ (∑ x, n x ≤ m → 0 < cf n (start V m)) ∧
    (m < ∑ x, n x → cf n (start V m) = 0) := by
  have hsub : ∀ (n : V →₀ ℕ) x, n x ≠ 0 → ∑ v, n v = ∑ v, (n - Finsupp.single x 1 : V →₀ ℕ) v + 1 := by
    intro n x h
    have := sum_back x x n h
    rw [← this]
    simp only [back, Finsupp.add_apply, Finset.sum_add_distrib]
    simp [Finsupp.single_apply]
  induction m with
  | zero =>
    intro n
    have h0 : start V 0 = 1 := by simp [start]
    rw [h0, cf_one]
    refine ⟨by split_ifs <;> simp, fun h => ?_, fun h => ?_⟩
    · have : n = 0 := by
        ext x
        have := Finset.single_le_sum (f := fun x => n x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      simp [this]
    · rw [if_neg]
      rintro rfl
      simp at h
  | succ m ih =>
    intro n
    rw [coeff_start_succ]
    have hterm : ∀ x ∈ Finset.univ, 0 ≤ if n x = 0 then 0 else cf (n - Finsupp.single x 1) (start V m) := by
      intro x _
      split_ifs
      · exact le_rfl
      · exact (ih _).1
    refine ⟨add_nonneg (ih n).1 (Finset.sum_nonneg hterm), fun h => ?_, fun h => ?_⟩
    · rcases Nat.lt_or_ge m (∑ x, n x) with hlt | hge
      · obtain ⟨x, hx⟩ : ∃ x, n x ≠ 0 := by
          by_contra hc
          push Not at hc
          simp [hc] at hlt
        refine add_pos_of_nonneg_of_pos (ih n).1 (Finset.sum_pos' hterm ⟨x, Finset.mem_univ x, ?_⟩)
        rw [if_neg hx]
        refine (ih _).2.1 ?_
        have := hsub n x hx
        omega
      · exact add_pos_of_pos_of_nonneg ((ih n).2.1 hge) (Finset.sum_nonneg hterm)
    · rw [(ih n).2.2 (by omega), zero_add]
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with hx
      · rfl
      · refine (ih _).2.2 ?_
        have := hsub n x hx
        omega

end BoseConvex
