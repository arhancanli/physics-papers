import Mathlib
import BoseConvex.Stable

/-! The step operator `T ε`: a product of operators `1 + c z_x ∂_y` which preserve stability, equal to `1 - ε H + O(ε ^ 2)` on every
`N`-particle sector. The derivative at `ε = 0` is computed coefficient by coefficient. -/

open MvPolynomial Filter Topology

namespace BoseConvex

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma prod_apply_mem {M : Type*} [AddCommMonoid M] [Module ℝ M] (P : M → Prop) (l : List (Module.End ℝ M))
    (h : ∀ A ∈ l, ∀ f, P f → P (A f)) (f : M) (hf : P f) : P (l.prod f) := by
  induction l with
  | nil => simpa using hf
  | cons A l ih =>
    rw [List.prod_cons, Module.End.mul_apply]
    exact h A (by simp) _ (ih fun B hB => h B (by simp [hB]))

variable (t : V → V → ℝ) (μ U : V → ℝ)

/-- The hopping amplitude without the diagonal. -/
def tt (p : V × V) : ℝ := if p.1 = p.2 then 0 else t p.1 p.2

/-- The hopping part of the step. -/
noncomputable def hopPart (ε : ℝ) (l : List (V × V)) : Module.End ℝ (MvPolynomial V ℝ) :=
  (l.map fun p => G (ε * tt t p) p.1 p.2).prod

/-- The on-site part of the step on the site `x`. -/
noncomputable def numOp (ε : ℝ) (x : V) : Module.End ℝ (MvPolynomial V ℝ) :=
  G (-(ε * (μ x - U x / 2))) x x * (G (-√(ε * (U x / 2))) x x * G (√(ε * (U x / 2))) x x)

/-- The step operator. -/
noncomputable def T (ε : ℝ) : Module.End ℝ (MvPolynomial V ℝ) :=
  ((Finset.univ : Finset V).toList.map (numOp μ U ε)).prod * hopPart t ε (Finset.univ : Finset (V × V)).toList

/-- The step size is small for polynomials of degree at most `m`. -/
def Small (m : ℕ) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ x, |ε * (μ x - U x / 2)| * m < 1 ∧ √(ε * (U x / 2)) * m < 1

lemma small_eventually (m : ℕ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small μ U m ε := by
  refine (eventually_mem_nhdsWithin).and (eventually_all.mpr fun x => ?_)
  refine Filter.Eventually.filter_mono nhdsWithin_le_nhds (Filter.Eventually.and ?_ ?_)
  · have h : ContinuousAt (fun ε : ℝ => |ε * (μ x - U x / 2)| * m) 0 := by fun_prop
    exact h.eventually_lt continuousAt_const (by simp)
  · have h : ContinuousAt (fun ε : ℝ => √(ε * (U x / 2)) * m) 0 := by fun_prop
    exact h.eventually_lt continuousAt_const (by simp)

lemma G_num_stable {m : ℕ} {f : MvPolynomial V ℝ} (hf : Stable f ∧ DegLe m f) (e : ℝ) (he : |e| * m < 1) (x : V) :
    Stable (G (-e) x x f) ∧ DegLe m (G (-e) x x f) := by
  refine ⟨?_, hf.2.G _ _ _⟩
  rcases le_total 0 e with h | h
  · exact hf.1.G_num m hf.2 e h (by rwa [abs_of_nonneg h] at he) x
  · exact hf.1.G_nonneg _ (by linarith) x x

lemma G_num_pos {m N : ℕ} (hN : N ≤ m) {f : MvPolynomial V ℝ} (hf : Pos N f) (e : ℝ) (he : |e| * m < 1) (x : V) :
    Pos N (G (-e) x x f) := by
  rcases le_total 0 e with h | h
  · refine hf.G_num e h (lt_of_le_of_lt ?_ he) x
    rw [abs_of_nonneg h]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hN) h
  · exact hf.G_nonneg _ (by linarith) x x

variable {t μ U} (ht : ∀ x y, 0 ≤ t x y)

include ht in
lemma tt_nonneg (p : V × V) : 0 ≤ tt t p := by
  unfold tt
  split_ifs
  · exact le_rfl
  · exact ht _ _

include ht in
lemma T_stable {m : ℕ} {ε : ℝ} (hε : Small μ U m ε) (f : MvPolynomial V ℝ) (hf : Stable f ∧ DegLe m f) :
    Stable (T t μ U ε f) ∧ DegLe m (T t μ U ε f) := by
  rw [T, Module.End.mul_apply]
  refine prod_apply_mem (fun f => Stable f ∧ DegLe m f) _ ?_ _ (prod_apply_mem (fun f => Stable f ∧ DegLe m f) _ ?_ _ hf)
  · intro A hA g hg
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hA
    simp only [numOp, Module.End.mul_apply]
    refine G_num_stable (G_num_stable ⟨hg.1.G_nonneg _ (Real.sqrt_nonneg _) _ _, hg.2.G _ _ _⟩ _ ?_ x) _ (hε.2 x).1 x
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (hε.2 x).2
  · intro A hA g hg
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hA
    exact ⟨hg.1.G_nonneg _ (mul_nonneg hε.1.le (tt_nonneg ht p)) _ _, hg.2.G _ _ _⟩

include ht in
lemma T_pos {m N : ℕ} (hN : N ≤ m) {ε : ℝ} (hε : Small μ U m ε) (f : MvPolynomial V ℝ) (hf : Pos N f) :
    Pos N (T t μ U ε f) := by
  rw [T, Module.End.mul_apply]
  refine prod_apply_mem (Pos N) _ ?_ _ (prod_apply_mem (Pos N) _ ?_ _ hf)
  · intro A hA g hg
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hA
    simp only [numOp, Module.End.mul_apply]
    refine G_num_pos hN (G_num_pos hN (hg.G_nonneg _ (Real.sqrt_nonneg _) _ _) _ ?_ x) _ (hε.2 x).1 x
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (hε.2 x).2
  · intro A hA g hg
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hA
    exact hg.G_nonneg _ (mul_nonneg hε.1.le (tt_nonneg ht p)) _ _

/-! ### Derivative at `ε = 0` -/

lemma hopPart_zero (l : List (V × V)) : hopPart t 0 l = 1 := by
  have h : ∀ p : V × V, G (0 * tt t p) p.1 p.2 = (1 : Module.End ℝ (MvPolynomial V ℝ)) := by
    intro p
    refine LinearMap.ext fun f => ?_
    rw [G_apply]
    simp
  simp only [hopPart, h]
  simp

lemma hopPart_deriv (l : List (V × V)) (f : MvPolynomial V ℝ) : ∀ n : V →₀ ℕ,
    HasDerivAt (fun ε : ℝ => cf n (hopPart t ε l f)) ((l.map fun p => tt t p * hopCoeff p.1 p.2 f n).sum) 0 := by
  induction l with
  | nil =>
    intro n
    simpa [hopPart] using hasDerivAt_const (0 : ℝ) (cf n f)
  | cons p l ih =>
    intro n
    have h1 : ∀ ε : ℝ, cf n (hopPart t ε (p :: l) f)
        = cf n (hopPart t ε l f) + ε * tt t p * hopCoeff p.1 p.2 (hopPart t ε l f) n := by
      intro ε
      have : hopPart t ε (p :: l) f = G (ε * tt t p) p.1 p.2 (hopPart t ε l f) := by
        simp [hopPart]
      rw [this, coeff_G]
    have h2 : ∃ d, HasDerivAt (fun ε : ℝ => hopCoeff p.1 p.2 (hopPart t ε l f) n) d 0 := by
      unfold hopCoeff
      by_cases h : n p.1 = 0
      · simp only [h, if_true]
        exact ⟨_, hasDerivAt_const _ _⟩
      · simp only [h, if_false]
        exact ⟨_, (ih (back p.1 p.2 n)).mul_const _⟩
    obtain ⟨d, hd⟩ := h2
    have h3 := (ih n).add (((hasDerivAt_id (0 : ℝ)).mul_const (tt t p)).mul hd)
    have h4 : (fun ε : ℝ => cf n (hopPart t ε (p :: l) f))
        = (fun ε : ℝ => cf n (hopPart t ε l f)) + (fun ε : ℝ => id ε * tt t p) * fun ε => hopCoeff p.1 p.2 (hopPart t ε l f) n := by
      funext ε
      simp [h1]
    rw [h4]
    convert h3 using 1
    simp [hopPart_zero, add_comm]

/-- The eigenvalue of the on-site part of the step at the configuration `n`. -/
noncomputable def numVal (μ U : V → ℝ) (n : V →₀ ℕ) (ε : ℝ) : ℝ :=
  ∏ x, (1 - ε * ((μ x - U x / 2) * n x)) * (1 - ε * (U x / 2 * (n x : ℝ) ^ 2))

lemma coeff_T (hU : ∀ x, 0 ≤ U x) (ε : ℝ) (hε : 0 ≤ ε) (f : MvPolynomial V ℝ) (n : V →₀ ℕ) :
    cf n (T t μ U ε f) = numVal μ U n ε * cf n (hopPart t ε (Finset.univ : Finset (V × V)).toList f) := by
  rw [T, Module.End.mul_apply]
  generalize hopPart t ε (Finset.univ : Finset (V × V)).toList f = g
  rw [numVal, ← Finset.prod_map_toList]
  induction (Finset.univ : Finset V).toList with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, List.map_cons, List.prod_cons, mul_assoc, ← ih]
    simp only [numOp, Module.End.mul_apply, coeff_G_diag]
    have h := Real.mul_self_sqrt (mul_nonneg hε (div_nonneg (hU x) zero_le_two))
    generalize √(ε * (U x / 2)) = s at h
    generalize cf n ((List.map (numOp μ U ε) l).prod g) = c
    linear_combination (-(1 - ε * ((μ x - U x / 2) * n x)) * (n x : ℝ) ^ 2 * c) * h

lemma numVal_zero (n : V →₀ ℕ) : numVal μ U n 0 = 1 := by simp [numVal]

lemma numVal_deriv (n : V →₀ ℕ) :
    HasDerivAt (numVal μ U n) (-∑ x, (μ x * n x + U x * n x * (n x - 1) / 2)) 0 := by
  have h1 : ∀ x ∈ (Finset.univ : Finset V), HasDerivAt
      (fun ε : ℝ => (1 - ε * ((μ x - U x / 2) * n x)) * (1 - ε * (U x / 2 * (n x : ℝ) ^ 2)))
      (-(μ x * n x + U x * n x * (n x - 1) / 2)) 0 := by
    intro x _
    have a1 := ((hasDerivAt_id (0 : ℝ)).mul_const ((μ x - U x / 2) * n x)).const_sub 1
    have a2 := ((hasDerivAt_id (0 : ℝ)).mul_const (U x / 2 * (n x : ℝ) ^ 2)).const_sub 1
    refine (a1.mul a2).congr_deriv ?_
    simp only [id, zero_mul, sub_zero]
    ring
  refine (HasDerivAt.fun_finset_prod h1).congr_deriv ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

/-- The derivative of the step at `ε = 0`: minus the Hamiltonian in the basis of the monomials. -/
noncomputable def gen (t : V → V → ℝ) (μ U : V → ℝ) (f : MvPolynomial V ℝ) (n : V →₀ ℕ) : ℝ :=
  -(∑ x, (μ x * n x + U x * n x * (n x - 1) / 2)) * cf n f + ∑ p : V × V, tt t p * hopCoeff p.1 p.2 f n

lemma T_deriv (f : MvPolynomial V ℝ) (n : V →₀ ℕ) :
    HasDerivAt (fun ε => numVal μ U n ε * cf n (hopPart t ε (Finset.univ : Finset (V × V)).toList f)) (gen t μ U f n) 0 := by
  have h := (numVal_deriv (μ := μ) (U := U) n).mul (hopPart_deriv (t := t) (Finset.univ : Finset (V × V)).toList f n)
  convert h using 1
  rw [numVal_zero, hopPart_zero, gen, Finset.sum_map_toList]
  simp

lemma eventually_lt_of_deriv {g : ℝ → ℝ} {g' c : ℝ} (hg : HasDerivAt g g' 0) (h : g' < c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), g ε < g 0 + ε * c := by
  have h1 := hg.tendsto_slope_zero_right
  filter_upwards [h1.eventually_lt_const h, eventually_mem_nhdsWithin] with ε h2 h3
  have h3 : 0 < ε := h3
  rw [zero_add, smul_eq_mul, inv_mul_lt_iff₀ h3] at h2
  linarith

lemma eventually_gt_of_deriv {g : ℝ → ℝ} {g' c : ℝ} (hg : HasDerivAt g g' 0) (h : c < g') :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), g 0 + ε * c < g ε := by
  filter_upwards [eventually_lt_of_deriv hg.neg (neg_lt_neg h)] with ε h2
  simp only [Pi.neg_apply] at h2
  linarith

/-- Upper bound for one step: `gen f < -l f` at `n` gives `T ε f ≤ (1 - ε l) f` at `n` for small `ε`. -/
lemma T_lt (hU : ∀ x, 0 ≤ U x) (f : MvPolynomial V ℝ) (n : V →₀ ℕ) (l : ℝ) (h : gen t μ U f n < -(l * cf n f)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), cf n (T t μ U ε f) ≤ (1 - ε * l) * cf n f := by
  filter_upwards [eventually_lt_of_deriv (T_deriv f n) h, eventually_mem_nhdsWithin] with ε h2 h3
  rw [coeff_T hU ε (le_of_lt h3)]
  simp only [numVal_zero, hopPart_zero, Module.End.one_apply] at h2
  linarith

lemma T_gt (hU : ∀ x, 0 ≤ U x) (f : MvPolynomial V ℝ) (n : V →₀ ℕ) (l : ℝ) (h : -(l * cf n f) < gen t μ U f n) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 - ε * l) * cf n f ≤ cf n (T t μ U ε f) := by
  filter_upwards [eventually_gt_of_deriv (T_deriv f n) h, eventually_mem_nhdsWithin] with ε h2 h3
  rw [coeff_T hU ε (le_of_lt h3)]
  simp only [numVal_zero, hopPart_zero, Module.End.one_apply] at h2
  linarith

end BoseConvex
