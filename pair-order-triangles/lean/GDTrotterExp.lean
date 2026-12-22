import Mathlib

/-!
# Continuous time, part 1: Lie-Trotter in a real Banach algebra

`chernoff`: if `f 0 = 1` and `f` has the derivative `X` at `0`, then `f (δ_N) ^ (a_N) → exp (s X)` whenever `δ_N → 0`,
`δ_N > 0` and `a_N δ_N → s`.  The Lie-Trotter formula and its first-order version are special cases.  The slices of the
time slicing are polynomials in `δ`; only their value and derivative at `δ = 0` matter.
-/

open Filter Topology

namespace GD

section Exp
variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸] [NormedAlgebra ℝ 𝔸]

omit [NormedAlgebra ℝ 𝔸] in
theorem norm_pow_sub_pow_le_mul (X Y : 𝔸) {c : ℝ} (hX : ‖X‖ ≤ c) (hY : ‖Y‖ ≤ c) (hc : 1 ≤ c) (a : ℕ) :
    ‖X ^ a - Y ^ a‖ ≤ a * c ^ a * ‖X - Y‖ := by
  induction a with
  | zero => simp
  | succ a ih =>
    have e : X ^ (a + 1) - Y ^ (a + 1) = X ^ a * (X - Y) + (X ^ a - Y ^ a) * Y := by
      rw [pow_succ, pow_succ]; noncomm_ring
    have h0 : 0 ≤ ‖X - Y‖ := norm_nonneg _
    have hc0 : 0 ≤ c := by linarith
    have h1 : ‖X ^ a‖ ≤ c ^ a := (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hX a)
    have h2 : c ^ a ≤ c ^ (a + 1) := pow_le_pow_right₀ hc (Nat.le_succ a)
    calc ‖X ^ (a + 1) - Y ^ (a + 1)‖ ≤ ‖X ^ a‖ * ‖X - Y‖ + ‖X ^ a - Y ^ a‖ * ‖Y‖ := by
          rw [e]; exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ c ^ (a + 1) * ‖X - Y‖ + a * c ^ a * ‖X - Y‖ * c := by
          refine add_le_add (mul_le_mul_of_nonneg_right (h1.trans h2) h0) ?_
          exact mul_le_mul ih hY (norm_nonneg _) (by positivity)
      _ = _ := by push_cast; ring

/-- A curve through `1` which is differentiable there is bounded by `exp (C |t|)` near `0`. -/
theorem exists_exp_bound {f : ℝ → 𝔸} {X : 𝔸} (h0 : f 0 = 1) (h : HasDerivAt f X 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ‖f t‖ ≤ Real.exp (C * |t|) := by
  obtain ⟨C, hC⟩ := h.isBigO_sub.bound
  refine ⟨max C 0, le_max_right _ _, hC.mono fun t ht => ?_⟩
  rw [h0, sub_zero, Real.norm_eq_abs] at ht
  have h1 : ‖f t‖ ≤ ‖f t - 1‖ + ‖(1 : 𝔸)‖ := by simpa using norm_add_le (f t - 1) 1
  rw [norm_one] at h1
  have h2 : C * |t| ≤ max C 0 * |t| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg t)
  linarith [Real.add_one_le_exp (max C 0 * |t|)]

variable [CompleteSpace 𝔸]

omit [NormOneClass 𝔸] in
theorem hasDerivAt_exp_smul_zero (X : 𝔸) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  simpa using h

/-- **Lie-Trotter for a differentiable curve.** -/
theorem chernoff {f : ℝ → 𝔸} {X : 𝔸} (h0 : f 0 = 1) (h : HasDerivAt f X 0) {δ : ℕ → ℝ} (hδ : ∀ N, 0 < δ N)
    (hδ0 : Tendsto δ atTop (𝓝 0)) {a : ℕ → ℕ} {s : ℝ} (ha : Tendsto (fun N => (a N : ℝ) * δ N) atTop (𝓝 s)) :
    Tendsto (fun N => f (δ N) ^ a N) atTop (𝓝 (NormedSpace.exp (s • X))) := by
  letI : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have hE := hasDerivAt_exp_smul_zero X
  have hE0 : (fun t : ℝ => NormedSpace.exp (t • X)) 0 = 1 := by simp
  obtain ⟨C, hC, h1⟩ := exists_exp_bound h0 h
  obtain ⟨C', hC', h2⟩ := exists_exp_bound hE0 hE
  set D := max C C'
  -- the difference is `o(t)`
  have hd := (h.sub hE).isLittleO
  have hlim : Tendsto (fun N => ‖f (δ N) - NormedSpace.exp (δ N • X)‖ / δ N) atTop (𝓝 0) := by
    have h3 := (hasDerivAt_iff_isLittleO.1 (h.sub hE)).norm_norm.tendsto_div_nhds_zero.comp hδ0
    refine h3.congr fun N => ?_
    simp only [Function.comp, Pi.sub_apply, h0, zero_smul, NormedSpace.exp_zero, sub_self, sub_zero, smul_zero,
      Real.norm_eq_abs, abs_of_pos (hδ N)]
  have hbd : ∀ᶠ N in atTop, ‖f (δ N) ^ a N - NormedSpace.exp ((a N * δ N) • X)‖
      ≤ (a N * δ N) * Real.exp (D * (a N * δ N)) * (‖f (δ N) - NormedSpace.exp (δ N • X)‖ / δ N) := by
    filter_upwards [hδ0.eventually h1, hδ0.eventually h2] with N e1 e2
    have hp := hδ N
    rw [abs_of_pos hp] at e1 e2
    have hD : ∀ c, c ≤ D → Real.exp (c * δ N) ≤ Real.exp (D * δ N) := fun c hc =>
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc hp.le)
    have e3 := norm_pow_sub_pow_le_mul (f (δ N)) (NormedSpace.exp (δ N • X)) (e1.trans (hD C (le_max_left _ _)))
      (e2.trans (hD C' (le_max_right _ _)))
      (Real.one_le_exp (mul_nonneg (hC.trans (le_max_left _ _)) hp.le)) (a N)
    have e4 : NormedSpace.exp (δ N • X) ^ a N = NormedSpace.exp ((a N * δ N) • X) := by
      rw [← NormedSpace.exp_nsmul, mul_smul, Nat.cast_smul_eq_nsmul]
    have e5 : Real.exp (D * δ N) ^ a N = Real.exp (D * (a N * δ N)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [e4, e5] at e3
    refine e3.trans (le_of_eq ?_)
    field_simp
  have hz : Tendsto (fun N => (a N * δ N) * Real.exp (D * (a N * δ N))
      * (‖f (δ N) - NormedSpace.exp (δ N • X)‖ / δ N)) atTop (𝓝 0) := by
    have h5 := (ha.mul ((Real.continuous_exp.tendsto _).comp (ha.const_mul D))).mul hlim
    simpa using h5
  have h6 : Tendsto (fun N => f (δ N) ^ a N - NormedSpace.exp ((a N * δ N) • X)) atTop (𝓝 0) :=
    squeeze_zero_norm' hbd hz
  have h7 : Tendsto (fun N => NormedSpace.exp ((a N * δ N) • X)) atTop (𝓝 (NormedSpace.exp (s • X))) :=
    ((NormedSpace.exp_continuous (𝔸 := 𝔸)).tendsto _).comp (ha.smul_const X)
  simpa using h6.add h7

theorem tendsto_inv_succ : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- **The Lie-Trotter product formula**, `(exp (A/(N+1)) exp (B/(N+1)))^(N+1) → exp (A + B)`. -/
theorem lie_trotter (A B : 𝔸) :
    Tendsto (fun N : ℕ => (NormedSpace.exp ((1 / ((N : ℝ) + 1)) • A) * NormedSpace.exp ((1 / ((N : ℝ) + 1)) • B)) ^ (N + 1))
      atTop (𝓝 (NormedSpace.exp (A + B))) := by
  have h := (hasDerivAt_exp_smul_zero A).fun_mul (hasDerivAt_exp_smul_zero B)
  have h1 := chernoff (𝔸 := 𝔸) (f := fun t : ℝ => NormedSpace.exp (t • A) * NormedSpace.exp (t • B)) (X := A + B)
    (by simp) (by simpa using h) (δ := fun N : ℕ => 1 / ((N : ℝ) + 1)) (fun N => by positivity) tendsto_inv_succ
    (a := fun N => N + 1) (s := 1) (by
      refine tendsto_const_nhds.congr fun N => ?_
      push_cast; field_simp)
  simpa using h1

/-- First-order version, `(exp (A/(N+1)) (1 + B/(N+1)))^(N+1) → exp (A + B)`. -/
theorem lie_trotter_first_order (A B : 𝔸) :
    Tendsto (fun N : ℕ => (NormedSpace.exp ((1 / ((N : ℝ) + 1)) • A) * (1 + (1 / ((N : ℝ) + 1)) • B)) ^ (N + 1))
      atTop (𝓝 (NormedSpace.exp (A + B))) := by
  have hB : HasDerivAt (fun t : ℝ => 1 + t • B) B 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const B).const_add 1
  have h := (hasDerivAt_exp_smul_zero A).fun_mul hB
  have h1 := chernoff (𝔸 := 𝔸) (f := fun t : ℝ => NormedSpace.exp (t • A) * (1 + t • B)) (X := A + B)
    (by simp) (by simpa using h) (δ := fun N : ℕ => 1 / ((N : ℝ) + 1)) (fun N => by positivity) tendsto_inv_succ
    (a := fun N => N + 1) (s := 1) (by
      refine tendsto_const_nhds.congr fun N => ?_
      push_cast; field_simp)
  simpa using h1

end Exp

/-! ## Ordered products of curves through `1` -/

section Curves
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- `f` passes through `1` at `0` with velocity `X`. -/
def Curve (f : ℝ → 𝔸) (X : 𝔸) : Prop := f 0 = 1 ∧ HasDerivAt f X 0

theorem Curve.mul {f g : ℝ → 𝔸} {X Y : 𝔸} (hf : Curve f X) (hg : Curve g Y) : Curve (fun t => f t * g t) (X + Y) := by
  refine ⟨by simp [hf.1, hg.1], ?_⟩
  have h := hf.2.fun_mul hg.2
  rw [hf.1, hg.1, mul_one, one_mul] at h
  exact h

theorem Curve.one : Curve (fun _ : ℝ => (1 : 𝔸)) 0 := ⟨rfl, hasDerivAt_const _ _⟩

theorem Curve.linear (X : 𝔸) : Curve (fun t : ℝ => 1 + t • X) X :=
  ⟨by simp, by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add 1⟩

theorem Curve.list {ι : Type*} (l : List ι) (f : ι → ℝ → 𝔸) (X : ι → 𝔸) (h : ∀ i, Curve (f i) (X i)) :
    Curve (fun t => (l.map fun i => f i t).prod) (l.map X).sum := by
  induction l with
  | nil => simpa using Curve.one
  | cons i l ih => simpa using (h i).mul ih

theorem Curve.tendsto {f : ℝ → 𝔸} {X : 𝔸} (h : Curve f X) : Tendsto f (𝓝 0) (𝓝 1) := by
  have := h.2.continuousAt.tendsto; rwa [h.1] at this

end Curves

/-! ## Products over intervals of slices -/

section Seg
variable {R : Type*} [Monoid R]

/-- `Q a * Q (a+1) * ... * Q (b-1)`. -/
def seg (Q : ℕ → R) (a b : ℕ) : R := ((List.range' a (b - a)).map Q).prod

theorem seg_mul (Q : ℕ → R) {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) : seg Q a c = seg Q a b * seg Q b c := by
  unfold seg
  rw [← List.prod_append, ← List.map_append]
  have : List.range' b (c - b) = List.range' (a + (b - a)) (c - b) := by congr 1; omega
  rw [this, List.range'_append_1]
  congr 3; omega

theorem seg_one (Q : ℕ → R) (a : ℕ) : seg Q a (a + 1) = Q a := by simp [seg]

theorem seg_const (Q : ℕ → R) (P : R) {a b : ℕ} (h : ∀ j, a ≤ j → j < b → Q j = P) : seg Q a b = P ^ (b - a) := by
  unfold seg
  rw [List.map_congr_left (g := fun _ => P)]
  · simp
  · intro j hj
    rw [List.mem_range'_1] at hj
    exact h j hj.1 (by omega)

/-- A product of `M` slices with four special ones. -/
theorem seg_four (Q : ℕ → R) (P : R) {q : Fin 4 → ℕ} (hq : StrictMono q) {M : ℕ} (hM : q 3 < M)
    (hQ : ∀ m, (∀ j, m ≠ q j) → Q m = P) :
    seg Q 0 M = P ^ q 0 * Q (q 0) * (P ^ (q 1 - (q 0 + 1)) * Q (q 1)) * (P ^ (q 2 - (q 1 + 1)) * Q (q 2))
      * (P ^ (q 3 - (q 2 + 1)) * Q (q 3)) * P ^ (M - (q 3 + 1)) := by
  have h01 : q 0 < q 1 := hq (by decide)
  have h12 : q 1 < q 2 := hq (by decide)
  have h23 : q 2 < q 3 := hq (by decide)
  rw [seg_mul Q (Nat.zero_le (q 0)) (by omega : q 0 ≤ M), seg_mul Q (Nat.le_succ (q 0)) (by omega : q 0 + 1 ≤ M),
    seg_mul Q (by omega : q 0 + 1 ≤ q 1) (by omega : q 1 ≤ M), seg_mul Q (Nat.le_succ (q 1)) (by omega : q 1 + 1 ≤ M),
    seg_mul Q (by omega : q 1 + 1 ≤ q 2) (by omega : q 2 ≤ M), seg_mul Q (Nat.le_succ (q 2)) (by omega : q 2 + 1 ≤ M),
    seg_mul Q (by omega : q 2 + 1 ≤ q 3) (by omega : q 3 ≤ M), seg_mul Q (Nat.le_succ (q 3)) (by omega : q 3 + 1 ≤ M)]
  simp only [Nat.succ_eq_add_one, seg_one]
  have hall : ∀ m, (∀ j, m ≠ q j) ↔ m ≠ q 0 ∧ m ≠ q 1 ∧ m ≠ q 2 ∧ m ≠ q 3 := fun m => by
    simp [Fin.forall_fin_succ]
  rw [seg_const Q P (a := 0) (b := q 0) fun j _ _ => hQ j ((hall j).2 (by omega)),
    seg_const Q P (a := q 0 + 1) (b := q 1) fun j _ _ => hQ j ((hall j).2 (by omega)),
    seg_const Q P (a := q 1 + 1) (b := q 2) fun j _ _ => hQ j ((hall j).2 (by omega)),
    seg_const Q P (a := q 2 + 1) (b := q 3) fun j _ _ => hQ j ((hall j).2 (by omega)),
    seg_const Q P (a := q 3 + 1) (b := M) fun j _ _ => hQ j ((hall j).2 (by omega))]
  simp only [Nat.sub_zero, mul_assoc]

end Seg

end GD
