import KagomeGap.Two
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! From (LT) to one overlap: the sum over the cut line (Proposition 6.4, step 1 of [HS]) and Lemma 4.1. -/

namespace KagomeGap
open Real

/-- **The sum over the line.** At most `m` steps in each of the `b` rows, depth at least `θ` times the distance to the
lower rim, to the upper rim or to the sides (`w`), and `log b <= κ θ w` (the overlap is wider than a logarithm). -/
theorem depth_sum {κ θ w : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) {N b m : ℕ} (hb : 1 ≤ b) (row : ℕ → ℕ) (dep : ℕ → ℝ)
    (fib : ∀ n, ((Finset.range N).filter fun i => row i = n).card ≤ m) (rl : ∀ i < N, row i < b)
    (dp : ∀ i < N, θ * min (min (row i : ℝ) ((b - 1 - row i : ℕ) : ℝ)) w ≤ dep i) (wide : log b ≤ κ * θ * w) :
    ∑ i ∈ Finset.range N, exp (-(κ * dep i)) ≤ m * (2 / (1 - exp (-(κ * θ))) + 1) := by
  set ρ := exp (-(κ * θ)) with hρ
  have ρ0 : 0 < ρ := exp_pos _
  have ρ1 : ρ < 1 := exp_lt_one_iff.2 (by have := mul_pos hκ hθ; linarith)
  have pw : ∀ n : ℕ, exp (-(κ * (θ * n))) = ρ ^ n := fun n => by rw [hρ, ← exp_nat_mul]; congr 1; ring
  set F : ℕ → ℝ := fun n => ρ ^ n + ρ ^ (b - 1 - n) + exp (-(κ * θ * w)) with hF
  have F0 : ∀ n, 0 ≤ F n := fun n => by positivity
  have one : ∀ i ∈ Finset.range N, exp (-(κ * dep i)) ≤ F (row i) := by
    intro i hi
    have h := dp i (Finset.mem_range.1 hi)
    have a : exp (-(κ * dep i)) ≤ exp (-(κ * (θ * min (min (row i : ℝ) ((b - 1 - row i : ℕ) : ℝ)) w))) := by
      gcongr
    refine a.trans ?_
    have p1 : 0 ≤ ρ ^ row i := by positivity
    have p2 : 0 ≤ ρ ^ (b - 1 - row i) := by positivity
    have p3 := (exp_pos (-(κ * θ * w))).le
    rcases min_choice (min (row i : ℝ) ((b - 1 - row i : ℕ) : ℝ)) w with e | e <;> rw [e]
    · rcases min_choice (row i : ℝ) ((b - 1 - row i : ℕ) : ℝ) with e' | e' <;> rw [e', pw] <;> simp only [hF] <;> linarith
    · rw [← mul_assoc]; simp only [hF]; linarith
  have geo : ∑ n ∈ Finset.range b, ρ ^ n ≤ 1 / (1 - ρ) := by
    rw [one_div, ← tsum_geometric_of_lt_one ρ0.le ρ1]
    exact (summable_geometric_of_lt_one ρ0.le ρ1).sum_le_tsum _ fun _ _ => by positivity
  have side : b * exp (-(κ * θ * w)) ≤ 1 := by
    have b0 : (0 : ℝ) < b := by exact_mod_cast hb
    calc b * exp (-(κ * θ * w)) ≤ b * exp (-log b) := by gcongr
      _ = 1 := by rw [exp_neg, exp_log b0, mul_inv_cancel₀ b0.ne']
  calc ∑ i ∈ Finset.range N, exp (-(κ * dep i)) ≤ ∑ i ∈ Finset.range N, F (row i) := Finset.sum_le_sum one
    _ = ∑ n ∈ Finset.range b, ∑ i ∈ Finset.range N with row i = n, F (row i) :=
        (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_range.2 (rl i (Finset.mem_range.1 hi))) _).symm
    _ ≤ ∑ n ∈ Finset.range b, m * F n := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [Finset.sum_congr rfl (g := fun _ => F n) fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const,
          nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast fib n) (F0 n)
    _ = m * (∑ n ∈ Finset.range b, ρ ^ n + ∑ n ∈ Finset.range b, ρ ^ (b - 1 - n) + b * exp (-(κ * θ * w))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
    _ ≤ m * (2 / (1 - ρ) + 1) := by
        rw [Finset.sum_range_reflect (fun n => ρ ^ n) b]
        have : 2 / (1 - ρ) = 1 / (1 - ρ) + 1 / (1 - ρ) := by ring
        gcongr; linarith

/-- the constant `C₀` of Lemma 4.1 -/
noncomputable def cst (A C κ θ : ℝ) (m : ℕ) : ℝ := exp (A + C * (m * (2 / (1 - exp (-(κ * θ))) + 1)))

/-- **The ratio of the two forms.** `Z i x = Z_x(k_1, .., k_i)`; the ratios `Z (i+1) x / Z i x`, `i >= 1`, are values at the place
`pl i`; `lt` is (LT), word for word the conclusion `LogRatios` of `plain_half_Z`. -/
theorem ratio_of_LT {P V₀ : Type*} [Zero V₀] (dep : P → ℝ) (val : P → Set ℝ) {A C κ θ w : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hκ : 0 < κ) (hθ : 0 < θ) (lt : ∀ p, ∀ a ∈ val p, ∀ b ∈ val p, |log a - log b| ≤ C * exp (-(κ * dep p)))
    {N b m : ℕ} (hb : 1 ≤ b) (Z : ℕ → V₀ → ℝ) (Z0 : ∀ i, Z i 0 = 0) (Zp : ∀ i x, x ≠ 0 → 0 < Z i x)
    (first : ∀ x x', x ≠ 0 → x' ≠ 0 → |log (Z 1 x / Z 0 x) - log (Z 1 x' / Z 0 x')| ≤ A)
    (pl : ℕ → P) (tie : ∀ i < N, 1 ≤ i → ∀ x, x ≠ 0 → Z (i + 1) x / Z i x ∈ val (pl i)) (row : ℕ → ℕ)
    (fib : ∀ n, ((Finset.range N).filter fun i => row i = n).card ≤ m) (rl : ∀ i < N, row i < b)
    (dp : ∀ i < N, θ * min (min (row i : ℝ) ((b - 1 - row i : ℕ) : ℝ)) w ≤ dep (pl i)) (wide : log b ≤ κ * θ * w) :
    ∃ k, 0 < k ∧ ∀ x, k / cst A C κ θ m * Z 0 x ≤ Z N x ∧ Z N x ≤ k * cst A C κ θ m * Z 0 x := by
  by_cases h : ∃ x : V₀, x ≠ 0
  swap
  · push Not at h
    exact ⟨1, one_pos, fun x => by rw [h x, Z0, Z0]; simp⟩
  obtain ⟨o, ho⟩ := h
  refine ⟨Z N o / Z 0 o, div_pos (Zp _ _ ho) (Zp _ _ ho), fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, Z0, Z0]; simp
  set S := A + C * (m * (2 / (1 - exp (-(κ * θ))) + 1)) with hS
  have tel : ∀ x, x ≠ 0 → log (Z N x / Z 0 x) = ∑ i ∈ Finset.range N, log (Z (i + 1) x / Z i x) := fun x hx => by
    rw [Finset.sum_congr rfl fun i _ => log_div (Zp (i + 1) x hx).ne' (Zp i x hx).ne',
      Finset.sum_range_sub (fun i => log (Z i x)), log_div (Zp N x hx).ne' (Zp 0 x hx).ne']
  have osc : |log (Z N x / Z 0 x) - log (Z N o / Z 0 o)| ≤ S := by
    rw [tel x hx, tel o ho, ← Finset.sum_sub_distrib]
    have t : ∀ i ∈ Finset.range N, |log (Z (i + 1) x / Z i x) - log (Z (i + 1) o / Z i o)| ≤
        (if i = 0 then A else 0) + C * exp (-(κ * dep (pl i))) := by
      intro i hi
      have hi := Finset.mem_range.1 hi
      rcases Nat.eq_zero_or_pos i with e | e
      · subst e
        have : 0 ≤ C * exp (-(κ * dep (pl 0))) := by positivity
        rw [if_pos rfl]; exact (first x o hx ho).trans (by linarith)
      · rw [if_neg e.ne', zero_add]; exact lt _ _ (tie i hi e x hx) _ (tie i hi e o ho)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum t).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hS]
    have a : ∑ i ∈ Finset.range N, (if i = 0 then A else 0) ≤ A := by
      rw [Finset.sum_ite_eq' (Finset.range N) 0 fun _ => A]; split_ifs <;> linarith
    have b := mul_le_mul_of_nonneg_left (depth_sum hκ hθ hb row (fun i => dep (pl i)) fib rl dp wide) hC
    exact add_le_add a b
  have px : 0 < Z N x / Z 0 x := div_pos (Zp _ _ hx) (Zp _ _ hx)
  have po : 0 < Z N o / Z 0 o := div_pos (Zp _ _ ho) (Zp _ _ ho)
  have z0 := Zp 0 x hx
  obtain ⟨o1, o2⟩ := abs_le.1 osc
  have up : Z N x / Z 0 x ≤ Z N o / Z 0 o * exp S := by
    rw [← exp_log px, ← exp_log po, ← exp_add]; exact exp_le_exp.2 (by linarith)
  have dn : Z N o / Z 0 o / exp S ≤ Z N x / Z 0 x := by
    rw [← exp_log px, ← exp_log po, ← exp_sub]; exact exp_le_exp.2 (by linarith)
  have cS : cst A C κ θ m = exp S := rfl
  rw [cS]
  exact ⟨(le_div_iff₀ z0).1 dn, (div_le_iff₀ z0).1 up⟩

/-- the projection onto `U` in the metric of the cut form maps `U'` into itself: this is the use of the product form -/
theorem comm_of_maps {V : Type*} [AddCommGroup V] [Module ℂ V] (q : V → ℝ) (U U' : Submodule ℂ V) (p : V → V)
    (mem : ∀ v, p v ∈ U) (best : ∀ v, ∀ u ∈ U, q (v - p v) ≤ q (v - u)) (inv : ∀ v ∈ U', p v ∈ U') :
    ∀ v ∈ U', ∀ u ∈ U, ∃ w ∈ U ⊓ U', q (v - w) ≤ q (v - u) :=
  fun v hv u hu => ⟨p v, ⟨mem v, inv v hv⟩, best v u hu⟩

/-- **Lemma 4.1 with (LT) as premise.** `V`: labels of `B` times the spins of `X \\ B` and `Y \\ B`, with the components `comp α v`
in the labels of `B`; `J` = the injective map `V_B ⊗ 1`; `U`, `U'` = the spaces that `J` carries to the ground states of `X`, `Y`. -/
theorem overlap_of_LT {P V₀ V W α : Type*} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Fintype α]
    (dep : P → ℝ) (val : P → Set ℝ) {A C κ θ w : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hκ : 0 < κ) (hθ : 0 < θ) (lt : ∀ p, ∀ a ∈ val p, ∀ b ∈ val p, |log a - log b| ≤ C * exp (-(κ * dep p)))
    {N b m : ℕ} (hb : 1 ≤ b) (Z : ℕ → V₀ → ℝ) (Z0 : ∀ i, Z i 0 = 0) (Zp : ∀ i x, x ≠ 0 → 0 < Z i x)
    (first : ∀ x x', x ≠ 0 → x' ≠ 0 → |log (Z 1 x / Z 0 x) - log (Z 1 x' / Z 0 x')| ≤ A)
    (pl : ℕ → P) (tie : ∀ i < N, 1 ≤ i → ∀ x, x ≠ 0 → Z (i + 1) x / Z i x ∈ val (pl i)) (row : ℕ → ℕ)
    (fib : ∀ n, ((Finset.range N).filter fun i => row i = n).card ≤ m) (rl : ∀ i < N, row i < b)
    (dp : ∀ i < N, θ * min (min (row i : ℝ) ((b - 1 - row i : ℕ) : ℝ)) w ≤ dep (pl i)) (wide : log b ≤ κ * θ * w)
    (J : V →ₗ[ℂ] W) (comp : α → V → V₀) (norm_J : ∀ v, ‖J v‖ ^ 2 = ∑ a, Z 0 (comp a v)) (U U' : Submodule ℂ V)
    [(U.map J).HasOrthogonalProjection] [(U'.map J).HasOrthogonalProjection]
    [((U ⊓ U').map J).HasOrthogonalProjection]
    (comm : ∀ v ∈ U', ∀ u ∈ U, ∃ w ∈ U ⊓ U', ∑ a, Z N (comp a (v - w)) ≤ ∑ a, Z N (comp a (v - u))) :
    ‖(U.map J).starProjection * (U'.map J).starProjection - ((U ⊓ U').map J).starProjection‖ ≤
      √(1 - 1 / cst A C κ θ m ^ 2) := by
  obtain ⟨k, k0, hk⟩ := ratio_of_LT dep val hA hC hκ hθ lt hb Z Z0 Zp first pl tie row fib rl dp wide
  have C1 : 1 ≤ cst A C κ θ m := by
    refine one_le_exp (add_nonneg hA (mul_nonneg hC ?_))
    have : exp (-(κ * θ)) < 1 := exp_lt_one_iff.2 (by have := mul_pos hκ hθ; linarith)
    have : 0 ≤ 2 / (1 - exp (-(κ * θ))) := div_nonneg zero_le_two (by linarith)
    positivity
  refine path_norm J (fun v => ∑ a, Z N (comp a v)) U U' C1 k0 (fun v => ?_) (fun v => ?_) comm
  · rw [norm_J, Finset.mul_sum]; exact Finset.sum_le_sum fun a _ => (hk _).1
  · rw [norm_J, Finset.mul_sum]; exact Finset.sum_le_sum fun a _ => (hk _).2

/-- the bound is below 1 and does not depend on the overlap -/
theorem overlap_lt_one (A C κ θ : ℝ) (m : ℕ) : √(1 - 1 / cst A C κ θ m ^ 2) < 1 := by
  have : 0 < cst A C κ θ m := exp_pos _
  rw [Real.sqrt_lt' one_pos]
  have : 0 < 1 / cst A C κ θ m ^ 2 := by positivity
  linarith

#print axioms overlap_of_LT
end KagomeGap
