/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Discrete
import ZeroConductivity.Scalar
import ZeroConductivity.Ham

/-!
# The bound for the correlation of two pairs in continuous time (Lemma 2.1 of the paper, with row sums)
-/

open Matrix Finset Filter Topology
open scoped Kronecker ComplexOrder Matrix.Norms.Operator

namespace ZeroConductivity

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-- The bound with a hopping that is larger by the factor `1 + 2δ`. -/
theorem pair_limit {U T κ β τ δ D : ℝ} {K : Λ → Λ → ℝ} {φ ψ : Λ → ℝ} (hT0 : 0 < T) (hκ : 0 ≤ κ) (hτ : 0 < τ) (hτβ : τ < β) (hδ : 0 < δ)
    (hU : (1 + √2) * (T * Real.exp κ * (1 + 2 * δ)) < U / 2) (hK : ∀ x, K x x = 0) (hK0 : ∀ x y, 0 ≤ K x y) (hKs : ∀ x y, K x y = K y x)
    (hT : ∀ x, ∑ y, K x y ≤ T) (hφ : ∀ x y, K x y ≠ 0 → φ y - φ x ≤ 1) (hψ : ∀ x y, K x y ≠ 0 → ψ y - ψ x ≤ 1)
    {x0 y0 : Λ} (hb : x0 ≠ y0) (B : Finset (Λ × Λ)) (hB : ∀ p ∈ B, p.1 ≠ p.2)
    (hD1 : ∀ p ∈ B, D ≤ (φ p.1 - φ x0) + (ψ p.2 - ψ y0)) (hD2 : ∀ p ∈ B, D ≤ (φ p.2 - φ x0) + (ψ p.1 - ψ y0)) :
    ∑ p ∈ B, ‖trace (NormedSpace.exp ((β - τ) • -HK K U) * prs cE p.1 p.2 * NormedSpace.exp (τ • -HK K U) * pr dE x0 y0)‖
      ≤ 4 * (1 + δ) ^ 2 * (trace (NormedSpace.exp (β • -HK K U))).re * (Real.exp (-(κ * D))
        * (Cw U (T * Real.exp κ * (1 + 2 * δ)) * gw (Dl U (T * Real.exp κ * (1 + 2 * δ))) β τ) ^ 2) := by
  have hβ : 0 < β := hτ.trans hτβ
  have hE := Real.exp_pos κ
  set w1 := T * Real.exp κ * (1 + δ) with hw1
  set w2 := T * Real.exp κ * (1 + 2 * δ) with hw2
  have w1pos : 0 < w1 := by positivity
  have w12 : w1 < w2 := by rw [hw1, hw2]; exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  obtain ⟨d0, _, r0, r1, _, _, hCw⟩ := Dl_facts (w1pos.trans w12) hU
  set d := Dl U w2 with hd
  set r := rr U w2 with hr
  have hUpos : 0 < U := by nlinarith [Real.sqrt_nonneg 2, w1pos.trans w12]
  -- the number of time steps
  set N : ℕ → ℕ := fun m => 2 ^ (m + 1 + 1) with hN
  have N4 : ∀ m, 4 ≤ N m := fun m => by
    have : 2 ^ 2 ≤ 2 ^ (m + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa [hN] using this
  have Npos : ∀ m, (0 : ℝ) < N m := fun m => by have := N4 m; exact_mod_cast (by omega : 0 < N m)
  have Ninf : Tendsto (fun m => (N m : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp ?_
    exact tendsto_atTop_mono (fun m => (Nat.lt_two_pow_self (n := m)).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))) tendsto_id
  set ε : ℕ → ℝ := fun m => β / N m with hεd
  have ε0 : ∀ m, 0 < ε m := fun m => div_pos hβ (Npos m)
  have εlim : Tendsto ε atTop (𝓝 0) := tendsto_const_nhds.div_atTop Ninf
  have εlim' : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨εlim, Eventually.of_forall ε0⟩
  have Nε : ∀ m, (N m : ℝ) * ε m = β := fun m => mul_div_cancel₀ _ (Npos m).ne'
  set θ := 1 - τ / β with hθ
  have θ0 : 0 ≤ θ := by rw [hθ, sub_nonneg, div_le_one hβ]; exact hτβ.le
  have θ1 : θ ≤ 1 := by rw [hθ]; have := div_pos hτ hβ; linarith
  set x : ℕ → ℝ := fun m => (N m : ℝ) - 2 with hx
  have x0' : ∀ m, 0 < x m := fun m => by have : (4 : ℝ) ≤ N m := by exact_mod_cast N4 m
                                         simp only [hx]; linarith
  have xinf : Tendsto x atTop atTop := tendsto_atTop_add_const_right _ (-2) Ninf
  set a : ℕ → ℕ := fun m => ⌊θ * x m⌋₊ with ha
  have ax : ∀ m, (a m : ℝ) ≤ x m := fun m => by
    refine (Nat.floor_le (mul_nonneg θ0 (x0' m).le)).trans ?_
    nlinarith [x0' m]
  have aN : ∀ m, a m + 2 ≤ N m := fun m => by
    have := ax m
    simp only [hx] at this
    have h3 : ((a m + 2 : ℕ) : ℝ) ≤ N m := by push_cast; linarith
    exact_mod_cast h3
  set b : ℕ → ℕ := fun m => N m - 2 - a m with hbd
  have abN : ∀ m, N m = a m + b m + 2 := fun m => by have := aN m; simp only [hbd]; omega
  have alim : Tendsto (fun m => (a m : ℝ) * ε m) atTop (𝓝 (β - τ)) := by
    have h1 : Tendsto (fun m => (a m : ℝ) / x m) atTop (𝓝 θ) := (tendsto_nat_floor_mul_div_atTop θ0).comp xinf
    have h2 : Tendsto (fun m => x m * ε m) atTop (𝓝 β) := by
      have : (fun m => x m * ε m) = fun m => β - 2 * ε m := by funext m; simp only [hx]; linarith [Nε m]
      rw [this]; simpa using (tendsto_const_nhds (x := β)).sub (εlim.const_mul 2)
    have h3 := h1.mul h2
    have h4 : θ * β = β - τ := by rw [hθ]; field_simp
    rw [h4] at h3
    refine h3.congr fun m => ?_
    have := (x0' m).ne'
    field_simp
  have blim : Tendsto (fun m => (b m : ℝ) * ε m) atTop (𝓝 τ) := by
    have h1 : (fun m => (b m : ℝ) * ε m) = fun m => β - 2 * ε m - a m * ε m := by
      funext m
      have : (N m : ℝ) = a m + b m + 2 := by exact_mod_cast abN m
      have h2 := Nε m
      rw [this] at h2; linarith
    rw [h1]
    have := ((tendsto_const_nhds (x := β)).sub (εlim.const_mul 2)).sub alim
    simpa using this
  -- the matrices
  set M : ℕ → Matrix (Conf Λ) (Conf Λ) ℂ := fun m => Mst (Real.exp (-(U / 4) * ε m)) (ε m) K with hM
  set E : ℕ → Matrix (Conf Λ) (Conf Λ) ℂ := fun m => Edg (Real.exp (-(U / 4) * ε m)) with hEd
  have cM := Mst_curve K U
  have cE' := Edg_curve (Λ := Λ) U
  have Ma : Tendsto (fun m => M m ^ a m) atTop (𝓝 (NormedSpace.exp ((β - τ) • -HK K U))) := chernoff cM.1 cM.2 ε0 εlim alim
  have Mb : Tendsto (fun m => M m ^ b m) atTop (𝓝 (NormedSpace.exp (τ • -HK K U))) := chernoff cM.1 cM.2 ε0 εlim blim
  have MN : Tendsto (fun m => M m ^ N m) atTop (𝓝 (NormedSpace.exp (β • -HK K U))) :=
    chernoff cM.1 cM.2 ε0 εlim (by simp only [Nε]; exact tendsto_const_nhds)
  have E1 : Tendsto E atTop (𝓝 1) := by
    have h1 := (cE'.2.continuousAt.tendsto).comp εlim
    have h2 : (Edg (Real.exp (-(U / 4) * 0)) : Matrix (Conf Λ) (Conf Λ) ℂ) = 1 := cE'.1
    rw [h2] at h1; exact h1
  have trc : Continuous fun X : Matrix (Conf Λ) (Conf Λ) ℂ => trace X := continuous_id.matrix_trace
  have hL : Tendsto (fun m => ∑ p ∈ B, ‖trace (M m ^ a m * (E m * prs cE p.1 p.2 * E m) * M m ^ b m * (E m * pr dE x0 y0 * E m))‖) atTop
      (𝓝 (∑ p ∈ B, ‖trace (NormedSpace.exp ((β - τ) • -HK K U) * prs cE p.1 p.2 * NormedSpace.exp (τ • -HK K U) * pr dE x0 y0)‖)) := by
    refine tendsto_finset_sum _ fun p _ => ?_
    have h1 := ((Ma.mul ((E1.mul_const (prs cE p.1 p.2)).mul E1)).mul Mb).mul ((E1.mul_const (pr dE x0 y0)).mul E1)
    simp only [one_mul, mul_one] at h1
    exact ((trc.tendsto _).comp h1).norm
  -- the partition function
  set Zi := (trace (NormedSpace.exp (β • -HK K U))).re with hZi
  have Zpos : 0 < Zi := trace_exp_pos (by
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_neg, (HK_herm U hKs).eq]; simp)
  have hZ : Tendsto (fun m => Sm (m + 1) (M m)) atTop (𝓝 Zi) := by
    have h1 : ∀ m, Sm (m + 1) (M m) = (trace (M m ^ N m)).re := fun m => Sm_herm (m + 1) (Mst_herm _ _ hKs)
    simp only [h1]
    exact (Complex.continuous_re.tendsto _).comp ((trc.tendsto _).comp MN)
  have hcd : ∀ᶠ m in atTop, (Fintype.card (Conf Λ) : ℝ) ≤ (1 + δ) ^ N m * Sm (m + 1) (M m) := by
    have h1 : Tendsto (fun m => (1 + δ) ^ N m) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by linarith)).comp (tendsto_natCast_atTop_iff.1 Ninf)
    exact (h1.atTop_mul_pos Zpos hZ).eventually_ge_atTop _
  have hsup := εlim'.eventually (ev_super w1pos w12 hU)
  -- the explicit bound
  set q : ℕ → ℝ := fun m => Real.exp (-d * ε m) with hq
  set A : ℕ → ℝ := fun m => 1 / ((1 - Real.exp (-(U / 4) * ε m) ^ 2 * r * q m * (1 + ε m * w1 + √2 * (ε m * w1))) * (1 - q m ^ N m)) with hA
  have qpow : ∀ m (j : ℕ), q m ^ j = Real.exp (-d * (j * ε m)) := fun m j => by
    simp only [hq]; rw [← Real.exp_nat_mul]; congr 1; ring
  have qN : ∀ m, q m ^ N m = Real.exp (-d * β) := fun m => by rw [qpow, Nε]
  have eβ : Real.exp (-d * β) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hAlim : Tendsto A atTop (𝓝 (1 / ((1 - r) * (1 - Real.exp (-d * β))))) := by
    have c : Continuous fun t : ℝ => (1 - Real.exp (-(U / 4) * t) ^ 2 * r * Real.exp (-d * t) * (1 + t * w1 + √2 * (t * w1)))
        * (1 - Real.exp (-d * β)) := by fun_prop
    have h1 := (c.tendsto 0).comp εlim
    simp only [mul_zero, Real.exp_zero, one_pow, one_mul, zero_mul, add_zero, mul_one] at h1
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).div h1 (mul_pos (by linarith) (by linarith)).ne'
    refine h2.congr fun m => ?_
    simp only [hA, Function.comp, qN]; rfl
  have hhlim : ∀ (c : ℕ → ℕ) (s : ℝ), (∀ m, c m ≤ N m) → Tendsto (fun m => (c m : ℝ) * ε m) atTop (𝓝 s) →
      Tendsto (fun m => hh (N m) (A m) r (q m) (c m)) atTop
        (𝓝 (1 / ((1 - r) * (1 - Real.exp (-d * β))) * (Real.exp (-d * s) + r * Real.exp (-d * (β - s))))) := by
    intro c s hc hs
    unfold hh
    have h1 : ∀ s' (c' : ℕ → ℕ), Tendsto (fun m => (c' m : ℝ) * ε m) atTop (𝓝 s') →
        Tendsto (fun m => q m ^ c' m) atTop (𝓝 (Real.exp (-d * s'))) := fun s' c' h => by
      simp only [qpow]; exact (Real.continuous_exp.tendsto _).comp (h.const_mul _)
    have h2 : Tendsto (fun m => ((N m - c m : ℕ) : ℝ) * ε m) atTop (𝓝 (β - s)) := by
      have : (fun m => ((N m - c m : ℕ) : ℝ) * ε m) = fun m => β - c m * ε m := by
        funext m; rw [Nat.cast_sub (hc m), sub_mul, Nε]
      rw [this]; exact tendsto_const_nhds.sub hs
    exact hAlim.mul ((h1 s c hs).add ((h1 _ _ h2).const_mul r))
  have hR : Tendsto (fun m => 4 * (1 + δ) ^ 2 * Sm (m + 1) (M m) * (Real.exp (-(κ * D))
      * (hh (N m) (A m) r (q m) (b m) + hh (N m) (A m) r (q m) (a m)) ^ 2)) atTop
      (𝓝 (4 * (1 + δ) ^ 2 * Zi * (Real.exp (-(κ * D)) * (Cw U w2 * gw d β τ) ^ 2))) := by
    have h1 := (hhlim b τ (fun m => by have := abN m; omega) blim).add (hhlim a (β - τ) (fun m => by have := abN m; omega) alim)
    have h2 := (hZ.const_mul (4 * (1 + δ) ^ 2)).mul ((h1.pow 2).const_mul (Real.exp (-(κ * D))))
    convert h2 using 4
    rw [← hCw, gw, sub_sub_cancel]
    have : 1 - r ≠ 0 := by linarith
    have : 1 - Real.exp (-d * β) ≠ 0 := by linarith
    field_simp
    ring
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [hcd, hsup] with m h1 ⟨h2, h3, h4⟩
  have ew : ε m * (1 + δ) * T * Real.exp κ = ε m * w1 := by rw [hw1]; ring
  have hq1 : 0 < 1 - q m ^ N m := by rw [qN]; linarith
  refine corr_discrete m (a := a m) (b := b m) (abN m) (α := Real.exp (-(U / 4) * ε m)) (ε := ε m) (rh := 1 + δ) (T := T) (A := A m) (r := r)
    (q := q m) (φ := φ) (ψ := ψ) (Real.exp_pos _) (Real.exp_le_one_iff.2 (by nlinarith [ε0 m])) (ε0 m).le hK hK0 hKs (by linarith) h1 hT
    hφ hψ hκ (Real.exp_pos _) ?_ r0.le ?_ ?_ ?_ hb B hB hD1 hD2
  · exact (one_div_pos.2 (mul_pos (sub_pos.2 h4) hq1)).le
  · rw [ew]; exact h2
  · rw [ew]; exact h3
  · rw [ew]
    refine le_of_eq ?_
    have g1 := (sub_pos.2 h4).ne'
    have g2 := hq1.ne'
    rw [mul_assoc]
    simp only [hA]
    exact (one_div_mul_cancel (mul_ne_zero g1 g2)).symm

/-- **The correlation of two pairs.**  `K` is a symmetric nonnegative hopping matrix with row sums at most `T` and
`U/2 > (1 + √2) T e^κ`. -/
theorem pair_bound {U T κ β τ D : ℝ} {K : Λ → Λ → ℝ} {φ ψ : Λ → ℝ} (hT0 : 0 < T) (hκ : 0 ≤ κ) (hτ : 0 < τ) (hτβ : τ < β)
    (hU : (1 + √2) * (T * Real.exp κ) < U / 2) (hK : ∀ x, K x x = 0) (hK0 : ∀ x y, 0 ≤ K x y) (hKs : ∀ x y, K x y = K y x)
    (hT : ∀ x, ∑ y, K x y ≤ T) (hφ : ∀ x y, K x y ≠ 0 → φ y - φ x ≤ 1) (hψ : ∀ x y, K x y ≠ 0 → ψ y - ψ x ≤ 1)
    {x0 y0 : Λ} (hb : x0 ≠ y0) (B : Finset (Λ × Λ)) (hB : ∀ p ∈ B, p.1 ≠ p.2)
    (hD1 : ∀ p ∈ B, D ≤ (φ p.1 - φ x0) + (ψ p.2 - ψ y0)) (hD2 : ∀ p ∈ B, D ≤ (φ p.2 - φ x0) + (ψ p.1 - ψ y0)) :
    ∑ p ∈ B, ‖trace (NormedSpace.exp ((β - τ) • -HK K U) * prs cE p.1 p.2 * NormedSpace.exp (τ • -HK K U) * pr dE x0 y0)‖
      ≤ 4 * (trace (NormedSpace.exp (β • -HK K U))).re * (Real.exp (-(κ * D))
        * (Cw U (T * Real.exp κ) * gw (Dl U (T * Real.exp κ)) β τ) ^ 2) := by
  have hw : 0 < T * Real.exp κ := mul_pos hT0 (Real.exp_pos κ)
  have hδ : Tendsto (fun δ : ℝ => T * Real.exp κ * (1 + 2 * δ)) (𝓝[>] 0) (𝓝 (T * Real.exp κ)) := by
    have c : Continuous fun δ : ℝ => T * Real.exp κ * (1 + 2 * δ) := by fun_prop
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have h1 := (Cg_tendsto (τ := τ) hw hU (hτ.trans hτβ)).comp hδ
  have h2 : Tendsto (fun δ : ℝ => 4 * (1 + δ) ^ 2 * (trace (NormedSpace.exp (β • -HK K U))).re) (𝓝[>] 0)
      (𝓝 (4 * (trace (NormedSpace.exp (β • -HK K U))).re)) := by
    have c : Continuous fun δ : ℝ => 4 * (1 + δ) ^ 2 * (trace (NormedSpace.exp (β • -HK K U))).re := by fun_prop
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  refine ge_of_tendsto (h2.mul ((h1.pow 2).const_mul (Real.exp (-(κ * D))))) ?_
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (1 + √2) * (T * Real.exp κ * (1 + 2 * δ)) < U / 2 :=
    (hδ.const_mul (1 + √2)).eventually (gt_mem_nhds hU)
  filter_upwards [h3, self_mem_nhdsWithin] with δ h4 h5
  exact pair_limit hT0 hκ hτ hτβ h5 h4 hK hK0 hKs hT hφ hψ hb B hB hD1 hD2

end ZeroConductivity
