/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoChargedOrder.Mono
import NoChargedOrder.Gurvits

/-!
# Products of annihilation operators and permanents (Theorem 2.2 of the paper)

`perG ρ Y X = ∑_σ ∏_i G(Y_i, X_{σ(i)})`: the value of `⟨∏ b*_{Y_i} ∏ b_{X_i}⟩` for independent pairs.  `pairs_perm`: the correlation of `p` pairs is at most
`p^p / p!` times this value.  `pure_products`: the same for products of annihilation operators of electrons, for each spin.
-/

open Matrix Finset Filter Topology
open scoped ComplexConjugate Nat

namespace NoChargedOrder

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-- `∑_σ ∏_i G(Y_i, X_{σ(i)})`, the permanent of the pair correlations between the sites `Y` and the sites `X`. -/
noncomputable def perG (ρ : Matrix (Conf Λ) (Conf Λ) ℂ) {p : ℕ} (Y X : Fin p → Λ) : ℝ := ∑ σ : Equiv.Perm (Fin p), ∏ i, G ρ (Y i) (X (σ i))

variable {ρ : Matrix (Conf Λ) (Conf Λ) ℂ} (h : PairState ρ)
include h

/-- **`p` pairs**: `⟨∏ b*_{Y_i} ∏ b_{X_i}⟩ ≤ (p^p / p!) ∑_σ ∏_i G(Y_i, X_{σ(i)})`. -/
theorem pairs_perm {p : ℕ} (Y X : Fin p → Λ) (hY : Function.Injective Y) (hX : Function.Injective X) :
    (avg ρ (((List.ofFn Y).map fun y => (b y)ᴴ).prod * ((List.ofFn X).map b).prod)).re ≤ (p : ℝ) ^ p / p ! * perG ρ Y X := by
  refine gurvits (fun i j => G ρ (Y i) (X j)) (fun i j => G_nonneg h _ _) _ fun f hf => ?_
  set D := (avg ρ (((List.ofFn Y).map fun y => (b y)ᴴ).prod * ((List.ofFn X).map b).prod)).re with hD
  set r : Fin p → ℝ := fun i => ∑ j, G ρ (Y i) (X j) * f j with hr
  have r0 : ∀ i, 0 ≤ r i := fun i => sum_nonneg fun j _ => mul_nonneg (G_nonneg h _ _) (hf j).le
  have key : ∀ δ : ℝ, 0 < δ → D * ∏ j, f j ≤ ∏ i, (r i + δ) := by
    intro δ hδ
    have rp : ∀ i, 0 < r i + δ := fun i => by have := r0 i; linarith
    set g : Λ → ℝ := Function.extend Y (fun i => (r i + δ)⁻¹) 1 with hg
    set f' : Λ → ℝ := Function.extend X f 1 with hf'
    have g1 : ∀ i, g (Y i) = (r i + δ)⁻¹ := fun i => hY.extend_apply _ _ i
    have f1 : ∀ i, f' (X i) = f i := fun i => hX.extend_apply _ _ i
    have g0 : ∀ x, 0 ≤ g x := fun x => by
      by_cases hx : ∃ i, Y i = x
      · obtain ⟨i, rfl⟩ := hx; rw [g1]; exact (inv_pos.2 (rp i)).le
      · rw [hg, Function.extend_apply' _ _ _ hx]; exact zero_le_one
    have f0 : ∀ x, 0 ≤ f' x := fun x => by
      by_cases hx : ∃ i, X i = x
      · obtain ⟨i, rfl⟩ := hx; rw [f1]; exact (hf i).le
      · rw [hf', Function.extend_apply' _ _ _ hx]; exact zero_le_one
    have h1 := pairs_cap h (List.ofFn Y) (List.ofFn X) (List.nodup_ofFn.2 hY) (List.nodup_ofFn.2 hX) p (List.length_ofFn) (List.length_ofFn) g f' g0 f0
    have s : ∀ (Z : Fin p → Λ), Function.Injective Z → ∀ F : Λ → ℝ, ∑ x ∈ (List.ofFn Z).toFinset, F x = ∑ i, F (Z i) := fun Z hZ F => by
      rw [List.sum_toFinset _ (List.nodup_ofFn.2 hZ), List.map_ofFn, List.sum_ofFn]; rfl
    have e1 : ∑ y ∈ (List.ofFn Y).toFinset, ∑ x ∈ (List.ofFn X).toFinset, g y * f' x * G ρ y x = ∑ i, (r i + δ)⁻¹ * r i := by
      rw [s Y hY]
      refine sum_congr rfl fun i _ => ?_
      rw [s X hX, hr, mul_sum]
      exact sum_congr rfl fun j _ => by rw [g1, f1]; ring
    have e2 : ((List.ofFn Y).map g).prod = ∏ i, (r i + δ)⁻¹ := by
      rw [List.map_ofFn, List.prod_ofFn]; exact prod_congr rfl fun i _ => g1 i
    have e3 : ((List.ofFn X).map f').prod = ∏ j, f j := by
      rw [List.map_ofFn, List.prod_ofFn]; exact prod_congr rfl fun i _ => f1 i
    rw [e1, e2, e3, ← hD] at h1
    have h2 : ((∑ i, (r i + δ)⁻¹ * r i) / p) ^ p ≤ 1 := by
      refine pow_le_one₀ (div_nonneg (sum_nonneg fun i _ => mul_nonneg (inv_pos.2 (rp i)).le (r0 i)) (Nat.cast_nonneg _)) ?_
      refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
      calc _ ≤ ∑ _i : Fin p, (1 : ℝ) := sum_le_sum fun i _ => by
            rw [inv_mul_le_iff₀ (rp i)]; linarith
        _ = _ := by simp
    have h3 : 0 < ∏ i, (r i + δ) := prod_pos fun i _ => rp i
    have h4 := h1.trans h2
    rw [prod_inv_distrib] at h4
    have h5 : D * ((∏ i, (r i + δ))⁻¹ * ∏ j, f j) * ∏ i, (r i + δ) = D * ∏ j, f j := by field_simp
    calc _ = D * ((∏ i, (r i + δ))⁻¹ * ∏ j, f j) * ∏ i, (r i + δ) := h5.symm
      _ ≤ 1 * ∏ i, (r i + δ) := by gcongr
      _ = _ := one_mul _
  have hc : Continuous fun δ : ℝ => ∏ i, (r i + δ) := continuous_finsetProd _ fun i _ => continuous_const.add continuous_id
  have hl := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero] at hl
  exact ge_of_tendsto hl (eventually_nhdsWithin_of_forall fun δ hδ => key δ hδ)

omit h in
theorem rev_prod (l : List Λ) : ((l.reverse.map fun x => (b x)ᴴ).prod : Matrix (Conf Λ) (Conf Λ) ℂ) = (l.map fun x => (b x)ᴴ).prod := by
  have hc : ∀ x y : Λ, Commute ((b x)ᴴ) ((b y)ᴴ) := fun x y => by
    have := pc_comm car x y
    rwa [pc_dE, pc_dE] at this
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, ih]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    refine (Commute.list_prod_right _ _ fun y hy => ?_).eq.symm
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 hy
    exact hc x z

/-- **Products of annihilation operators** (Theorem 2.2 of the paper): for `O_X = ∏ c_{X↑_i ↑} ∏ c_{X↓_i ↓}` with `p` up and `q` down electrons and `O_Y` likewise,
`|⟨O_Y* O_X⟩|² ≤ (p^p/p!) per G(Y↑,X↑) · (q^q/q!) per G(Y↓,X↓)`. -/
theorem pure_products {p q : ℕ} (Yu Xu : Fin p → Λ) (Yd Xd : Fin q → Λ) (h₁ : Function.Injective Yu) (h₂ : Function.Injective Xu)
    (h₃ : Function.Injective Yd) (h₄ : Function.Injective Xd) :
    ‖avg ρ ((((List.ofFn Yu).map fun x => cE x .up).prod * ((List.ofFn Yd).map fun x => cE x .dn).prod)ᴴ
        * (((List.ofFn Xu).map fun x => cE x .up).prod * ((List.ofFn Xd).map fun x => cE x .dn).prod))‖ ^ 2
      ≤ ((p : ℝ) ^ p / p ! * perG ρ Yu Xu) * ((q : ℝ) ^ q / q ! * perG ρ Yd Xd) := by
  have e0 : ∀ U D : List Λ, (U.map fun x => cE x .up).prod * (D.map fun x => cE x .dn).prod = mon [] U [] D := fun U D => by simp [mon]
  rw [e0, e0, mword_we]
  have e1 : proj .up (mword [] (List.ofFn Yu) [] (List.ofFn Yd) [] (List.ofFn Xu) [] (List.ofFn Xd)) = pword (List.ofFn Yu).reverse [] [] (List.ofFn Xu) := by
    simp only [mword, proj_append, proj_same, proj_other _ .up .dn (by decide), pword, List.nil_append, List.append_nil, List.reverse_nil, List.map_nil, proj]
  have e2 : proj .dn (mword [] (List.ofFn Yu) [] (List.ofFn Yd) [] (List.ofFn Xu) [] (List.ofFn Xd)) = pword (List.ofFn Yd).reverse [] [] (List.ofFn Xd) := by
    simp only [mword, proj_append, proj_same, proj_other _ .dn .up (by decide), pword, List.nil_append, List.append_nil, List.reverse_nil, List.map_nil, proj]
  have m := mirror h (mword [] (List.ofFn Yu) [] (List.ofFn Yd) [] (List.ofFn Xu) [] (List.ofFn Xd)) (by rw [e1]; exact pword_bal _ _ _ _ (by simp))
    (by rw [e2]; exact pword_bal _ _ _ _ (by simp))
  have e3 : ∀ Y X : List Λ, pw Y.reverse [] [] X = (Y.map fun y => (b y)ᴴ).prod * (X.map b).prod := fun Y X => by
    rw [pw, rev_prod]; simp
  rw [e1, e2, pword_eq, pword_eq, e3, e3] at m
  refine m.trans (mul_le_mul (pairs_perm h Yu Xu h₁ h₂) (pairs_perm h Yd Xd h₃ h₄) ?_ ?_)
  · exact ((NN.list _).2.mul (NN.list _).1).re_nonneg h
  · refine mul_nonneg (by positivity) (sum_nonneg fun σ _ => prod_nonneg fun i _ => G_nonneg h _ _)

end NoChargedOrder
