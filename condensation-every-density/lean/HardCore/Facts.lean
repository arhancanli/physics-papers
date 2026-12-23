/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import HardCore.Unique

/-!
# Two inequalities for the ground state of hard-core bosons

`HB.corr`: `⟨n_x n_y⟩ ≥ ⟨n_x⟩ ⟨n_y⟩ - |⟨a*_x a_y⟩|²` for `x ≠ y`.
`HB.second`: the second-order inequality of the two-copy fold with opposite phases, for trial states `∑_i (u_i ⊗ v_i + v_i ⊗ u_i)` with `N + 1` bosons in
`u_i` and `N - 1` bosons in `v_i`. Both are limits of statements about soft cores.

The first inequality and the use of opposite phases on the two rotated copies are due to K. Misaki, the fold for soft cores to I. D'Ambrosio.
-/

namespace BoseHubbard
open Finset Filter Topology
open scoped ComplexConjugate InnerProductSpace

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] (M : HB Λ) {N : ℕ}

omit [Nonempty Λ] in
theorem c_mem {f : Fock Λ} (hN : 1 ≤ N) (hf : f ∈ particles Λ N) (x : Λ) : cF x f ∈ particles Λ (N - 1) := by
  rw [particles_eq] at hf ⊢
  have h := ((sh_c x).congr (congrArg Neg.neg (ch_single (fun _ : Λ => (1 : ℤ)) x))).mem hf
  have e : ((N - 1 : ℕ) : ℤ) = N + -1 := by omega
  rw [e]; exact h
theorem two_re (z : ℂ) : (2 * z).re = 2 * z.re := by simp

theorem HB.corr (hN : N ≤ Fintype.card Λ) {ψ : Hc Λ} (hψ : M.GS N ψ) {x y : Λ} (hxy : x ≠ y) :
    ‖cB x ψ‖ ^ 2 * ‖cB y ψ‖ ^ 2 - ‖⟪cB x ψ, cB y ψ⟫_ℂ‖ ^ 2 ≤ ‖cB x (cB y ψ)‖ ^ 2 := by
  obtain ⟨f, φ, g, k, hk, hf, hg, hφ, hlim, -⟩ := M.limit hN
  obtain rfl := M.gs_eq hN hψ hf
  have key : ∀ n, ‖cF x (φ n : Fock Λ)‖ ^ 2 * ‖cF y (φ n : Fock Λ)‖ ^ 2 - ‖⟪cF x (φ n : Fock Λ), cF y (φ n : Fock Λ)⟫_ℂ‖ ^ 2
      ≤ ‖cF x (cF y (φ n : Fock Λ))‖ ^ 2 := fun n => by
    have h1 : ⟪(φ n : Fock Λ), φ n⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, (hφ n).norm]; norm_num
    have h := (M.bh (k n) (hk n).le).law1 ⟨Classical.arbitrary Λ, hk n⟩ (hφ n).mem h1 (hφ n).eig x y hxy
    have e : dF x (cF x (dF y (cF y (φ n : Fock Λ)))) = dF x (dF y (cF y (cF x (φ n : Fock Λ)))) := by
      have h2 := congrArg (fun A : Module.End ℂ (Fock Λ) => A (cF y (φ n : Fock Λ))) (fock_ccr.cd x y)
      have h3 := congrArg (fun A : Module.End ℂ (Fock Λ) => A (φ n : Fock Λ)) (fock_ccr.cc x y)
      simp only [Module.End.mul_apply, if_neg hxy, add_zero] at h2 h3
      rw [h2, h3]
    have h4 : (⟪(φ n : Fock Λ), dF x (dF y (cF y (cF x (φ n : Fock Λ))))⟫_ℂ).re = ‖cF x (cF y (φ n : Fock Λ))‖ ^ 2 := by
      rw [← adj_c, ← adj_c, re_self]
      have h3 := congrArg (fun A : Module.End ℂ (Fock Λ) => A (φ n : Fock Λ)) (fock_ccr.cc x y)
      simp only [Module.End.mul_apply] at h3
      rw [h3]
    rw [e, h4, ← adj_c, ← adj_c, ← adj_c, re_self, re_self] at h
    have := (abs_le.mp h).1
    linarith
  have c : ∀ A : Module.End ℂ (Fock Λ), Tendsto (fun n => A (φ n : Fock Λ)) atTop (𝓝 (A (J f))) := fun A => by
    rw [← hg]; exact ((op_cont N A).tendsto g).comp hlim
  have l1 := le_of_tendsto_of_tendsto' ((((c (cF x)).norm.pow 2).mul ((c (cF y)).norm.pow 2)).sub (((c (cF x)).inner (c (cF y))).norm.pow 2))
    ((c (cF x * cF y)).norm.pow 2) key
  simpa only [Module.End.mul_apply, cF_J, J_norm, J_inner] using l1

section second
variable {ι : Type*} [Fintype ι]

omit [Nonempty Λ] in
/-- The first-order term. -/
theorem HB.lin_term {k : ℝ} (hk : 0 ≤ k) (h1 : 1 ≤ N) {F : Fock Λ} (hF : F ∈ particles Λ N) (φ : Λ → Λ → ℝ) {u v : Hc Λ}
    (hu : u ∈ hs Λ (N + 1)) (hv : v ∈ hs Λ (N - 1)) :
    ⟪tens (J u) (J v) + tens (J v) (J u), (M.bh k hk).W (fun x y => (φ x y : ℂ)) (tens F F)⟫_ℂ
      = 2 * (-Complex.I * ∑ x, ∑ y, ((M.t x y * φ x y : ℝ) : ℂ) * (⟪J (cB x u), F⟫_ℂ * ⟪J v, cF y F⟫_ℂ)) := by
  have hc : ∀ y, cF y F ∈ particles Λ (N - 1) := fun y => c_mem h1 hF y
  have z : ∀ y, ⟪J u, cF y F⟫_ℂ = 0 := fun y =>
    orth (fun m (h : _ = _) (h' : _ = _) => by omega) (J_mem hu) (hc y)
  have ht : ∀ x y, (M.bh k hk).t x y = M.t x y := fun _ _ => rfl
  simp only [BH.W, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum, Jb_tens, inner_add_left, inner_add_right,
    tens_inner, z, ht, zero_mul, mul_zero, add_zero, zero_add]
  rw [mul_left_comm]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← cF_J, adj_c]; push_cast; ring

omit [Nonempty Λ] in
/-- The second-order term. -/
theorem HB.quad_term {k : ℝ} (hk : 0 ≤ k) (e : ℝ) (h1 : 1 ≤ N) {u v u' v' : Hc Λ} (hu : u ∈ hs Λ (N + 1)) (hv : v ∈ hs Λ (N - 1))
    (hu' : u' ∈ hs Λ (N + 1)) (hv' : v' ∈ hs Λ (N - 1)) :
    ⟪tens (J u) (J v) + tens (J v) (J u), (M.bh k hk).K (tens (J u') (J v') + tens (J v') (J u'))⟫_ℂ
        - (2 * e : ℝ) * ⟪tens (J u) (J v) + tens (J v) (J u), tens (J u') (J v') + tens (J v') (J u')⟫_ℂ
      = 2 * (⟪u, M.H u'⟫_ℂ * ⟪v, v'⟫_ℂ + ⟪u, u'⟫_ℂ * ⟪v, M.H v'⟫_ℂ - (2 * e : ℝ) * (⟪u, u'⟫_ℂ * ⟪v, v'⟫_ℂ)) := by
  have z1 : ⟪u, v'⟫_ℂ = 0 := hs_orth (by omega) hu hv'
  have z2 : ⟪v, u'⟫_ℂ = 0 := hs_orth (by omega) hv hu'
  rw [map_add, BH.K_tens, BH.K_tens]
  simp only [inner_add_left, inner_add_right, tens_inner, M.bh_inner, J_inner, z1, z2]
  ring

/-- **The second-order inequality for hard cores.** -/
theorem HB.second (hN : N ≤ Fintype.card Λ) (h1 : 1 ≤ N) {ψ : Hc Λ} (hψ : M.GS N ψ) {φ : Λ → Λ → ℝ} (hφ : ∀ x y, φ y x = -φ x y)
    (u v : ι → Hc Λ) (hu : ∀ i, u i ∈ hs Λ (N + 1)) (hv : ∀ i, v i ∈ hs Λ (N - 1)) :
    4 * (∑ i, -Complex.I * ∑ x, ∑ y, ((M.t x y * φ x y : ℝ) : ℂ) * (⟪cB x (u i), ψ⟫_ℂ * ⟪v i, cB y ψ⟫_ℂ)).re
      - 2 * (∑ i, ∑ j, (⟪u i, M.H (u j)⟫_ℂ * ⟪v i, v j⟫_ℂ + ⟪u i, u j⟫_ℂ * ⟪v i, M.H (v j)⟫_ℂ
          - (2 * M.E N : ℝ) * (⟪u i, u j⟫_ℂ * ⟪v i, v j⟫_ℂ))).re
      ≤ ∑ x, ∑ y, M.t x y * φ x y ^ 2 * (⟪cB x ψ, cB y ψ⟫_ℂ).re := by
  obtain ⟨f, F, g, k, hk, hf, hg, hF, hlim, hE⟩ := M.limit hN
  obtain rfl := M.gs_eq hN hψ hf
  let w : ι → Two Λ := fun i => tens (J (u i)) (J (v i)) + tens (J (v i)) (J (u i))
  have hw : ∀ i, w i ∈ sec (T2 N) := fun i => by
    refine (sec (T2 N)).add_mem (fun m hm => tens_mem (J_mem (hu i)) (J_mem (hv i)) m fun h => hm ?_)
      (fun m hm => tens_mem (J_mem (hv i)) (J_mem (hu i)) m fun h => hm ?_)
    · rw [T2, Set.mem_setOf_eq, h.1, h.2]; omega
    · rw [T2, Set.mem_setOf_eq, h.1, h.2]; omega
  have key : ∀ n, 4 * (∑ i, -Complex.I * ∑ x, ∑ y, ((M.t x y * φ x y : ℝ) : ℂ) * (⟪J (cB x (u i)), (F n : Fock Λ)⟫_ℂ * ⟪J (v i), cF y (F n : Fock Λ)⟫_ℂ)).re
      - 2 * (∑ i, ∑ j, (⟪u i, M.H (u j)⟫_ℂ * ⟪v i, v j⟫_ℂ + ⟪u i, u j⟫_ℂ * ⟪v i, M.H (v j)⟫_ℂ
          - (2 * (M.bh (k n) (hk n).le).E N : ℝ) * (⟪u i, u j⟫_ℂ * ⟪v i, v j⟫_ℂ))).re
      ≤ ∑ x, ∑ y, M.t x y * φ x y ^ 2 * (⟪cF x (F n : Fock Λ), cF y (F n : Fock Λ)⟫_ℂ).re := fun n => by
    have h2 := (M.bh (k n) (hk n).le).second_real ⟨Classical.arbitrary Λ, hk n⟩ (hF n).mem (hF n).norm (hF n).eig hφ
      (η := ∑ i, w i) ((sec (T2 N)).sum_mem fun i _ => hw i)
    have h3 : ⟪∑ i, w i, (M.bh (k n) (hk n).le).W (fun x y => (φ x y : ℂ)) (tens (F n : Fock Λ) (F n))⟫_ℂ
        = 2 * ∑ i, -Complex.I * ∑ x, ∑ y, ((M.t x y * φ x y : ℝ) : ℂ) * (⟪J (cB x (u i)), (F n : Fock Λ)⟫_ℂ * ⟪J (v i), cF y (F n : Fock Λ)⟫_ℂ) := by
      rw [sum_inner, mul_sum]
      exact sum_congr rfl fun i _ => M.lin_term (hk n).le h1 (hF n).mem φ (hu i) (hv i)
    have h4 : en (M.bh (k n) (hk n).le).K (∑ i, w i) - 2 * (M.bh (k n) (hk n).le).E N * ‖∑ i, w i‖ ^ 2
        = 2 * (∑ i, ∑ j, (⟪u i, M.H (u j)⟫_ℂ * ⟪v i, v j⟫_ℂ + ⟪u i, u j⟫_ℂ * ⟪v i, M.H (v j)⟫_ℂ
          - (2 * (M.bh (k n) (hk n).le).E N : ℝ) * (⟪u i, u j⟫_ℂ * ⟪v i, v j⟫_ℂ))).re := by
      have h5 : ‖∑ i, w i‖ ^ 2 = (⟪∑ i, w i, ∑ i, w i⟫_ℂ).re := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [h5, en, ← Complex.re_ofReal_mul, ← Complex.sub_re, map_sum, sum_inner, sum_inner, mul_sum, ← sum_sub_distrib,
        ← two_re, mul_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [inner_sum, inner_sum, mul_sum, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun j _ => M.quad_term (hk n).le _ h1 (hu i) (hv i) (hu j) (hv j)
    rw [h3, h4, two_re] at h2
    have ht : ∀ x y, (M.bh (k n) (hk n).le).t x y = M.t x y := fun _ _ => rfl
    simp only [ht] at h2
    linarith
  have c : ∀ A : Module.End ℂ (Fock Λ), Tendsto (fun n => A (F n : Fock Λ)) atTop (𝓝 (A (J f))) := fun A => by
    rw [← hg]; exact ((op_cont N A).tendsto g).comp hlim
  have c1 : Tendsto (fun n => (F n : Fock Λ)) atTop (𝓝 (J f)) := c 1
  have l1 : Tendsto (fun n => 4 * (∑ i, -Complex.I * ∑ x, ∑ y, ((M.t x y * φ x y : ℝ) : ℂ) *
      (⟪J (cB x (u i)), (F n : Fock Λ)⟫_ℂ * ⟪J (v i), cF y (F n : Fock Λ)⟫_ℂ)).re) atTop
      (𝓝 (4 * (∑ i, -Complex.I * ∑ x, ∑ y, ((M.t x y * φ x y : ℝ) : ℂ) * (⟪J (cB x (u i)), J f⟫_ℂ * ⟪J (v i), cF y (J f)⟫_ℂ)).re)) :=
    ((Complex.continuous_re.tendsto _).comp (tendsto_finset_sum _ fun i _ => (tendsto_finset_sum _ fun x _ => tendsto_finset_sum _ fun y _ =>
      ((tendsto_const_nhds.inner c1).mul (tendsto_const_nhds.inner (c (cF y)))).const_mul _).const_mul _)).const_mul 4
  have l2 : Tendsto (fun n => 2 * (∑ i, ∑ j, (⟪u i, M.H (u j)⟫_ℂ * ⟪v i, v j⟫_ℂ + ⟪u i, u j⟫_ℂ * ⟪v i, M.H (v j)⟫_ℂ
          - (2 * (M.bh (k n) (hk n).le).E N : ℝ) * (⟪u i, u j⟫_ℂ * ⟪v i, v j⟫_ℂ))).re) atTop
      (𝓝 (2 * (∑ i, ∑ j, (⟪u i, M.H (u j)⟫_ℂ * ⟪v i, v j⟫_ℂ + ⟪u i, u j⟫_ℂ * ⟪v i, M.H (v j)⟫_ℂ
          - (2 * M.E N : ℝ) * (⟪u i, u j⟫_ℂ * ⟪v i, v j⟫_ℂ))).re)) :=
    ((Complex.continuous_re.tendsto _).comp (tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
      tendsto_const_nhds.sub (((Complex.continuous_ofReal.tendsto _).comp (hE.const_mul 2)).mul_const _))).const_mul 2
  have l3 : Tendsto (fun n => ∑ x, ∑ y, M.t x y * φ x y ^ 2 * (⟪cF x (F n : Fock Λ), cF y (F n : Fock Λ)⟫_ℂ).re) atTop
      (𝓝 (∑ x, ∑ y, M.t x y * φ x y ^ 2 * (⟪cF x (J f), cF y (J f)⟫_ℂ).re)) :=
    tendsto_finset_sum _ fun x _ => tendsto_finset_sum _ fun y _ =>
      ((Complex.continuous_re.tendsto _).comp ((c (cF x)).inner (c (cF y)))).const_mul _
  have := le_of_tendsto_of_tendsto' (l1.sub l2) l3 key
  simpa only [cF_J, J_inner] using this
end second
end BoseHubbard
