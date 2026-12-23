/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import HardCore.Space
import HardCore.Correlation

/-!
# Hard cores as the limit of strong repulsion

`HB Λ`: hopping amplitudes `t` on a connected set of sites. `M.H = - ∑ t_xy a*_x a_y` for hard-core bosons, `M.E N` its lowest eigenvalue for `N`
bosons, `M.bh k` the Bose-Hubbard model with the same hopping and the repulsion `U = k`. Along a sequence `k → ∞` the nonnegative ground states of
`M.bh k` converge to a nonnegative ground state of `M.H`, and the energies converge (`HB.limit`).
-/

namespace BoseHubbard
open Finset Filter Topology
open scoped ComplexConjugate InnerProductSpace

/-- Hopping amplitudes on a connected set of sites. -/
structure HB (Λ : Type*) where
  t : Λ → Λ → ℝ
  symm : ∀ x y, t x y = t y x
  nonneg : ∀ x y, 0 ≤ t x y
  diag : ∀ x, t x x = 0
  conn : ∀ x y, Relation.ReflTransGen (fun a b => 0 < t a b) x y

/-- The Bose-Hubbard model with the repulsion `k`. -/
def HB.bh {Λ : Type*} (M : HB Λ) (k : ℝ) (hk : 0 ≤ k) : BH Λ where
  t := M.t
  u _ := k
  w _ := 0
  t_symm := M.symm
  t_nonneg := M.nonneg
  u_nonneg _ := hk
  conn := M.conn

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (M : HB Λ)

/-- `H = - ∑ t_xy a*_x a_y` for hard-core bosons. -/
noncomputable def HB.H : Module.End ℂ (Hc Λ) := -∑ x, ∑ y, (M.t x y : ℂ) • (dB x * cB y)

theorem HB.H_ap (f : Hc Λ) : M.H f = -∑ x, ∑ y, (M.t x y : ℂ) • dB x (cB y f) := by
  simp only [HB.H, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]

theorem HB.H_inner (f g : Hc Λ) : ⟪f, M.H g⟫_ℂ = -∑ x, ∑ y, (M.t x y : ℂ) * ⟪cB x f, cB y g⟫_ℂ := by
  rw [M.H_ap, inner_neg_right, inner_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [inner_sum]
  exact sum_congr rfl fun y _ => by rw [inner_smul_right, hadj']

theorem HB.H_sym (f g : Hc Λ) : ⟪M.H f, g⟫_ℂ = ⟪f, M.H g⟫_ℂ := by
  rw [← inner_conj_symm, M.H_inner, M.H_inner, map_neg, map_sum]
  congr 1
  simp only [map_sum, map_mul, Complex.conj_ofReal, inner_conj_symm]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [M.symm]

omit [Fintype Λ] in
theorem hop_mem {N : ℕ} {f : Hc Λ} (hf : f ∈ hs Λ N) (x y : Λ) : dB x (cB y f) ∈ hs Λ N := fun s h => by
  rw [dB_ap, cB_ap]
  split_ifs with h1 h2
  · rfl
  · refine hf _ fun h3 => h ?_
    rw [← h3, card_insert_of_notMem h2, card_erase_add_one h1]
  · rfl

theorem HB.H_mem {N : ℕ} {f : Hc Λ} (hf : f ∈ hs Λ N) : M.H f ∈ hs Λ N := by
  rw [M.H_ap]
  exact (hs Λ N).neg_mem ((hs Λ N).sum_mem fun x _ => (hs Λ N).sum_mem fun y _ => (hs Λ N).smul_mem _ (hop_mem hf x y))

theorem HB.inv (N : ℕ) : Inv M.H (hs Λ N) := ⟨M.H_sym, fun _ hf => M.H_mem hf, inferInstance⟩

omit [DecidableEq Λ] in
theorem hs_ne {N : ℕ} (hN : N ≤ Fintype.card Λ) : ∃ f ∈ hs Λ N, f ≠ 0 := by
  classical
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset Λ)) (n := N) (by simpa using hN)
  refine ⟨WithLp.toLp 2 fun s' => if s' = s then 1 else 0, fun s' h => if_neg fun h' => h (by rw [h', hs]), fun h => ?_⟩
  have := congrArg (fun f : Hc Λ => f s) h
  simp at this

/-- The lowest energy of `N` hard-core bosons. -/
noncomputable def HB.E (N : ℕ) : ℝ := low M.H (hs Λ N)
theorem HB.E_least {N : ℕ} (hN : N ≤ Fintype.card Λ) : ∃ f ∈ hs Λ N, f ≠ 0 ∧ M.H f = (M.E N : ℂ) • f :=
  ((M.inv N).low_spec (hs_ne hN)).1.1
theorem HB.E_le {N : ℕ} (hN : N ≤ Fintype.card Λ) : ∀ f ∈ hs Λ N, M.E N * ‖f‖ ^ 2 ≤ en M.H f := ((M.inv N).low_spec (hs_ne hN)).2

/-- The nonnegative normalised ground state. -/
structure HB.GS (N : ℕ) (ψ : Hc Λ) : Prop where
  mem : ψ ∈ hs Λ N
  norm : ‖ψ‖ = 1
  eig : M.H ψ = (M.E N : ℂ) • ψ
  nonneg : ∀ s, (ψ s).im = 0 ∧ 0 ≤ (ψ s).re

/-! ### Comparison with soft cores -/

theorem HB.bh_inner {k : ℝ} (hk : 0 ≤ k) (f g : Hc Λ) : ⟪J f, (M.bh k hk).H (J g)⟫_ℂ = ⟪f, M.H g⟫_ℂ := by
  have h0 : ∀ x, cF x (cF x (J g)) = 0 := fun x => by
    rw [cF_J, cF_J, ← Module.End.mul_apply, cB_sq, LinearMap.zero_apply, map_zero]
  have hw : ∀ x, (M.bh k hk).w x = 0 := fun _ => rfl
  have ht : ∀ x y, (M.bh k hk).t x y = M.t x y := fun _ _ => rfl
  rw [M.H_inner]
  simp only [BH.H, Ham, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, h0, hw, ht,
    map_zero, smul_zero, sum_const_zero, add_zero, Complex.ofReal_zero, zero_smul, inner_neg_right, inner_sum, inner_smul_right]
  congr 1
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [← adj_c, cF_J, cF_J, J_inner]
theorem HB.bh_en {k : ℝ} (hk : 0 ≤ k) (f : Hc Λ) : en (M.bh k hk).H (J f) = en M.H f := by rw [en, M.bh_inner, en]

/-- The hopping energy and the number of double occupancies. -/
noncomputable def HB.kin (F : Fock Λ) : ℝ := -(∑ x, ∑ y, M.t x y * (⟪cF x F, cF y F⟫_ℂ).re)
noncomputable def dbl (F : Fock Λ) : ℝ := ∑ x, ‖cF x (cF x F)‖ ^ 2 / 2
theorem re_self (F : Fock Λ) : (⟪F, F⟫_ℂ).re = ‖F‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
theorem HB.bh_split {k : ℝ} (hk : 0 ≤ k) (F : Fock Λ) : en (M.bh k hk).H F = M.kin F + k * dbl F := by
  have hw : ∀ x, (M.bh k hk).w x = 0 := fun _ => rfl
  have ht : ∀ x y, (M.bh k hk).t x y = M.t x y := fun _ _ => rfl
  have hu : ∀ x, (M.bh k hk).u x = k := fun _ => rfl
  have h1 : ∀ x y, (⟪F, dF x (cF y F)⟫_ℂ).re = (⟪cF x F, cF y F⟫_ℂ).re := fun x y => by rw [adj_c]
  have h2 : ∀ x, (⟪F, dF x (dF x (cF x (cF x F)))⟫_ℂ).re = ‖cF x (cF x F)‖ ^ 2 := fun x => by rw [← adj_c, ← adj_c, re_self]
  simp only [en, BH.H, Ham, HB.kin, dbl, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.End.mul_apply, inner_add_right, inner_neg_right, inner_sum, inner_smul_right, Complex.add_re, Complex.neg_re, Complex.re_sum,
    Complex.re_ofReal_mul, hw, ht, hu, h1, h2, Complex.ofReal_zero, zero_mul, Complex.zero_re, sum_const_zero, add_zero, mul_sum]
  congr 1
  exact sum_congr rfl fun x _ => by ring

/-- Soft cores have at most the energy of hard cores. -/
theorem HB.bh_E_le [Nonempty Λ] {N : ℕ} (hN : N ≤ Fintype.card Λ) {k : ℝ} (hk : 0 ≤ k) : (M.bh k hk).E N ≤ M.E N := by
  obtain ⟨f, hf, h0, h1⟩ := M.E_least hN
  have h2 := (M.bh k hk).E_le N (J f) (J_mem hf)
  rw [M.bh_en, en_eig h1, J_norm] at h2
  exact le_of_mul_le_mul_right h2 (by positivity)

theorem op_cont (N : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A : Fock Λ →ₗ[ℂ] E) :
    Continuous fun f : particles Λ N => A f :=
  haveI : FiniteDimensional ℂ (particles Λ N) := sec_fin (finite_total N)
  LinearMap.continuous_of_finiteDimensional (A ∘ₗ (particles Λ N).subtype)

/-- **The limit of strong repulsion.** -/
theorem HB.limit [Nonempty Λ] {N : ℕ} (hN : N ≤ Fintype.card Λ) :
    ∃ (f : Hc Λ) (φ : ℕ → particles Λ N) (g : particles Λ N) (k : ℕ → ℝ) (hk : ∀ n, 0 < k n), M.GS N f ∧ (g : Fock Λ) = J f ∧
      (∀ n, (M.bh (k n) (hk n).le).GS N (φ n)) ∧ Tendsto φ atTop (𝓝 g) ∧
      Tendsto (fun n => (M.bh (k n) (hk n).le).E N) atTop (𝓝 (M.E N)) := by
  haveI : FiniteDimensional ℂ (particles Λ N) := sec_fin (finite_total N)
  haveI : ProperSpace (particles Λ N) := FiniteDimensional.proper ℂ _
  have hk0 : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  choose φ0 hφ0 using fun n : ℕ => (M.bh (n + 1) (hk0 n).le).exists_gs N
  let ψ : ℕ → particles Λ N := fun n => ⟨φ0 n, (hφ0 n).mem⟩
  have hψ : ∀ n, ψ n ∈ Metric.sphere (0 : particles Λ N) 1 := fun n => by
    rw [mem_sphere_zero_iff_norm]; exact (hφ0 n).norm
  obtain ⟨g, hg, σ, hσ, hlim⟩ := (isCompact_sphere (0 : particles Λ N) 1).tendsto_subseq hψ
  have hg1 : ‖(g : Fock Λ)‖ = 1 := by rw [mem_sphere_zero_iff_norm] at hg; exact hg
  have ckin : Continuous fun F : particles Λ N => M.kin (F : Fock Λ) := by
    unfold HB.kin
    exact (continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun y _ =>
      continuous_const.mul (Complex.continuous_re.comp ((op_cont N (cF x)).inner (op_cont N (cF y))))).neg
  have cdbl : Continuous fun F : particles Λ N => dbl (F : Fock Λ) := by
    unfold dbl
    exact continuous_finset_sum _ fun x _ => (((op_cont N (cF x * cF x)).norm).pow 2).div_const 2
  have d0 : ∀ F : Fock Λ, 0 ≤ dbl F := fun F => sum_nonneg fun x _ => by positivity
  -- energies
  have e1 : ∀ n : ℕ, (M.bh ((n : ℝ) + 1) (hk0 n).le).E N = M.kin (ψ n : Fock Λ) + (n + 1) * dbl (ψ n : Fock Λ) := fun n => by
    rw [← M.bh_split (hk0 n).le, en_eig (hφ0 n).eig, (hφ0 n).norm, one_pow, mul_one]
  have e2 : ∀ n : ℕ, (M.bh ((n : ℝ) + 1) (hk0 n).le).E N ≤ M.E N := fun n => M.bh_E_le hN _
  have e3 : ∀ n : ℕ, (M.bh 0 le_rfl).E N ≤ M.kin (ψ n : Fock Λ) := fun n => by
    have h := (M.bh 0 le_rfl).E_le N (φ0 n) (hφ0 n).mem
    rw [(hφ0 n).norm, one_pow, mul_one, M.bh_split, zero_mul, add_zero] at h; exact h
  have e4 : ∀ n : ℕ, dbl (ψ n : Fock Λ) ≤ (M.E N - (M.bh 0 le_rfl).E N) / ((n : ℝ) + 1) := fun n => by
    rw [le_div_iff₀ (hk0 n)]; have := e1 n; have := e2 n; have := e3 n; linarith
  have t1 : Tendsto (fun n : ℕ => (M.E N - (M.bh 0 le_rfl).E N) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have t2 : Tendsto (fun n => dbl (ψ n : Fock Λ)) atTop (𝓝 0) := squeeze_zero (fun n => d0 _) e4 t1
  have t3 : Tendsto (fun n => dbl (ψ (σ n) : Fock Λ)) atTop (𝓝 (dbl (g : Fock Λ))) := (cdbl.tendsto g).comp hlim
  have g0 : dbl (g : Fock Λ) = 0 := tendsto_nhds_unique t3 (t2.comp hσ.tendsto_atTop)
  have gcc : ∀ x, cF x (cF x (g : Fock Λ)) = 0 := fun x => by
    have := (sum_eq_zero_iff_of_nonneg (fun x _ => by positivity)).mp g0 x (mem_univ x)
    simpa using this
  set f : Hc Λ := WithLp.toLp 2 fun s => co (occ s) (g : Fock Λ) with hf
  have hJ : J f = (g : Fock Λ) := of_cc gcc
  have hfm : f ∈ hs Λ N := of_mem g.2
  have hf1 : ‖f‖ = 1 := by rw [← J_norm, hJ, hg1]
  have t4 : Tendsto (fun n => M.kin (ψ (σ n) : Fock Λ)) atTop (𝓝 (M.kin (g : Fock Λ))) := (ckin.tendsto g).comp hlim
  have k1 : M.kin (g : Fock Λ) = en M.H f := by
    have := M.bh_split (le_refl (0 : ℝ)) (g : Fock Λ)
    rw [zero_mul, add_zero, ← hJ, M.bh_en] at this; rw [this, hJ]
  have k2 : M.kin (g : Fock Λ) ≤ M.E N := le_of_tendsto' t4 fun n => by
    have := e1 (σ n); have := e2 (σ n); have := mul_nonneg (hk0 (σ n)).le (d0 (ψ (σ n))); linarith
  have k3 : M.E N ≤ en M.H f := by have := M.E_le hN f hfm; rwa [hf1, one_pow, mul_one] at this
  have hE : M.H f = (M.E N : ℂ) • f := (M.inv N).eig_of_min (M.E_le hN) hfm (by rw [hf1, one_pow, mul_one, ← k1]; exact k2)
  have hnn : ∀ s, (f s).im = 0 ∧ 0 ≤ (f s).re := fun s => by
    have c : Tendsto (fun n => co (occ s) (ψ (σ n) : Fock Λ)) atTop (𝓝 (f s)) := ((op_cont N (co (occ s))).tendsto g).comp hlim
    refine ⟨?_, ?_⟩
    · refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp c) ?_
      have : (Complex.im ∘ fun n => co (occ s) (ψ (σ n) : Fock Λ)) = fun _ => 0 := funext fun n => ((hφ0 (σ n)).nonneg _).1
      rw [this]; exact tendsto_const_nhds
    · exact ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp c) fun n => ((hφ0 (σ n)).nonneg _).2
  refine ⟨f, ψ ∘ σ, g, fun n => (σ n : ℝ) + 1, fun n => hk0 _, ⟨hfm, hf1, hE, hnn⟩, hJ.symm, fun n => hφ0 (σ n), hlim, ?_⟩
  have k4 : M.kin (g : Fock Λ) = M.E N := le_antisymm k2 (k1 ▸ k3)
  rw [k4] at t4
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le t4 tendsto_const_nhds
    (fun n => by show M.kin (ψ (σ n) : Fock Λ) ≤ (M.bh ((σ n : ℝ) + 1) _).E N; rw [e1 (σ n)]; have := mul_nonneg (hk0 (σ n)).le (d0 (ψ (σ n))); linarith)
    (fun n => e2 (σ n))

/-- **Convexity of the energy of hard-core bosons.** -/
theorem HB.convex [Nonempty Λ] {N : ℕ} (h1 : 1 ≤ N) (h2 : N + 1 ≤ Fintype.card Λ) : 2 * M.E N ≤ M.E (N + 1) + M.E (N - 1) := by
  obtain ⟨f, φ, g, k, hk, -, -, -, -, h3⟩ := M.limit (N := N) (by omega)
  refine le_of_tendsto' (h3.const_mul 2) fun n => ?_
  have h4 := (M.bh (k n) (hk n).le).convex ⟨Classical.arbitrary Λ, hk n⟩ le_rfl h1
  have h5 := M.bh_E_le (N := N + 1) h2 (hk n).le
  have h6 := M.bh_E_le (N := N - 1) (by omega) (hk n).le
  linarith
end BoseHubbard
