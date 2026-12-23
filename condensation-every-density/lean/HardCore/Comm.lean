/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import HardCore.Facts

/-!
# Commutators, the chemical potential and the energy

`Z x = 1 - 2 n_x`. For `Hψ = Eψ`, `D = ∑ w_x a*_x` and `C = ∑ conj(w_x) a_x`: the excitation energies of `Dψ` and `Cψ` add up to a double commutator
(`HB.sum_rule`). `HB.chem`: `N (E_N - E_{N-1}) ≥ E_N`. `HB.E_unif`: the energy of the state with equal amplitudes is an upper bound.
-/

namespace BoseHubbard
open Finset
open scoped ComplexConjugate InnerProductSpace

variable {Λ : Type*} [DecidableEq Λ]

/-- `Z x = a_x a*_x - a*_x a_x = 1 - 2 n_x`. -/
noncomputable def Zz (x : Λ) : Module.End ℂ (Hc Λ) := cB x * dB x - dB x * cB x

theorem cdc (x : Λ) : (cB x * dB x * cB x : Module.End ℂ (Hc Λ)) = cB x := by
  have h := congrArg (fun A => cB x * A) (anti x)
  simp only [mul_add, mul_one, ← mul_assoc, cB_sq, zero_mul, zero_add] at h
  exact h
theorem Zc (x : Λ) : (Zz x * cB x : Module.End ℂ (Hc Λ)) = cB x := by
  rw [Zz, sub_mul, cdc, mul_assoc, cB_sq, mul_zero, sub_zero]
theorem cZ (x : Λ) : (cB x * Zz x : Module.End ℂ (Hc Λ)) = -cB x := by
  rw [Zz, mul_sub, ← mul_assoc, ← mul_assoc, cdc, cB_sq, zero_mul, zero_sub]
theorem Zz_eq (x : Λ) : (Zz x : Module.End ℂ (Hc Λ)) = 1 - (2 : ℂ) • (dB x * cB x) := by
  rw [Zz, ← anti x]; module
theorem cZ_comm {x y : Λ} (h : x ≠ y) : (cB x * Zz y : Module.End ℂ (Hc Λ)) = Zz y * cB x := by
  rw [Zz, mul_sub, sub_mul]
  congr 1
  · rw [← mul_assoc, cc_comm x y, mul_assoc, cd_comm h, mul_assoc]
  · rw [← mul_assoc, cd_comm h, mul_assoc, cc_comm x y, mul_assoc]

theorem dc_d (x y u : Λ) : (dB x * cB y * dB u - dB u * (dB x * cB y) : Module.End ℂ (Hc Λ)) = if y = u then dB x * Zz u else 0 := by
  split_ifs with h
  · subst h; rw [← mul_assoc, dd_comm y x, Zz]; noncomm_ring
  · rw [mul_assoc, cd_comm h, ← mul_assoc, ← mul_assoc, dd_comm u x, sub_self]
theorem dc_c (x y u : Λ) : (dB x * cB y * cB u - cB u * (dB x * cB y) : Module.End ℂ (Hc Λ)) = if x = u then -(Zz u * cB y) else 0 := by
  split_ifs with h
  · subst h; rw [mul_assoc, cc_comm y x, Zz]; noncomm_ring
  · rw [mul_assoc, cc_comm y u, ← mul_assoc (cB u), cd_comm (Ne.symm h), mul_assoc, sub_self]
theorem c_dZ {x u : Λ} (hxu : x ≠ u) (v : Λ) : (cB v * (dB x * Zz u) - dB x * Zz u * cB v : Module.End ℂ (Hc Λ))
    = (if v = x then Zz x * Zz u else 0) - if v = u then (2 : ℂ) • (dB x * cB u) else 0 := by
  by_cases h1 : v = x
  · subst h1
    rw [if_pos rfl, if_neg hxu, sub_zero, mul_assoc (dB v), ← cZ_comm hxu, ← mul_assoc, ← mul_assoc, ← sub_mul]; rfl
  · rw [if_neg h1, zero_sub, ← mul_assoc, cd_comm h1, mul_assoc, mul_assoc]
    split_ifs with h2
    · subst h2; rw [cZ, Zc, mul_neg]; module
    · rw [cZ_comm h2, neg_zero, sub_self]

variable [Fintype Λ] (M : HB Λ)

theorem HB.comm_d (u : Λ) : M.H * dB u - dB u * M.H = -∑ x, (M.t x u : ℂ) • (dB x * Zz u) := by
  have h : M.H * dB u - dB u * M.H = -∑ x, ∑ y, (M.t x y : ℂ) • (dB x * cB y * dB u - dB u * (dB x * cB y)) := by
    simp only [HB.H, neg_mul, mul_neg, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, smul_sub, sum_sub_distrib]; abel
  rw [h]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp only [dc_d, smul_ite, smul_zero, sum_ite_eq', mem_univ, if_true]
theorem HB.comm_c (u : Λ) : M.H * cB u - cB u * M.H = ∑ y, (M.t u y : ℂ) • (Zz u * cB y) := by
  have h : M.H * cB u - cB u * M.H = -∑ x, ∑ y, (M.t x y : ℂ) • (dB x * cB y * cB u - cB u * (dB x * cB y)) := by
    simp only [HB.H, neg_mul, mul_neg, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, smul_sub, sum_sub_distrib]; abel
  rw [h, sum_eq_single u, ← sum_neg_distrib]
  · exact sum_congr rfl fun y _ => by rw [dc_c, if_pos rfl, smul_neg, neg_neg]
  · intro x _ hx; exact sum_eq_zero fun y _ => by rw [dc_c, if_neg hx, smul_zero]
  · simp

/-- `∑ w_x a*_x` and `∑ conj(w_x) a_x`. -/
noncomputable def Dw (w : Λ → ℂ) : Module.End ℂ (Hc Λ) := ∑ x, w x • dB x
noncomputable def Cw (w : Λ → ℂ) : Module.End ℂ (Hc Λ) := ∑ x, conj (w x) • cB x
theorem Dw_adj (w : Λ → ℂ) (f g : Hc Λ) : ⟪Dw w f, g⟫_ℂ = ⟪f, Cw w g⟫_ℂ := by
  simp only [Dw, Cw, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hadj]
theorem Cw_adj (w : Λ → ℂ) (f g : Hc Λ) : ⟪Cw w f, g⟫_ℂ = ⟪f, Dw w g⟫_ℂ := by
  rw [← inner_conj_symm, ← Dw_adj, inner_conj_symm]

/-- The double commutator. -/
theorem HB.double (w : Λ → ℂ) : Cw w * (M.H * Dw w - Dw w * M.H) - (M.H * Dw w - Dw w * M.H) * Cw w
    = ∑ x, ∑ u, ((M.t x u : ℂ) * (2 * (conj (w u) * w u))) • (dB x * cB u) - ∑ x, ∑ u, ((M.t x u : ℂ) * (conj (w x) * w u)) • (Zz x * Zz u) := by
  have h1 : M.H * Dw w - Dw w * M.H = -∑ x, ∑ u, ((M.t x u : ℂ) * w u) • (dB x * Zz u) := by
    have : M.H * Dw w - Dw w * M.H = ∑ u, w u • (M.H * dB u - dB u * M.H) := by
      simp only [Dw, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, smul_sub, sum_sub_distrib]
    rw [this]
    simp only [M.comm_d, smul_neg, sum_neg_distrib, smul_sum, smul_smul]
    rw [sum_comm]
    congr 1
    exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => by rw [mul_comm]
  have h2 : ∀ x u, ((M.t x u : ℂ) * w u) • (Cw w * (dB x * Zz u) - dB x * Zz u * Cw w)
      = ((M.t x u : ℂ) * (conj (w x) * w u)) • (Zz x * Zz u) - ((M.t x u : ℂ) * (2 * (conj (w u) * w u))) • (dB x * cB u) := fun x u => by
    rcases eq_or_ne x u with h | h
    · subst h; rw [M.diag]; simp
    · have h3 : Cw w * (dB x * Zz u) - dB x * Zz u * Cw w = ∑ v, conj (w v) • (cB v * (dB x * Zz u) - dB x * Zz u * cB v) := by
        simp only [Cw, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, smul_sub, sum_sub_distrib]
      rw [h3]
      simp only [c_dZ h, smul_sub, smul_ite, smul_zero, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
      module
  rw [h1, mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub]
  have h3 : ∀ A : Module.End ℂ (Hc Λ), A * (∑ x, ∑ u, ((M.t x u : ℂ) * w u) • (dB x * Zz u)) = ∑ x, ∑ u, ((M.t x u : ℂ) * w u) • (A * (dB x * Zz u)) :=
    fun A => by simp only [mul_sum, mul_smul_comm]
  have h4 : ∀ A : Module.End ℂ (Hc Λ), (∑ x, ∑ u, ((M.t x u : ℂ) * w u) • (dB x * Zz u)) * A = ∑ x, ∑ u, ((M.t x u : ℂ) * w u) • (dB x * Zz u * A) :=
    fun A => by simp only [sum_mul, smul_mul_assoc]
  rw [h3, h4, ← neg_sub, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_neg_distrib]
  exact sum_congr rfl fun u _ => by rw [← smul_sub, h2]; abel

/-- **Sum rule** for the excitation energies. -/
theorem HB.sum_rule {e : ℝ} {ψ : Hc Λ} (hE : M.H ψ = (e : ℂ) • ψ) (w : Λ → ℂ) :
    (en M.H (Dw w ψ) - e * ‖Dw w ψ‖ ^ 2) + (en M.H (Cw w ψ) - e * ‖Cw w ψ‖ ^ 2)
      = (⟪ψ, (∑ x, ∑ u, ((M.t x u : ℂ) * (2 * (conj (w u) * w u))) • (dB x * cB u)
          - ∑ x, ∑ u, ((M.t x u : ℂ) * (conj (w x) * w u)) • (Zz x * Zz u) : Module.End ℂ (Hc Λ)) ψ⟫_ℂ).re := by
  have n : ∀ f : Hc Λ, ‖f‖ ^ 2 = (⟪f, f⟫_ℂ).re := fun f => by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h1 : (e : ℂ) * ⟪Dw w ψ, Dw w ψ⟫_ℂ = ⟪ψ, Cw w (Dw w (M.H ψ))⟫_ℂ := by rw [hE, map_smul, map_smul, inner_smul_right, Dw_adj]
  have h2 : (e : ℂ) * ⟪Cw w ψ, Cw w ψ⟫_ℂ = ⟪ψ, M.H (Dw w (Cw w ψ))⟫_ℂ := by
    rw [← M.H_sym, hE, inner_smul_left, Complex.conj_ofReal, Cw_adj]
  rw [n, n, en, en, ← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul, h1, h2, Dw_adj, Cw_adj, ← M.double, ← Complex.sub_re, ← Complex.sub_re,
    ← Complex.add_re, ← inner_sub_right, ← inner_sub_right, ← inner_add_right]
  congr 2
  simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub]
  abel

theorem Dw_mem {N : ℕ} {f : Hc Λ} (hf : f ∈ hs Λ N) (w : Λ → ℂ) : Dw w f ∈ hs Λ (N + 1) := by
  simp only [Dw, LinearMap.sum_apply, LinearMap.smul_apply]
  exact (hs Λ (N + 1)).sum_mem fun x _ => (hs Λ (N + 1)).smul_mem _ (dB_mem hf x)
theorem cB_mem' {N : ℕ} (h1 : 1 ≤ N) {f : Hc Λ} (hf : f ∈ hs Λ N) (x : Λ) : cB x f ∈ hs Λ (N - 1) :=
  cB_mem (by rwa [Nat.sub_add_cancel h1]) x
theorem Cw_mem {N : ℕ} (h1 : 1 ≤ N) {f : Hc Λ} (hf : f ∈ hs Λ N) (w : Λ → ℂ) : Cw w f ∈ hs Λ (N - 1) := by
  simp only [Cw, LinearMap.sum_apply, LinearMap.smul_apply]
  exact (hs Λ (N - 1)).sum_mem fun x _ => (hs Λ (N - 1)).smul_mem _ (cB_mem' h1 hf x)

omit [DecidableEq Λ] in
theorem hc_nsq (f : Hc Λ) : ‖f‖ ^ 2 = (⟪f, f⟫_ℂ).re := by rw [inner_self_eq_norm_sq_to_K]; norm_cast

omit [DecidableEq Λ] in
theorem hc_self (f : Hc Λ) : ⟪f, f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast

omit [Fintype Λ] in
theorem num_ap (x : Λ) (f : Hc Λ) (s : Finset Λ) : dB x (cB x f) s = if x ∈ s then f s else 0 := by
  rw [dB_ap, cB_ap]; split_ifs with h h1
  · exact absurd h1 (notMem_erase x s)
  · rw [insert_erase h]
  · rfl
theorem num_sum {N : ℕ} {f : Hc Λ} (hf : f ∈ hs Λ N) : ∑ x, dB x (cB x f) = (N : ℂ) • f := hc_ext fun s => by
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [num_ap, PiLp.smul_apply, smul_eq_mul]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  by_cases h : #s = N
  · rw [← h]; simp
  · rw [hf s h]; simp
theorem num_norm {N : ℕ} {f : Hc Λ} (hf : f ∈ hs Λ N) (h1 : ‖f‖ = 1) : ∑ x, ‖cB x f‖ ^ 2 = N := by
  have n : ∀ f : Hc Λ, ‖f‖ ^ 2 = (⟪f, f⟫_ℂ).re := fun f => by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : ⟪f, ∑ x, dB x (cB x f)⟫_ℂ = N := by
    rw [num_sum hf, inner_smul_right, inner_self_eq_norm_sq_to_K, h1]; simp
  rw [inner_sum] at h2
  have h3 := congrArg Complex.re h2
  rw [Complex.re_sum, Complex.natCast_re] at h3
  rw [← h3]; exact sum_congr rfl fun x _ => by rw [n, hadj']

theorem HB.en_eq (f : Hc Λ) : en M.H f = -∑ x, ∑ y, M.t x y * (⟪cB x f, cB y f⟫_ℂ).re := by
  rw [en, M.H_inner, Complex.neg_re, Complex.re_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [Complex.re_sum]; exact sum_congr rfl fun y _ => by rw [Complex.re_ofReal_mul]

/-- **Lower bound on the chemical potential.** -/
theorem HB.chem {N : ℕ} (h1 : 1 ≤ N) (hN : N ≤ Fintype.card Λ) {ψ : Hc Λ} (h : M.GS N ψ) : M.E N ≤ N * (M.E N - M.E (N - 1)) := by
  have hn := num_norm h.mem h.norm
  have h2 : M.E (N - 1) * N ≤ ∑ x, en M.H (cB x ψ) := by
    rw [← hn, mul_sum]; exact sum_le_sum fun x _ => M.E_le (by omega) _ (cB_mem' h1 h.mem x)
  have h3 : ∀ x, en M.H (cB x ψ) = M.E N * ‖cB x ψ‖ ^ 2 + ∑ y, M.t x y * (⟪cB x ψ, cB y ψ⟫_ℂ).re := fun x => by
    have e1 : M.H (cB x ψ) = (M.E N : ℂ) • cB x ψ + ∑ y, (M.t x y : ℂ) • Zz x (cB y ψ) := by
      have := LinearMap.congr_fun (M.comm_c x) ψ
      simp only [LinearMap.sub_apply, Module.End.mul_apply, h.eig, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at this
      rw [← this]; abel
    have e2 : ∀ g, ⟪cB x ψ, Zz x g⟫_ℂ = ⟪cB x ψ, g⟫_ℂ := fun g => by
      have : ⟪cB x ψ, Zz x g⟫_ℂ = ⟪(Zz x * cB x : Module.End ℂ (Hc Λ)) ψ, g⟫_ℂ := by
        simp only [Zz, LinearMap.sub_apply, Module.End.mul_apply, inner_sub_left, inner_sub_right, hadj, hadj']
      rw [this, Zc]
    rw [en, e1, inner_add_right, inner_smul_right, inner_sum, Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum, inner_self_eq_norm_sq_to_K]
    congr 1
    · norm_cast
    · exact sum_congr rfl fun y _ => by rw [inner_smul_right, e2, Complex.re_ofReal_mul]
  have h4 : en M.H ψ = M.E N := by rw [en_eig h.eig, h.norm]; ring
  rw [sum_congr rfl fun x _ => h3 x, sum_add_distrib, ← mul_sum, hn] at h2
  rw [M.en_eq] at h4
  linarith

/-- **Upper bound on the energy**: the state with equal amplitudes. -/
theorem HB.E_unif {N : ℕ} (h1 : 1 ≤ N) (hN : N ≤ Fintype.card Λ) :
    M.E N * (Fintype.card Λ).choose N ≤ -((∑ x, ∑ y, M.t x y) * (Fintype.card Λ - 2).choose (N - 1)) := by
  let f : Hc Λ := WithLp.toLp 2 fun s => if #s = N then 1 else 0
  have hf : f ∈ hs Λ N := fun s hs => if_neg hs
  have n1 : ‖f‖ ^ 2 = (Fintype.card Λ).choose N := by
    have : ⟪f, f⟫_ℂ = ∑ s, if s ∈ powersetCard N (univ : Finset Λ) then (1 : ℂ) else 0 := by
      rw [hc_inner]
      refine sum_congr rfl fun s _ => ?_
      by_cases h : #s = N
      · rw [if_pos (mem_powersetCard.mpr ⟨subset_univ _, h⟩), show f s = 1 from if_pos h]; simp
      · rw [if_neg fun h' => h (mem_powersetCard.mp h').2, show f s = 0 from if_neg h]; simp
    rw [hc_nsq, this, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one, card_powersetCard, card_univ, Complex.natCast_re]
  have n2 : ∀ x y, x ≠ y → (⟪cB x f, cB y f⟫_ℂ).re = (Fintype.card Λ - 2).choose (N - 1) := fun x y hxy => by
    have e1 : ⟪cB x f, cB y f⟫_ℂ = ∑ s, if s ∈ powersetCard (N - 1) ((univ.erase x).erase y) then (1 : ℂ) else 0 := by
      rw [hc_inner]
      refine sum_congr rfl fun s _ => ?_
      rw [cB_ap, cB_ap]
      by_cases hx : x ∈ s
      · rw [if_pos hx, if_neg fun h => absurd ((mem_powersetCard.mp h).1 hx) (by simp)]; simp
      by_cases hy : y ∈ s
      · rw [if_pos hy, if_neg fun h => absurd ((mem_powersetCard.mp h).1 hy) (by simp)]; simp
      have h2 : s ⊆ (univ.erase x).erase y := fun z hz => by
        simp only [mem_erase, mem_univ, and_true]; exact ⟨fun h => hy (h ▸ hz), fun h => hx (h ▸ hz)⟩
      rw [if_neg hx, if_neg hy]
      show conj (if #(insert x s) = N then (1 : ℂ) else 0) * (if #(insert y s) = N then (1 : ℂ) else 0) = _
      rw [card_insert_of_notMem hx, card_insert_of_notMem hy]
      by_cases h3 : #s + 1 = N
      · rw [if_pos h3, if_pos (mem_powersetCard.mpr ⟨h2, by omega⟩)]; simp
      · rw [if_neg h3, if_neg fun h => h3 (by have := (mem_powersetCard.mp h).2; omega)]; simp
    rw [e1, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one, card_powersetCard, card_erase_of_mem (by simp [hxy.symm]),
      card_erase_of_mem (mem_univ x), card_univ, Complex.natCast_re]; rfl
  have h2 := M.E_le hN f hf
  rw [n1, M.en_eq] at h2
  refine h2.trans (le_of_eq ?_)
  rw [sum_mul]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rcases eq_or_ne x y with h | h
  · subst h; rw [M.diag, zero_mul, zero_mul]
  · rw [n2 x y h]
end BoseHubbard
