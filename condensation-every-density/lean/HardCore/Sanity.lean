/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import HardCore.Main

/-!
# Tests of the definitions

* `car`, `cc`: at one site `a_x a*_x + a*_x a_x = 1` and `a_x a_x = 0`: hard cores.
* `ham_one`: for one boson the matrix element of `Ham` between the sites `y` and `x` is `-1` for nearest neighbours and `0` otherwise.
* `exists_ground`: for `L ≥ 3` and every `N ≤ L³` there is a ground state, so the theorem is not empty.
* `cond_vac`: without bosons the condensate is `0`, and so is the lower bound. `cond_le`: the condensate is at most the density.
* `cond_single`: a state with bosons at fixed places has `cond = N / V²`.
* `fails_without_hopping`: the statement is false for every constant `c > 0` if the hopping is left out, so that every state has the same energy.
-/

open Finset
open scoped ComplexConjugate InnerProductSpace

namespace HardCore
open BoseHubbard

theorem car {V : Type*} [DecidableEq V] (x : V) (f : Finset V → ℂ) : ann x (cre x f) + cre x (ann x f) = f := funext fun s => by
  simp only [Pi.add_apply, ann, cre]
  by_cases h : x ∈ s
  · simp [h, insert_erase h]
  · simp [h]
theorem cc {V : Type*} [DecidableEq V] (x : V) (f : Finset V → ℂ) : ann x (ann x f) = 0 := funext fun s => by simp [ann]

section single
variable {V : Type*} [Fintype V] [DecidableEq V] (t : Finset V)
theorem single_has : Has #t (Pi.single t 1 : Finset V → ℂ) := fun s hs => by
  by_contra h
  exact hs (Pi.single_eq_of_ne (fun h' => h (by rw [h'])) _)
theorem single_ip (f : Finset V → ℂ) : ip (Pi.single t 1) f = f t := by
  rw [ip, sum_eq_single t]
  · simp
  · intro s _ hs; rw [Pi.single_eq_of_ne hs]; simp
  · simp
end single

variable {L : ℕ} [NeZero L]

open Classical in
theorem ham_one (x y : Site L) (hL : 3 ≤ L) : Ham (Pi.single {y} 1) {x} = if Nbr x y then -1 else 0 := by
  have e : ∀ a b : Site L, cre a (ann b (Pi.single {y} 1)) {x} = if a = x ∧ b = y then (1 : ℂ) else 0 := fun a b => by
    simp only [cre, ann, mem_singleton]
    by_cases h : a = x
    · subst h
      by_cases h2 : b = y
      · subst h2; simp
      · simp [h2, Pi.single_apply]
    · simp [h]
  simp only [Ham, e]
  rw [sum_eq_single x, sum_eq_single y]
  · simp only [and_self, if_true]; split_ifs <;> simp
  · intro b _ hb; simp [hb]
  · simp
  · intro a _ ha; exact sum_eq_zero fun b _ => by simp [ha]
  · simp

theorem exists_ground (hL : 3 ≤ L) {N : ℕ} (hN : N ≤ L ^ 3) : ∃ ψ : Finset (Site L) → ℂ, IsGround N ψ := by
  haveI : Nonempty (Tor 3 L) := ⟨0⟩
  have hN' : N ≤ Fintype.card (Tor 3 L) := by rwa [card_tor]
  obtain ⟨φ, -, -, -, -, hφ, -⟩ := (xy hL).limit hN'
  refine ⟨fun s => φ s, fun s hs => by_contra fun h0 => hs (hφ.mem s h0), ?_, fun f hf h1 => ?_⟩
  · rw [ip_vec]; show ⟪φ, φ⟫_ℂ = 1; rw [hc_self, hφ.norm]; norm_num
  · rw [ip_vec, ip_vec, ham_vec hL, ham_vec hL]
    have h3 : en (xy hL).H φ = (xy hL).E N := by rw [en_eig hφ.eig, hφ.norm]; ring
    have h4 := (xy hL).E_le hN' (vec f) (fun s hs => by_contra fun h0 => hs (hf s h0))
    have h5 : ‖vec f‖ ^ 2 = 1 := by rw [ip_vec, hc_self] at h1; exact_mod_cast h1
    rw [h5, mul_one] at h4
    exact h3.le.trans h4

theorem cond_vac {ψ : Finset (Site L) → ℂ} (h : Has 0 ψ) : cond ψ = 0 := by
  have e : ∀ x y : Site L, cre x (ann y ψ) = 0 := fun x y => funext fun s => by
    simp only [cre, ann, Pi.zero_apply]
    split_ifs
    · rfl
    · by_contra h1; have := h _ h1; simp at this
    · rfl
  simp [cond, e, ip]

/-- The condensate is at most the density, for every state of `N` bosons. -/
theorem cond_le {N : ℕ} {ψ : Finset (Site L) → ℂ} (h : Has N ψ) (h1 : ip ψ ψ = 1) : cond ψ ≤ N / (L : ℝ) ^ 3 := by
  have hV := Lp3 (L := L)
  have t := num_total h h1
  have e : ∀ x y : Site L, ip ψ (cre x (ann y ψ)) = ⟪cB x (vec ψ), cB y (vec ψ)⟫_ℂ := fun x y => by rw [ip_vec, hop_vec, ← hadj']
  simp only [e, hc_self] at t
  have t' : ∑ x : Site L, ‖cB x (vec ψ)‖ ^ 2 = N := by exact_mod_cast t
  have b : (∑ x, ∑ y, ip ψ (cre x (ann y ψ))).re ≤ (L : ℝ) ^ 3 * N := by
    rw [Complex.re_sum]
    have c : ∀ x y : Site L, (ip ψ (cre x (ann y ψ))).re ≤ (‖cB x (vec ψ)‖ ^ 2 + ‖cB y (vec ψ)‖ ^ 2) / 2 := fun x y => by
      rw [e]
      have := re_inner_le_norm (𝕜 := ℂ) (cB x (vec ψ)) (cB y (vec ψ))
      have h2 : (⟪cB x (vec ψ), cB y (vec ψ)⟫_ℂ).re ≤ ‖cB x (vec ψ)‖ * ‖cB y (vec ψ)‖ := this
      nlinarith [sq_nonneg (‖cB x (vec ψ)‖ - ‖cB y (vec ψ)‖)]
    refine (sum_le_sum fun x _ => (Complex.re_sum _ _).le.trans (sum_le_sum fun y _ => c x y)).trans (le_of_eq ?_)
    simp only [← sum_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_sum, t', card_site]; push_cast; ring
  rw [cond, div_le_div_iff₀ (by positivity) hV]
  nlinarith

theorem cond_single (t : Finset (Site L)) : cond (Pi.single t 1) = #t / ((L : ℝ) ^ 3) ^ 2 := by
  have e : ∀ x y : Site L, ip (Pi.single t 1) (cre x (ann y (Pi.single t 1))) = if x = y then (if x ∈ t then 1 else 0) else 0 := fun x y => by
    rw [single_ip]
    simp only [cre, ann]
    by_cases hx : x ∈ t
    · by_cases hxy : x = y
      · subst hxy; simp [hx, insert_erase hx]
      · have : insert y (t.erase x) ≠ t := fun h => by
          have := h ▸ hx; simp [hxy] at this
        simp [hx, hxy, Pi.single_apply, this]
    · simp [hx]
  simp only [cond, e, sum_ite_eq, mem_univ, if_true]
  congr 1
  rw [← sum_filter]; simp

/-- The statement for the zero Hamiltonian: every normalised state is a ground state. -/
theorem fails_without_hopping (c : ℝ) (hc : 0 < c) : ¬ ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ N : ℕ,
    δ ≤ (N / (L : ℝ) ^ 3) * (1 - N / (L : ℝ) ^ 3) → ∀ ψ : Finset (Site L) → ℂ, Has N ψ → ip ψ ψ = 1 →
      c * ((N / (L : ℝ) ^ 3) * (1 - N / (L : ℝ) ^ 3)) ≤ cond ψ := by
  intro h
  obtain ⟨L₀, h1⟩ := h (1 / 4) (by norm_num)
  let k := L₀ + ⌈1 / c⌉₊ + 1
  haveI : NeZero (2 * k) := ⟨by omega⟩
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hkc : 1 / c < k := (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : ⌈1 / c⌉₊ < k))
  obtain ⟨t, -, ht⟩ := exists_subset_card_eq (s := (univ : Finset (Site (2 * k)))) (n := 4 * k ^ 3) (by
    rw [card_univ, card_site, mul_pow]; exact Nat.mul_le_mul_right _ (by norm_num))
  have e : ((4 * k ^ 3 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) ^ 3 = 1 / 2 := by push_cast; field_simp; norm_num
  have h2 := h1 (2 * k) (by omega) (4 * k ^ 3) (by rw [e]; norm_num) (Pi.single t 1) (by rw [← ht]; exact single_has t) (by rw [single_ip]; simp)
  rw [cond_single, ht, e, sq (((2 * k : ℕ) : ℝ) ^ 3), ← div_div, e, le_div_iff₀ (by positivity)] at h2
  rw [div_lt_iff₀ hc] at hkc
  have h3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith [sq_nonneg ((k : ℝ) - 1), sq_nonneg (k : ℝ)]
  push_cast at h2
  nlinarith [mul_le_mul_of_nonneg_left h3 hc.le]
end HardCore
