/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import BoseHubbard.Convexity

/-!
# The exchange of the two copies, and the sign of `ψ ⊗ ψ` in the folded basis

In the folded basis the exchange of the copies multiplies the amplitude of `m` by `(-1) ^ (number of M-particles)` (`co_rot_sw`). So `ψ ⊗ ψ` has
only even, and `f ⊗ g - g ⊗ f` only odd numbers of `M`-particles. The ground state `ψ ⊗ ψ` has, up to one common phase, nonnegative amplitudes in
the folded basis (`BH.fold_nonneg`).

The two-copy fold and the opposite phases are due to K. Misaki; the fold for bosons with on-site repulsion, which is used here, is due to I. D'Ambrosio.
-/

namespace BoseHubbard
open Finset Sum
open scoped ComplexConjugate InnerProductSpace

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The exchange of the copies. -/
noncomputable def sw : Two Λ →ₗ[ℂ] Two Λ :=
  (MvPolynomial.rename Sum.swap : MvPolynomial (Λ ⊕ Λ) ℂ →ₐ[ℂ] MvPolynomial (Λ ⊕ Λ) ℂ).toLinearMap

omit [Fintype Λ] [DecidableEq Λ] in
theorem sw_d (i : Λ ⊕ Λ) (f : Two Λ) : sw (dF i f) = dF i.swap (sw f) := by
  have h : sw (dF i f) = (MvPolynomial.rename Sum.swap (MvPolynomial.X i) * (show MvPolynomial (Λ ⊕ Λ) ℂ from sw f) : MvPolynomial (Λ ⊕ Λ) ℂ) :=
    map_mul (MvPolynomial.rename Sum.swap : MvPolynomial (Λ ⊕ Λ) ℂ →ₐ[ℂ] MvPolynomial (Λ ⊕ Λ) ℂ) _ _
  rw [h, MvPolynomial.rename_X]; rfl

omit [Fintype Λ] [DecidableEq Λ] in
theorem sw_vac : sw (vac : Two Λ) = vac :=
  (congrArg (MvPolynomial.rename Sum.swap : MvPolynomial (Λ ⊕ Λ) ℂ →ₐ[ℂ] MvPolynomial (Λ ⊕ Λ) ℂ) MvPolynomial.C_1).trans
    ((map_one _).trans MvPolynomial.C_1.symm)

omit [Fintype Λ] [DecidableEq Λ] in
theorem sw_tens (f g : Fock Λ) : sw (tens f g) = tens g f := by
  have h : ∀ p q : MvPolynomial Λ ℂ, (MvPolynomial.rename Sum.swap (MvPolynomial.rename inl p * MvPolynomial.rename inr q) : MvPolynomial (Λ ⊕ Λ) ℂ)
      = MvPolynomial.rename inl q * MvPolynomial.rename inr p := by
    intro p q
    rw [map_mul, MvPolynomial.rename_rename, MvPolynomial.rename_rename, mul_comm]
    rfl
  exact h f g

omit [DecidableEq Λ] in
theorem nR_add (a b : Λ ⊕ Λ →₀ ℕ) : nR (a + b) = nR a + nR b := by simp [nR, sum_add_distrib]

theorem nR_inl (x : Λ) : nR (Finsupp.single (inl x) 1 : Λ ⊕ Λ →₀ ℕ) = 0 := by simp [nR]
theorem nR_inr (x : Λ) : nR (Finsupp.single (inr x) 1 : Λ ⊕ Λ →₀ ℕ) = 1 := by simp [nR, Finsupp.single_apply]

/-- `dF i` moves the sign `(-1) ^ nR` along. -/
theorem sgn_d (i : Λ ⊕ Λ) (f g : Two Λ) (h : ∀ m, co m g = (-1) ^ nR m * co m f) (m : Λ ⊕ Λ →₀ ℕ) :
    co m (dF i g) = (-1) ^ (nR (Finsupp.single i 1 : Λ ⊕ Λ →₀ ℕ)) * ((-1) ^ nR m * co m (dF i f)) := by
  rw [co_d, co_d]
  split_ifs with hm
  · simp
  · have h1 : m = (m - Finsupp.single i 1) + Finsupp.single i 1 :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hm))).symm
    have h2 : nR m = nR (m - Finsupp.single i 1) + nR (Finsupp.single i 1 : Λ ⊕ Λ →₀ ℕ) := by
      conv_lhs => rw [h1]
      rw [nR_add]
    rw [h, h2, pow_add]
    have h3 : ((-1 : ℂ) ^ nR (Finsupp.single i 1 : Λ ⊕ Λ →₀ ℕ)) * (-1) ^ nR (Finsupp.single i 1 : Λ ⊕ Λ →₀ ℕ) = 1 := by
      rw [← mul_pow]; simp
    linear_combination -(-1 : ℂ) ^ nR (m - Finsupp.single i 1) * co (m - Finsupp.single i 1) f * h3

/-- **The exchange of the copies is `(-1) ^ (number of M-particles)` in the folded basis.** -/
theorem co_rot_sw (f : Two Λ) : ∀ m, co m (rot (sw f)) = (-1) ^ nR m * co m (rot f) := by
  induction f using fock_induction with
  | h0 =>
    intro m
    have h1 : co m (vac : Two Λ) = if m = 0 then 1 else 0 := by
      refine (MvPolynomial.coeff_C m (1 : ℂ)).trans ?_
      simp only [eq_comm]
    rw [sw_vac, rot_vac, h1]
    split_ifs with h
    · subst h; simp [nR]
    · simp
  | hs r f hf => intro m; rw [map_smul, map_smul, map_smul, map_smul, map_smul, hf]; simp only [smul_eq_mul]; ring
  | ha f g hf hg => intro m; rw [map_add, map_add, map_add, map_add, map_add, hf, hg]; ring
  | hd i f hf =>
    intro m
    have e1 := fun x => sgn_d (inl x) (rot f) (rot (sw f)) hf m
    have e2 := fun x => sgn_d (inr x) (rot f) (rot (sw f)) hf m
    simp only [nR_inl, nR_inr, pow_zero, pow_one, one_mul] at e1 e2
    rw [sw_d, rot_d, rot_d]
    rcases i with x | x <;>
      simp only [Sum.swap_inl, Sum.swap_inr, rd, rt, Sum.elim_inl, Sum.elim_inr, Function.comp, LinearMap.smul_apply, LinearMap.add_apply,
        map_smul, map_add, smul_eq_mul, e1, e2] <;> ring

theorem rot_even {f : Two Λ} (h : sw f = f) (m) (hm : Odd (nR m)) : co m (rot f) = 0 := by
  have h1 := co_rot_sw f m
  rw [h, hm.neg_one_pow] at h1
  linear_combination (1 / 2 : ℂ) * h1

theorem rot_odd {f : Two Λ} (h : sw f = -f) (m) (hm : Even (nR m)) : co m (rot f) = 0 := by
  have h1 := co_rot_sw f m
  rw [h, hm.neg_one_pow, map_neg, map_neg] at h1
  linear_combination -(1 / 2 : ℂ) * h1

omit [DecidableEq Λ] in
theorem bi_T2 {N : ℕ} {f : Two Λ} (h : f ∈ sec (bi N N)) : f ∈ sec (T2 N) := fun m hm => h m fun h1 => hm (by
  have h2 := h1.1; have h3 := h1.2
  show nL m + nR m = 2 * N
  omega)

variable (M : BH Λ)

/-- A normalised or zero ground state of `N` bosons. -/
theorem BH.K_tens_ground {N : ℕ} {ψ : Fock Λ} (hE : M.H ψ = (M.E N : ℂ) • ψ) :
    M.K (tens ψ ψ) = ((2 * M.E N : ℝ) : ℂ) • tens ψ ψ := by
  rw [M.K_tens, hE, tens, tens, tens, map_smul, map_smul, LinearMap.smul_apply]
  push_cast
  module

/-- **The amplitudes of `ψ ⊗ ψ` in the folded basis are nonnegative, up to one common phase.** -/
theorem BH.fold_nonneg [Nonempty Λ] (hu : ∃ x, 0 < M.u x) {N : ℕ} {ψ : Fock Λ} (hψ : ψ ∈ particles Λ N)
    (hE : M.H ψ = (M.E N : ℂ) • ψ) : ∃ r : ℂ, ‖r‖ = 1 ∧ ab (rot (tens ψ ψ)) = r • rot (tens ψ ψ) := by
  set G := rot (tens ψ ψ) with hG
  by_cases hG0 : G = 0
  · exact ⟨1, by simp, ext_co fun m => by rw [co_ab, map_smul, hG0]; simp⟩
  obtain ⟨x0, hx0⟩ := hu
  have hT : G ∈ sec (T2 N) := rot_T2 (bi_T2 (tens_mem hψ hψ))
  have hS : G ∈ sec (Se N) := fun m hm => by
    by_cases h1 : Even (nR m)
    · exact hT m fun h2 => hm ⟨h2, h1⟩
    · exact rot_even (sw_tens ψ ψ) m (Nat.not_even_iff_odd.mp h1)
  have hKG : M.Kz (fun _ _ => 1) G = ((2 * M.E N : ℝ) : ℂ) • G := by
    rw [hG, ← M.rot_K, M.K_tens_ground hE, map_smul]
  have hpos : ∀ g ∈ sec (Se N), 2 * M.E N * ‖g‖ ^ 2 ≤ en (M.Kz fun _ _ => 1) g := fun g hg =>
    M.phase ⟨x0, hx0⟩ (fun _ _ => by simp) N fun m hm => hg m fun h => hm h.1
  have hB := M.maj_B (z := fun _ _ => 1) (fun _ _ => by simp)
  have hKa : M.Kz (fun _ _ => 1) (ab G) = ((2 * M.E N : ℝ) : ℂ) • ab G :=
    (zero_of_min (M.inv_Se N) (M.split_Kz _) hB hpos hS (en_eig hKG).le).1
  have hne := fun g hg h0 hE => M.even_ne_zero hx0 (N := N) (e := 2 * M.E N) hpos (g := g) hg h0 hE
  obtain ⟨m0, hm0⟩ : ∃ m, co m G ≠ 0 := by
    by_contra h
    push Not at h
    exact hG0 (ext_co fun m => by rw [h m, map_zero])
  have hm0S : m0 ∈ (Se N : Set (Λ ⊕ Λ →₀ ℕ)) := by_contra fun h => hm0 (hS m0 h)
  refine ⟨co m0 (ab G) / co m0 G, ?_, ?_⟩
  · rw [co_ab, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hm0)]
  · by_contra h
    refine hne _ ((sec (Se N)).sub_mem (ab_mem hS) ((sec (Se N)).smul_mem _ hS)) (sub_ne_zero.mpr h) ?_ m0 hm0S ?_
    · rw [map_sub, map_smul, hKa, hKG, smul_sub, smul_comm]
    · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hm0, sub_self]

/-- Two states in different sectors of a charge are orthogonal. -/
theorem inner_sec_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤ} {j k : ℤ} (h : j ≠ k) {f g : Fock ι}
    (hf : f ∈ sec {m | ch s m = j}) (hg : g ∈ sec {m | ch s m = k}) : ⟪f, g⟫_ℂ = 0 := by
  rw [inner_eq f g (s := sup f) fun m hm => notMem_sup.mp hm]
  refine sum_eq_zero fun m _ => ?_
  by_cases h1 : ch s m = j
  · rw [hg m fun h2 => h (h1.symm.trans h2)]; simp
  · rw [hf m h1]; simp

end BoseHubbard
