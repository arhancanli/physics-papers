/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import XYTwist.Torus
import XYTwist.Measure

/-!
# The master inequality: (5.5) in Remark 5.2 of the paper

`Modes A`: an orthonormal basis `u_j` of `ℂ^Λ` that diagonalises the covariant gradient: `∑_b |v_x - e^{iA_b} v_y|² = ∑_j l_j |⟨u_j, v⟩|²`.
`occ ψ j = n_j = ½ ⟨d_j* d_j + d_j d_j*⟩`, `d_j = ∑_x conj (u_j x) S⁻_x`.
`master`: for every normalised state, every measurement `I` with constants `c`, `r`, and all real `t_j`:
`E(0) + ∑_j l_j [2 t_j (c (n_j - ½) + ½) - t_j² (n_j - ½ + r)] ≤ c² ⟨H_A⟩`.
This takes the place of Propositions 4.1 and 5.1 of the paper; there is no remainder term.
-/

open Matrix Finset
open scoped ComplexConjugate

namespace XYT
variable {d L : ℕ} [NeZero L]

/-- An orthonormal basis that diagonalises the covariant gradient. -/
structure Modes (A : Bond d L → ℝ) (J : Type) [Fintype J] [DecidableEq J] where
  u : J → Site d L → ℂ
  l : J → ℝ
  orth : ∀ i j, ∑ x, conj (u i x) * u j x = if i = j then 1 else 0
  diag : ∀ v w : Site d L → ℂ, ∑ b : Bond d L, conj (v b.1 - Complex.exp (Complex.I * A b) * v (tip b)) * (w b.1 - Complex.exp (Complex.I * A b) * w (tip b))
    = ∑ j, (l j : ℂ) * (conj (∑ x, conj (u j x) * v x) * ∑ x, conj (u j x) * w x)

namespace Modes
variable {A : Bond d L → ℝ} {J : Type} [Fintype J] [DecidableEq J] (m : Modes A J)

/-- `d_j`. -/
noncomputable def dm (j : J) : Op (Site d L) := ∑ x, conj (m.u j x) • S x
/-- The occupation number `n_j` of the mode `j`. -/
noncomputable def occ (ψ : Cfg (Site d L) → ℂ) (j : J) : ℝ := (nrm (m.dm j *ᵥ ψ) + nrm ((m.dm j)ᴴ *ᵥ ψ)) / 2

theorem occ_nonneg (ψ : Cfg (Site d L) → ℂ) (j : J) : 0 ≤ m.occ ψ j :=
  div_nonneg (add_nonneg (nrm_nonneg _) (nrm_nonneg _)) (by norm_num)

theorem nrm_mulVec {Λ : Type} [Fintype Λ] [DecidableEq Λ] (X : Op Λ) (ψ : Cfg Λ → ℂ) : (nrm (X *ᵥ ψ) : ℂ) = ev ψ (Xᴴ * X) := by
  rw [← ev_one]; unfold ev; rw [one_mulVec, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

/-- `n_j` from the one-body density matrix. -/
theorem occ_eq {ψ : Cfg (Site d L) → ℂ} (hψ : nrm ψ = 1) (j : J) :
    (m.occ ψ j : ℂ) = ∑ x, ∑ y, m.u j x * conj (m.u j y) * (if x = y then 1 / 2 else ev ψ ((S x)ᴴ * S y)) := by
  have hH : (m.dm j)ᴴ = ∑ x, m.u j x • (S x)ᴴ := by
    unfold dm; rw [conjTranspose_sum]
    exact sum_congr rfl fun x _ => by rw [conjTranspose_smul, RCLike.star_def, Complex.conj_conj]
  have h1 : (nrm (m.dm j *ᵥ ψ) : ℂ) = ∑ x, ∑ y, m.u j x * conj (m.u j y) * ev ψ ((S x)ᴴ * S y) := by
    rw [nrm_mulVec, hH, dm, Finset.sum_mul, ev_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ev_sum]
    exact sum_congr rfl fun y _ => by rw [smul_mul_smul_comm, ev_smul]
  have h2 : (nrm ((m.dm j)ᴴ *ᵥ ψ) : ℂ) = ∑ x, ∑ y, m.u j x * conj (m.u j y) * ev ψ (S y * (S x)ᴴ) := by
    rw [nrm_mulVec, conjTranspose_conjTranspose, hH, dm, Finset.mul_sum, ev_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, ev_sum]
    exact sum_congr rfl fun y _ => by rw [smul_mul_smul_comm, ev_smul, mul_comm (conj (m.u j y))]
  unfold occ
  push_cast
  rw [h1, h2, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib, sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_add, ← ev_add]
  by_cases h : x = y
  · subst h; rw [if_pos rfl, add_comm ((S x)ᴴ * S x), S_anti, ev_one, hψ]; push_cast; ring
  · rw [if_neg h, S_comm' (Ne.symm h), ev_add]; ring

theorem split_diag (j : J) (G : Site d L → Site d L → ℂ) (α β : ℂ) :
    ∑ x, ∑ y, m.u j x * conj (m.u j y) * (if x = y then α else β * G x y)
      = β * (∑ x, ∑ y, m.u j x * conj (m.u j y) * (if x = y then 1 / 2 else G x y)) + (α - β / 2) := by
  have h0 := m.orth j j
  rw [if_pos rfl] at h0
  have h1 : ∑ x, ∑ y, m.u j x * conj (m.u j y) * (if x = y then (α - β / 2) else 0) = α - β / 2 := by
    calc _ = ∑ x, (α - β / 2) * (conj (m.u j x) * m.u j x) := sum_congr rfl fun x _ => by
          rw [sum_eq_single x (fun y _ hy => by rw [if_neg (Ne.symm hy), mul_zero]) (by simp), if_pos rfl]; ring
      _ = _ := by rw [← mul_sum, h0, mul_one]
  rw [← h1, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

theorem expand (j : J) (g : J → ℂ) : ∑ x, conj (m.u j x) * ∑ i, g i * m.u i x = g j := by
  simp only [mul_sum]
  rw [sum_comm]
  calc _ = ∑ i, g i * (if j = i then 1 else 0) := sum_congr rfl fun i _ => by
        rw [← m.orth j i, mul_sum]; exact sum_congr rfl fun x _ => by ring
    _ = _ := by simp

/-- **The master inequality.** -/
theorem master (hL : Even L) {E₀ : ℝ} (h₀ : IsLowest (H (d := d) (L := L) 0) E₀) {ψ : Cfg (Site d L) → ℂ} (hψ : nrm ψ = 1)
    {Ω : Type} [Fintype Ω] (I : Instr Ω) (t : J → ℝ) :
    E₀ + ∑ j, m.l j * (2 * t j * (I.c * (m.occ ψ j - 1 / 2) + 1 / 2) - t j ^ 2 * (m.occ ψ j - 1 / 2 + I.r)) ≤ I.c ^ 2 * (ev ψ (H A)).re := by
  -- the estimate of the modes from the outcomes
  let ζh : J → (Site d L → Ω) → ℂ := fun j ω => ∑ y, conj (m.u j y) * I.ζ (ω y)
  let z : (Site d L → Ω) → Site d L → ℂ := fun ω x => ∑ j, (t j : ℂ) * ζh j ω * m.u j x
  let w : J → (Site d L → Ω) → ℂ := fun j ω => ∑ y, conj (m.u j y) * ev (I.K ω *ᵥ ψ) (S y)
  have hz : ∀ ω j, ∑ x, conj (m.u j x) * z ω x = t j * ζh j ω :=
    fun ω j => m.expand j fun i => (t i : ℂ) * ζh i ω
  -- Gaussian domination for every outcome
  have hω : ∀ ω, E₀ * nrm (I.K ω *ᵥ ψ) + ∑ j, m.l j * (2 * t j * (conj (ζh j ω) * w j ω).re
      - t j ^ 2 * (conj (ζh j ω) * ζh j ω * nrm (I.K ω *ᵥ ψ)).re) ≤ (ev (I.K ω *ᵥ ψ) (H A)).re := by
    intro ω
    have h1 := gd_ev hL h₀ A (fun b => z ω b.1 - Complex.exp (Complex.I * A b) * z ω (tip b)) (I.K ω *ᵥ ψ)
    refine le_trans (le_of_eq ?_) h1
    congr 1
    have e1 := congrArg Complex.re (m.diag (z ω) fun y => ev (I.K ω *ᵥ ψ) (S y))
    have e2 := congrArg Complex.re (m.diag (z ω) (z ω))
    simp only [hz] at e1 e2
    rw [Complex.re_sum, Complex.re_sum] at e1 e2
    have e3 : ∀ b : Bond d L, ev (I.K ω *ᵥ ψ) (D A b) = ev (I.K ω *ᵥ ψ) (S b.1) - Complex.exp (Complex.I * A b) * ev (I.K ω *ᵥ ψ) (S (tip b)) :=
      fun b => by rw [D, ev_sub, ev_smul]
    simp only [e3]
    rw [sum_sub_distrib, ← mul_sum, e1, ← sum_mul]
    have e4 : ∀ c : ℂ, Complex.normSq c = (conj c * c).re := fun c => by rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    simp only [e4]
    rw [e2, mul_sum, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [map_mul, Complex.conj_ofReal]
    rw [show (m.l j : ℂ) * (t j * conj (ζh j ω) * ∑ x, conj (m.u j x) * ev (I.K ω *ᵥ ψ) (S x)) = ((m.l j * t j : ℝ) : ℂ) * (conj (ζh j ω) * w j ω) by
        push_cast; ring,
      show (m.l j : ℂ) * (t j * conj (ζh j ω) * (t j * ζh j ω)) = ((m.l j * t j ^ 2 : ℝ) : ℂ) * (conj (ζh j ω) * ζh j ω) by push_cast; ring,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_mul_ofReal]
    ring
  have hs := sum_le_sum fun ω (_ : ω ∈ (univ : Finset (Site d L → Ω))) => hω ω
  rw [sum_add_distrib, ← mul_sum, I.sum_nrm, hψ, mul_one, sum_comm] at hs
  -- the means
  have m1 : ∀ j, ∑ ω, conj (ζh j ω) * w j ω = I.c * m.occ ψ j + (1 / 2 - I.c / 2) := by
    intro j
    rw [m.occ_eq hψ, ← m.split_diag j (fun x y => ev ψ ((S x)ᴴ * S y)) (1 / 2) I.c]
    simp only [ζh, w, map_sum, map_mul, Complex.conj_conj, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [show ∑ ω : Site d L → Ω, m.u j x * conj (I.ζ (ω x)) * (conj (m.u j y) * ev (I.K ω *ᵥ ψ) (S y))
        = m.u j x * conj (m.u j y) * ∑ ω : Site d L → Ω, conj (I.ζ (ω x)) * ev (I.K ω *ᵥ ψ) (S y) by
      rw [mul_sum]; exact sum_congr rfl fun ω _ => by ring]
    by_cases h : x = y
    · subst h; rw [if_pos rfl, I.sum_cross_diag, hψ]; push_cast; ring
    · rw [if_neg h, I.sum_cross ψ h]
  have m2 : ∀ j, ∑ ω, conj (ζh j ω) * ζh j ω * nrm (I.K ω *ᵥ ψ) = m.occ ψ j + (I.r - 1 / 2) := by
    intro j
    have h3 := m.split_diag j (fun x y => ev ψ ((S x)ᴴ * S y)) I.r 1
    simp only [one_mul] at h3
    rw [m.occ_eq hψ, ← h3]
    simp only [ζh, map_sum, map_mul, Complex.conj_conj, sum_mul_sum]
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [show ∑ ω : Site d L → Ω, m.u j x * conj (I.ζ (ω x)) * (conj (m.u j y) * I.ζ (ω y)) * (nrm (I.K ω *ᵥ ψ) : ℂ)
        = m.u j x * conj (m.u j y) * ∑ ω : Site d L → Ω, conj (I.ζ (ω x)) * I.ζ (ω y) * nrm (I.K ω *ᵥ ψ) by
      rw [mul_sum]; exact sum_congr rfl fun ω _ => by ring]
    by_cases h : x = y
    · subst h; rw [if_pos rfl, I.sum_noise_diag, hψ]; push_cast; ring
    · rw [if_neg h, I.sum_noise ψ h]
  have m3 : ∑ ω, ev (I.K ω *ᵥ ψ) (H A) = (I.c : ℂ) * I.c * ev ψ (H A) := by
    simp only [H, ev_neg, ev_sum, hop, ev_add, ev_smul]
    rw [sum_neg_distrib, mul_neg, sum_comm, mul_sum]
    congr 1; refine sum_congr rfl fun b _ => ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, I.sum_hop ψ (tip_ne hL b), I.sum_hop ψ (tip_ne hL b).symm]; ring
  have m1' : ∀ j, ∑ ω, (conj (ζh j ω) * w j ω).re = I.c * m.occ ψ j + (1 / 2 - I.c / 2) := fun j => by
    rw [← Complex.re_sum, m1, show (I.c * m.occ ψ j + (1 / 2 - I.c / 2) : ℂ) = ((I.c * m.occ ψ j + (1 / 2 - I.c / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  have m2' : ∀ j, ∑ ω, (conj (ζh j ω) * ζh j ω * nrm (I.K ω *ᵥ ψ)).re = m.occ ψ j + (I.r - 1 / 2) := fun j => by
    rw [← Complex.re_sum, m2, show (m.occ ψ j + (I.r - 1 / 2) : ℂ) = ((m.occ ψ j + (I.r - 1 / 2) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  have m3' : ∑ ω, (ev (I.K ω *ᵥ ψ) (H A)).re = I.c ^ 2 * (ev ψ (H A)).re := by
    rw [← Complex.re_sum, m3, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring
  rw [m3'] at hs
  refine le_trans (le_of_eq ?_) hs
  congr 1; refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum, m1', m2']; ring
end Modes
end XYT
