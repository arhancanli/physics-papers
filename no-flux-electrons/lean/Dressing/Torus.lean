/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Dressing.BrokenPairs
import Dressing.OneBlock

/-!
# Theorems A, B, C for the electrons on the torus in any gauge field

`Ker`: the projections `P_x` on the kernel of the block operator.  `sys_torus`: the Hamiltonian `HA` of `Electrons/BlockTorus.lean` is a `Sys`, with constants that do not depend on the size, the field or `λ`.
`dress_torus`, `rare_torus`, `one_torus`: the three theorems.
-/

open Matrix Finset
open scoped ComplexConjugate Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section ker
variable {Λ A J : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A] [LinearOrder A] [Fintype J]

/-- `pr x` is the projection on the kernel of the block operator `κ` at `x`; the gap is `g`; the contact operators lead out of the kernel. -/
structure Ker (κ : FreeAlgebra ℝ (A × A)) (ω : J → A → ℝ) (g : ℝ) (pr : Λ → Mat (Λ ×ₗ A)) : Prop where
  loc : ∀ x, Loc {x} (pr x)
  her : ∀ x, (pr x)ᴴ = pr x
  idem : ∀ x, pr x * pr x = pr x
  nz : ∀ x, pr x ≠ 0
  ker : ∀ x, blk (cB x) κ * pr x = 0
  gap : ∀ x ψ, g * (ev ψ (1 - pr x)).re ≤ (ev ψ (blk (cB x) κ)).re
  odd : ∀ x j, pr x * orb ω x j * pr x = 0

variable {κ : FreeAlgebra ℝ (A × A)} {ω : J → A → ℝ} {g : ℝ} {pr : Λ → Mat (Λ ×ₗ A)}

theorem Ker.hop (K : Ker κ ω g pr) {x y : Λ} (h : x ≠ y) : pr x * hB ω (fun _ => 1) x y * pr x = 0 ∧ pr x * hB ω (fun _ => 1) y x * pr x = 0 := by
  have c1 : ∀ j, Commute (orb ω y j) (pr x) := fun j => orb_loc ω y j {x} _ (disjoint_singleton.2 h.symm) (K.loc x)
  have c2 : ∀ j, Commute (orb ω y j)ᴴ (pr x) := fun j => by
    have := congrArg conjTranspose (c1 j).eq; rw [conjTranspose_mul, conjTranspose_mul, K.her] at this; exact this.symm
  have o' : ∀ j, pr x * (orb ω x j)ᴴ * pr x = 0 := fun j => by
    have := congrArg conjTranspose (K.odd x j); rwa [conjTranspose_mul, conjTranspose_mul, K.her, conjTranspose_zero, ← mul_assoc] at this
  unfold hB
  constructor
  · rw [mul_sum, sum_mul]
    refine sum_eq_zero fun j _ => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    calc _ = ((1 : ℝ) : ℂ) • (pr x * (orb ω x j)ᴴ * (orb ω y j * pr x)) := by simp only [mul_assoc]
      _ = ((1 : ℝ) : ℂ) • ((pr x * (orb ω x j)ᴴ * pr x) * orb ω y j) := by rw [(c1 j).eq]; simp only [mul_assoc]
      _ = 0 := by rw [o', zero_mul, smul_zero]
  · rw [mul_sum, sum_mul]
    refine sum_eq_zero fun j _ => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    calc _ = ((1 : ℝ) : ℂ) • ((pr x * (orb ω y j)ᴴ) * orb ω x j * pr x) := by simp only [mul_assoc]
      _ = ((1 : ℝ) : ℂ) • ((orb ω y j)ᴴ * (pr x * orb ω x j * pr x)) := by rw [← (c2 j).eq]; simp only [mul_assoc]
      _ = 0 := by rw [K.odd, mul_zero, smul_zero]

theorem Kb_one (lam : ℝ) (x y : Λ) (s : ℝ) (u : ℂ) : (Kb ω (fun _ => lam) x y s u : Mat (Λ ×ₗ A)) = (lam : ℂ) • Kb ω (fun _ => 1) x y s u := by
  have h : (hB ω (fun _ => lam) x y : Mat (Λ ×ₗ A)) = (lam : ℂ) • hB ω (fun _ => 1) x y := by
    unfold hB; rw [smul_sum]; exact sum_congr rfl fun j _ => by rw [smul_smul, Complex.ofReal_one, mul_one]
  unfold Kb
  rw [h]; simp only [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]; module

theorem orb_od (x : Λ) (j : J) : OdL {x} (orb ω x j : Mat (Λ ×ₗ A)) := by
  refine ⟨fun G hG => ?_, ?_⟩
  · unfold orb; exact Commute.sum_left _ _ _ fun α _ => (hG x (mem_singleton_self x) α).1.smul_left _
  · unfold orb; rw [sum_mul, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun α _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, ← smul_neg]; congr 1
    show a _ * P = -(P * a _); rw [P_a, neg_neg]
end ker

section torus
open GD
variable {d : ℕ} {A₀ J : Type} [Fintype A₀] [LinearOrder A₀] [Fintype J]

/-- The hopping term of the bond `β`, without the factor `λ`. -/
def Tt {L : Fin d → ℕ} [∀ μ, NeZero (L μ)] (ω : J → A₀ → ℝ) (𝒜 : Bnd L → ℝ) (β : Bnd L) : Mat (Blk L ×ₗ A₀) := Kb ω (fun _ => 1) β.1 (shift β.1 β.2) (sT β) (dat 𝒜 0 β).1
/-- The other end of the bond. -/
def qt {L : Fin d → ℕ} [∀ μ, NeZero (L μ)] (β : Bnd L) : Blk L := shift β.1 β.2

theorem HA_sys {L : Fin d → ℕ} [∀ μ, NeZero (L μ)] (κ : FreeAlgebra ℝ (A₀ × A₀)) (ω : J → A₀ → ℝ) (𝒜 : Bnd L → ℝ) (lam : ℝ) :
    HA κ ω (fun _ => lam) 𝒜 = ∑ x, blk (cB x) κ + (lam : ℂ) • ∑ β, Tt ω 𝒜 β := by
  rw [← Hb_eq κ ω _ 𝒜]; unfold Hb Tt
  rw [add_comm, smul_sum]; congr 1
  exact sum_congr rfl fun β _ => Kb_one lam _ _ _ _

/-- **The electrons on the torus are a `Sys`, with constants that depend on the block and the dimension only.** -/
theorem sys_torus (d : ℕ) {κ : FreeAlgebra ℝ (A₀ × A₀)} (hκ : Herm κ) (ω : J → A₀ → ℝ) {g : ℝ} (hg : 0 < g) : ∃ τ κ₁ q₀ : ℝ, 0 ≤ q₀ ∧ (∀ (Λ : Type) [Fintype Λ] [LinearOrder Λ] (x : Λ) (j : J), ‖(orb ω x j : Mat (Λ ×ₗ A₀))‖ ≤ q₀) ∧
    ∀ (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] (𝒜 : Bnd L → ℝ) (pr : Blk L → Mat (Blk L ×ₗ A₀)), Ker κ ω g pr →
      Sys (fun x : Blk L => blk (cB x) κ) pr (Tt ω 𝒜) (fun β => β.1) qt g τ κ₁ (2 * d) := by
  obtain ⟨k, k0, hk⟩ := blk_bdd κ
  obtain ⟨q, q0, hq⟩ : ∃ q : ℝ, 0 ≤ q ∧ ∀ j, ∑ α, |ω j α| ≤ q :=
    ⟨∑ j, ∑ α, |ω j α|, sum_nonneg fun j _ => sum_nonneg fun α _ => abs_nonneg _, fun j =>
      single_le_sum (f := fun j => ∑ α, |ω j α|) (fun j _ => sum_nonneg fun α _ => abs_nonneg _) (mem_univ j)⟩
  refine ⟨2 * Fintype.card J * q ^ 2 * 1, k, q, q0, fun Λ _ _ x j => orb_norm hq x j, fun L _ 𝒜 pr K => ?_⟩
  have od : ∀ β : Bnd L, pr β.1 * Tt ω 𝒜 β * pr β.1 = 0 ∧ pr (qt β) * Tt ω 𝒜 β * pr (qt β) = 0 := fun β => by
    have h1 := K.hop (shift_ne' β)
    have h2 := K.hop (shift_ne' β).symm
    unfold Tt qt Kb
    rw [conjTranspose_smul, hB_H]
    constructor
    · simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h1.1, h1.2, smul_zero, add_zero, neg_zero]
    · simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h2.1, h2.2, smul_zero, add_zero, neg_zero]
  exact {
    ne := shift_ne'
    kloc := fun x => blk_loc x κ
    ploc := K.loc
    tloc := fun β => Kb_loc 1 _ _ _ _
    kH := fun x => hκ _ _ (car_cB x)
    pH := K.her
    tH := fun β => Kb_H ω _ _ _ _ _
    pp := K.idem
    kp := K.ker
    g0 := hg
    gap := K.gap
    odd1 := fun β => (od β).1
    odd2 := fun β => (od β).2
    τ0 := by positivity
    κ0 := k0
    D0 := by positivity
    kn := fun x => hk _ x
    tn := fun β => Kb_norm (Λ := Blk L) hq q0 zero_le_one β.1 (shift β.1 β.2) (abs_le_one_iff_mul_self_le_one.2 (le_of_eq (sT_sq β))) (dat_norm 𝒜 0 β)
    deg := fun z => by
      calc _ ≤ ∑ β : Bnd L, (nn β z : ℝ) := sum_le_sum fun β _ => by
            split_ifs with h
            · have n1 : 1 ≤ nn β z := by
                unfold nn
                rcases mem_insert.1 h with e | e
                · rw [ite_eq_left e.symm]; omega
                · rw [ite_eq_left (show shift β.1 β.2 = z from (mem_singleton.1 e).symm)]; omega
              exact_mod_cast n1
            · exact Nat.cast_nonneg _
        _ = 2 * d := by rw [← Nat.cast_sum, sum_nn_b]; push_cast; ring }

/-- `ψ` is a ground state of `H` with the energy `E`. -/
def IsGround {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (E : ℝ) (ψ : n → ℂ) : Prop := H *ᵥ ψ = (E : ℂ) • ψ ∧ ∀ φ, E * (ev φ 1).re ≤ (ev φ H).re

/-- **Theorems A, B, C for electrons in any gauge field.**  `λ₀` and `C` depend on the dimension, the block, the gap and `ℓ, ρ₀` only: not on the size of the torus, the gauge field, `λ`, the ground state or the block `x`. -/
theorem dressing [Nonempty A₀] (d : ℕ) {κ : FreeAlgebra ℝ (A₀ × A₀)} (hκ : Herm κ) (ω : J → A₀ → ℝ) {g ℓ ρ₀ : ℝ} (hg : 0 < g) (hℓ : 0 ≤ ℓ) (hρ₀ : 0 ≤ ρ₀) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] (𝒜 : Bnd L → ℝ) (pr : Blk L → Mat (Blk L ×ₗ A₀)), Ker κ ω g pr →
      ∃ y : Bnd L → Mat (Blk L ×ₗ A₀), Gen (fun x : Blk L => blk (cB x) κ) pr (Tt ω 𝒜) (fun β => β.1) qt C y ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
        (∃ R, QE 1 R C ∧ At (Vv y) lam (HA κ ω (fun _ => lam) 𝒜) = ∑ x : Blk L, blk (cB x) κ + (lam : ℂ) • ∑ β, GrB pr (Tt ω 𝒜) (fun β => β.1) qt β
            + ((lam ^ 2 / 2 : ℝ) : ℂ) • ad (Vv y) (∑ β, Tt ω 𝒜 β + ∑ β, GrB pr (Tt ω 𝒜) (fun β => β.1) qt β) + ((lam ^ 3 : ℝ) : ℂ) • R) ∧
        (∀ (E : ℝ) (ψ : Finset (Blk L ×ₗ A₀) → ℂ), IsGround (HA κ ω (fun _ => lam) 𝒜) E ψ → ∀ x : Blk L,
          (ev ψ (1 - pr x)).re ≤ C * lam ^ 2 * (ev ψ 1).re ∧ (ev (ee (Vv y) lam *ᵥ ψ) (1 - pr x)).re ≤ C * lam ^ 2 * (ev ψ 1).re) ∧
        (∀ r : J → J → ℝ → ℝ, (∀ i j, Continuous (r i j)) → (∀ i j, ∀ u ∈ Set.Icc (-ℓ) ℓ, |r i j u| ≤ ρ₀) → ∀ x : Blk L,
          Loc {x} (Dw (blk (cB x) κ : Mat (Blk L ×ₗ A₀)) ℓ lam r (orb ω x)) ∧ ‖Dw (blk (cB x) κ : Mat (Blk L ×ₗ A₀)) ℓ lam r (orb ω x)‖ ≤ C * lam ∧
          ‖Dw (HA κ ω (fun _ => lam) 𝒜) ℓ lam r (orb ω x) - Dw (blk (cB x) κ) ℓ lam r (orb ω x)‖ ≤ C * lam ^ 2 ∧
          ‖At (Vv y) lam (Dw (HA κ ω (fun _ => lam) 𝒜) ℓ lam r (orb ω x)) - Dw (blk (cB x) κ) ℓ lam r (orb ω x)‖ ≤ C * lam ^ 2) := by
  obtain ⟨τ, κ₁, q₀, q0, hq, hS⟩ := sys_torus d hκ ω hg
  have g1 : 0 < min g 1 := lt_min hg one_pos
  obtain ⟨ℰ, h𝓔⟩ : ∃ e : ℝ, e = 2 * d * (τ * Real.exp (Th κ₁ ℓ)) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |cN (τ / min g 1) (2 * d)| + |ℰ| + 1 := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = 2 * (3 * (2 * d + 1) * τ / g) ^ 2 + 2 * (2 * d * (4 * (τ / min g 1))) ^ 2 := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ, C2 = |cOne κ₁ τ (2 * d) ℓ ρ₀ q₀ J| + |2 * d * (4 * (τ / min g 1)) * cZer κ₁ ℓ ρ₀ q₀ J| + |cZer κ₁ ℓ ρ₀ q₀ J| := ⟨_, rfl⟩
  have C10 : 0 ≤ C1 := by rw [hC1]; positivity
  have C20 : 0 ≤ C2 := by rw [hC2]; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = |τ / min g 1| + |cR (τ / min g 1) τ (2 * d)| + C1 + C2 := ⟨_, rfl⟩
  have k1 : τ / min g 1 ≤ C := by rw [hC]; linarith [le_abs_self (τ / min g 1), abs_nonneg (cR (τ / min g 1) τ (2 * d))]
  have k2 : cR (τ / min g 1) τ (2 * d) ≤ C := by rw [hC]; linarith [le_abs_self (cR (τ / min g 1) τ (2 * d)), abs_nonneg (τ / min g 1)]
  have k3 : C1 ≤ C := by rw [hC]; linarith [abs_nonneg (cR (τ / min g 1) τ (2 * d)), abs_nonneg (τ / min g 1)]
  have k4 : C2 ≤ C := by rw [hC]; linarith [abs_nonneg (cR (τ / min g 1) τ (2 * d)), abs_nonneg (τ / min g 1)]
  refine ⟨1 / M, by positivity, C, by rw [hC]; positivity, fun L _ 𝒜 pr K => ?_⟩
  have S := hS L 𝒜 pr K
  obtain ⟨y, G⟩ := S.exists_gen
  have τ0 := S.τ0
  have hc : 0 ≤ τ / min g 1 := by positivity
  refine ⟨y, ⟨G.loc, G.Py, G.yP, G.ky, G.yk, fun b => (G.nor b).trans k1⟩, fun lam l0 l1 => ?_⟩
  have lM : lam * M ≤ 1 := (le_div_iff₀ M0).1 l1
  have L1 : lam * cN (τ / min g 1) (2 * d) ≤ 4 := by
    have : cN (τ / min g 1) (2 * d) ≤ M := by rw [hM]; linarith [le_abs_self (cN (τ / min g 1) (2 * d)), abs_nonneg ℰ]
    linarith [mul_le_mul_of_nonneg_left this l0.le]
  have L2 : lam * (2 * d * (τ * Real.exp (Th κ₁ ℓ))) ≤ 1 := by
    have : ℰ ≤ M := by rw [hM]; linarith [le_abs_self ℰ, abs_nonneg (cN (τ / min g 1) (2 * d))]
    rw [← h𝓔]; exact (mul_le_mul_of_nonneg_left this l0.le).trans lM
  rw [HA_sys]
  refine ⟨?_, fun E ψ hψ x => ?_, fun r hr hb x => ?_⟩
  · obtain ⟨R, h1, h2⟩ := dress S G hc l0 L1
    exact ⟨R, QE_mono h1 (le_refl _) k2, h2⟩
  · have N0 : 0 ≤ lam ^ 2 * (ev ψ 1).re := mul_nonneg (sq_nonneg _) (ev_one_nonneg ψ)
    have r1 := rare S (K.nz x) l0 hψ.1 hψ.2
    have r2 := rare_dressed S G hc (K.nz x) l0 hψ.1 hψ.2
    constructor
    · refine r1.trans ?_
      have : (3 * (2 * d + 1) * τ / g * lam) ^ 2 * (ev ψ 1).re ≤ C1 * (lam ^ 2 * (ev ψ 1).re) := by
        rw [mul_pow, mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ N0
        rw [hC1]; nlinarith [sq_nonneg (3 * (2 * (d : ℝ) + 1) * τ / g), sq_nonneg (2 * (d : ℝ) * (4 * (τ / min g 1)))]
      rw [mul_assoc C]; exact this.trans (mul_le_mul_of_nonneg_right k3 N0)
    · refine r2.trans ?_
      rw [← hC1, mul_assoc, mul_assoc C]; exact mul_le_mul_of_nonneg_right k3 N0
  · have ho : ∀ j, OdL {x} (orb ω x j : Mat (Blk L ×ₗ A₀)) := fun j => orb_od x j
    have hq' : ∀ j, ‖(orb ω x j : Mat (Blk L ×ₗ A₀))‖ ≤ q₀ := fun j => hq _ x j
    have s0 : 0 ≤ lam ^ 2 := sq_nonneg _
    have b1 := le_abs_self (cOne κ₁ τ (2 * d) ℓ ρ₀ q₀ J)
    have b2 := le_abs_self (2 * d * (4 * (τ / min g 1)) * cZer κ₁ ℓ ρ₀ q₀ J)
    have b3 := le_abs_self (cZer κ₁ ℓ ρ₀ q₀ J)
    have b1' := abs_nonneg (cOne κ₁ τ (2 * d) ℓ ρ₀ q₀ J)
    have b2' := abs_nonneg (2 * d * (4 * (τ / min g 1)) * cZer κ₁ ℓ ρ₀ q₀ J)
    have b3' := abs_nonneg (cZer κ₁ ℓ ρ₀ q₀ J)
    refine ⟨Dw_loc S ho hr, (Dw_zero_norm S ho l0.le hℓ hρ₀ hq' hb).trans (mul_le_mul_of_nonneg_right ?_ l0.le), (Dw_one S ho l0.le hℓ L2 hρ₀ hq' hr hb).trans (mul_le_mul_of_nonneg_right ?_ s0),
      (Dw_dressed S G hc ho l0.le hℓ L2 hρ₀ hq' hr hb).trans (mul_le_mul_of_nonneg_right ?_ s0)⟩
    · refine le_trans ?_ k4; rw [hC2]; linarith
    · refine le_trans ?_ k4; rw [hC2]; linarith
    · refine le_trans ?_ k4; rw [hC2]; linarith
end torus
end EF
