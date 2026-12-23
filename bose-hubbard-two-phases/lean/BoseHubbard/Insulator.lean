/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.ChargeGap
import BoseHubbard.Textbook

/-!
# The insulator on the lattice `(ℤ/L)³`

For `L ≥ 2`, `U ≥ 468` and `L³` bosons: adding a particle costs at least `U - 85` and removing one at least `-85` (`gap_up`), so the charge gap is at least `U - 170`
(`charge_gap`); and with the sum rule the number of particles with momentum zero is at most 2 (`insulator`). `transition`: the condensate and the insulator in one
statement.
-/

namespace BoseHubbard
open Finset
open scoped ComplexConjugate InnerProductSpace

variable {d L : ℕ} [NeZero L] {U : ℝ}

theorem tn_diag (hL : 2 ≤ L) (x : Tor d L) : tn x x = 0 := by
  haveI : Fact (1 < L) := ⟨hL⟩
  have h : ∀ j : Fin d, x ≠ x + ev j := fun j h => by
    have h1 := congrFun (left_eq_add.mp h) j
    rw [ev, Pi.single_eq_same] at h1; exact one_ne_zero h1
  rw [tn]; exact sum_eq_zero fun j _ => by simp only [if_neg (h j), add_zero]

theorem tn_sumR (x : Tor d L) : ∑ y, (tn x y : ℝ) = 2 * d := by
  have h : ∀ j : Fin d, ∑ y : Tor d L, ((if y = x + ev j then (1 : ℝ) else 0) + if x = y + ev j then 1 else 0) = 2 := fun j => by
    have e : ∀ y : Tor d L, (x = y + ev j) ↔ (y = x - ev j) := fun y => ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
    simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, if_true]; norm_num
  simp only [tn, Nat.cast_sum, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm, sum_congr rfl fun j _ => h j]; simp [mul_comm]

theorem torus_unif (hL : 2 ≤ L) (hU : 0 ≤ U) : Mott.Unif (torus d L U hU) U (2 * d) where
  u _ := rfl
  w _ := rfl
  diag x := by show ((tn x x : ℕ) : ℝ) = 0; rw [tn_diag hL]; simp
  out x := by
    refine le_of_eq ((tn_sumR x).trans ?_); push_cast; rfl

theorem card_tor : Fintype.card (Tor 3 L) = L ^ 3 := by simp [Tor, ZMod.card]

/-- **Charge gap**: the energies of one particle more and one less, `d = 3`, `U ≥ 468`, `L ≥ 2`. -/
theorem gap_up (hL : 2 ≤ L) (hU : 468 ≤ U) (hU0 : 0 ≤ U) :
    (torus 3 L U hU0).E (L ^ 3) + (U - 85) ≤ (torus 3 L U hU0).E (L ^ 3 + 1)
      ∧ (torus 3 L U hU0).E (L ^ 3) - 85 ≤ (torus 3 L U hU0).E (L ^ 3 - 1) := by
  have h1 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ (NeZero.pos L)
  have hk : ((2 * (3 : ℕ) : NNReal) : ℝ) = 6 := by push_cast; norm_num
  have hU' : 78 * ((2 * (3 : ℕ) : NNReal) : ℝ) ≤ U := by rw [hk]; linarith
  have a := Mott.gap (torus_unif (d := 3) hL hU0) hU' (by linarith) (N := L ^ 3 + 1) (by rw [card_tor]; omega)
  have b := Mott.gap (torus_unif (d := 3) hL hU0) hU' (by linarith) (N := L ^ 3 - 1) (by rw [card_tor]; omega)
  rw [card_tor, hk] at a b
  rw [Nat.cast_sub h1] at b
  push_cast at a b
  constructor <;> linarith

theorem gam_le (hL : 2 ≤ L) (hU : 468 ≤ U) (hU0 : 0 ≤ U) {ψ : Fock (Tor 3 L)} (hψ : (torus 3 L U hU0).GS (L ^ 3) ψ) : gam ψ 0 ≤ 2 := by
  have h1 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ (NeZero.pos L)
  obtain ⟨g1, g2⟩ := gap_up hL hU hU0
  have r := sum_rule_p hψ 0
  have e0 : eps (0 : Tor 3 L) = 0 := by simp [eps]
  have hV : (((L ^ 3 : ℕ) : ℝ) / Vol 3 L) = 1 := by
    rw [Vol_eq]; push_cast; exact div_self (pow_pos Lpos 3).ne'
  have a := (torus 3 L U hU0).E_le (L ^ 3 + 1) (adk 0 ψ) (ap_mem hψ.mem)
  have b := (torus 3 L U hU0).E_le (L ^ 3 - 1) (ak 0 ψ) (am_mem h1 hψ.mem)
  rw [adk_norm hψ.norm] at a r
  change _ * gam ψ 0 ≤ _ at b
  change _ + (_ - _ * gam ψ 0) = _ at r
  rw [e0, hV] at r
  have hg : 0 ≤ gam ψ 0 := by rw [gam]; positivity
  push_cast at r
  nlinarith [mul_le_mul_of_nonneg_right g1 (by linarith : (0 : ℝ) ≤ gam ψ 0 + 1), mul_le_mul_of_nonneg_right g2 hg]

/-- **Theorem (insulator, `d = 3`, one particle per site).**  For every `L ≥ 2`, every `U ≥ 468` and every ground state `ψ` of `L³` bosons on
`(ℤ/L)³`, the number of particles with momentum zero is at most 2, for every size of the lattice. -/
theorem insulator (hL : 2 ≤ L) (hU : 468 ≤ U) {ψ : Fock (Tor 3 L)} (hψ : IsGround L U (L ^ 3) ψ) : gamma0 ψ ≤ 2 := by
  have hU0 : 0 ≤ U := by linarith
  obtain ⟨φ, hφ⟩ := (torus 3 L U hU0).exists_gs (L ^ 3)
  obtain ⟨r, hr, rfl⟩ := ground_gs hψ hφ
  have h3 : gam (r • φ) 0 = gam φ 0 := by rw [gam, gam, map_smul, norm_smul, hr, one_mul]
  rw [gamma0_eq, h3]
  exact gam_le hL hU hU0 hφ

/-- **Charge gap**, in terms of the ground states only: adding one particle and removing one costs together at least `U - 170`. -/
theorem charge_gap (hL : 2 ≤ L) (hU : 468 ≤ U) {ψ ψp ψm : Fock (Tor 3 L)} (h0 : IsGround L U (L ^ 3) ψ)
    (hp : IsGround L U (L ^ 3 + 1) ψp) (hm : IsGround L U (L ^ 3 - 1) ψm) :
    U - 170 ≤ (⟪ψp, Hbh L U ψp⟫_ℂ).re + (⟪ψm, Hbh L U ψm⟫_ℂ).re - 2 * (⟪ψ, Hbh L U ψ⟫_ℂ).re := by
  have hU0 : 0 ≤ U := by linarith
  obtain ⟨g1, g2⟩ := gap_up hL hU hU0
  have e : ∀ {N : ℕ} {f : Fock (Tor 3 L)}, IsGround L U N f → (⟪f, Hbh L U f⟫_ℂ).re = (torus 3 L U hU0).E N := fun {N f} hf => by
    obtain ⟨φ, hφ⟩ := (torus 3 L U hU0).exists_gs N
    obtain ⟨r, hr, rfl⟩ := ground_gs hf hφ
    have h1 : (torus 3 L U hU0).H (r • φ) = ((torus 3 L U hU0).E N : ℂ) • (r • φ) := by rw [map_smul, hφ.eig, smul_comm]
    have h2 := en_eig h1
    rw [hf.norm] at h2
    rw [Hbh, ← torus_H hU0]
    change en _ _ = _
    rw [h2]; ring
  rw [e h0, e hp, e hm]; linarith

/-- **One Hamiltonian, one density, two phases**: with one particle per site, every ground state has more than 30 % of its particles in the state of
momentum zero for `0 < U ≤ 5.5`, `L ≥ 30000`, and at most 2 particles, a fraction `≤ 2 / L³ → 0`, for `U ≥ 468`, `L ≥ 2`. -/
theorem transition : (∀ (L : ℕ) [NeZero L] (U : ℝ), 30000 ≤ L → 0 < U → U ≤ 11 / 2 → ∀ ψ : Fock (Tor 3 L), IsGround L U (L ^ 3) ψ →
      30 / 100 < gamma0 ψ / (L : ℝ) ^ 3)
    ∧ (∀ (L : ℕ) [NeZero L] (U : ℝ), 2 ≤ L → 468 ≤ U → ∀ ψ : Fock (Tor 3 L), IsGround L U (L ^ 3) ψ →
      gamma0 ψ / (L : ℝ) ^ 3 ≤ 2 / (L : ℝ) ^ 3) :=
  ⟨fun _ _ _ hL hU hU0 _ hψ => condensate hL hU hU0 hψ, fun _ _ _ hL hU _ hψ => by gcongr; exact insulator hL hU hψ⟩

end BoseHubbard
