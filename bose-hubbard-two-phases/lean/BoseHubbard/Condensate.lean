/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.Excluded30

/-!
# Bose-Einstein condensation in the Bose-Hubbard model at one particle per site

The model on `(ℤ/L)³` (`Hbh`), its ground states (`IsGround`), the number of particles with momentum zero (`gamma0`), and the theorem: for `L ≥ 30000` and
`0 < U ≤ 5.5` every ground state of `L³` bosons has more than 30 per cent of its particles at momentum zero (`condensate`), and more than 35 per cent
if `U ≤ 4` (`condensate_four`). The three definitions below and those of `Tor` and `ev` in the file `Torus` have to be compared with the paper by a
human reader; the file `Textbook` proves that the Fock space and its operators are the usual ones.
-/

namespace BoseHubbard
open Finset Sum
open scoped ComplexConjugate InnerProductSpace

/-- `H = -∑_x ∑_{j=1,2,3} (a_x^* a_{x+e_j} + a_{x+e_j}^* a_x) + (U/2) ∑_x a_x^* a_x^* a_x a_x` on the Fock space over `(ℤ/L)³`;
`cF x`, `dF x` are the annihilation and creation operators (`fock_ccr`, `adj_c`), without a bound on the occupation numbers. -/
noncomputable def Hbh (L : ℕ) [NeZero L] (U : ℝ) : Module.End ℂ (Fock (Tor 3 L)) :=
  -(∑ x : Tor 3 L, ∑ j : Fin 3, (dF x * cF (x + ev j) + dF (x + ev j) * cF x)) + ((U / 2 : ℝ) : ℂ) • ∑ x : Tor 3 L, dF x * dF x * cF x * cF x

/-- `ψ` is a ground state with `N` particles: `‖ψ‖ = 1` and `⟨ψ, H ψ⟩ ≤ ⟨φ, H φ⟩` for every normalised `φ` with `N` particles. -/
structure IsGround (L : ℕ) [NeZero L] (U : ℝ) (N : ℕ) (ψ : Fock (Tor 3 L)) : Prop where
  mem : ψ ∈ particles (Tor 3 L) N
  norm : ‖ψ‖ = 1
  least : ∀ φ ∈ particles (Tor 3 L) N, ‖φ‖ = 1 → (⟪ψ, Hbh L U ψ⟫_ℂ).re ≤ (⟪φ, Hbh L U φ⟫_ℂ).re

/-- `γ_0 = ⟨a_0^* a_0⟩ = ‖a_0 ψ‖²` with `a_0 = L^{-3/2} ∑_x a_x`: the number of particles with momentum zero. -/
noncomputable def gamma0 {L : ℕ} [NeZero L] (ψ : Fock (Tor 3 L)) : ℝ := ‖∑ x : Tor 3 L, cF x ψ‖ ^ 2 / (L : ℝ) ^ 3

variable {L : ℕ} [NeZero L] {U : ℝ}

theorem gamma0_eq (ψ : Fock (Tor 3 L)) : gamma0 ψ = gam ψ 0 := by
  have h0 : ak 0 ψ = (((Real.sqrt (Vol 3 L))⁻¹ : ℝ) : ℂ) • ∑ x, cF x ψ := by
    rw [ak, am, LinearMap.sum_apply, smul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [LinearMap.smul_apply, wv, chr_zero, mul_one, Complex.conj_ofReal]
  rw [gam, h0, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt Vol_pos.le, gamma0, Vol_eq]
  ring

theorem ground_exists (hU : 0 ≤ U) (N : ℕ) : ∃ ψ, IsGround L U N ψ := by
  obtain ⟨ψ, hψ⟩ := (torus 3 L U hU).exists_gs N
  refine ⟨ψ, hψ.mem, hψ.norm, fun φ hφ h1 => ?_⟩
  have h2 := (torus 3 L U hU).E_le N φ hφ
  have h3 := en_eig hψ.eig
  rw [h1] at h2; rw [hψ.norm] at h3
  rw [Hbh, ← torus_H hU]
  change en _ ψ ≤ en _ φ
  linarith

theorem ground_gs {hU : 0 ≤ U} {N : ℕ} {f ψ : Fock (Tor 3 L)} (hf : IsGround L U N f) (hψ : (torus 3 L U hU).GS N ψ) : ∃ r : ℂ, ‖r‖ = 1 ∧ f = r • ψ := by
  have h1 := hf.least ψ hψ.mem hψ.norm
  rw [Hbh, ← torus_H hU] at h1
  change en _ f ≤ en _ ψ at h1
  rw [en_eig hψ.eig, hψ.norm] at h1
  exact BH.gs_phase _ hψ hf.mem hf.norm (((torus 3 L U hU).inv N).eig_of_min ((torus 3 L U hU).E_le N) hf.mem (by rw [hf.norm]; exact h1))

theorem above {s U0 : ℝ} (hs : s < 1) (hex : ∀ (V : ℝ) (hV : 0 ≤ V) (χ : Fock (Tor 3 L)), 0 < V → V ≤ U0 → (torus 3 L V hV).GS (L ^ 3) χ →
    gam χ 0 ≠ s * ((L ^ 3 : ℕ) : ℝ)) (hU : 0 < U) (hU0 : U ≤ U0) {ψ : Fock (Tor 3 L)} (hψ : IsGround L U (L ^ 3) ψ) :
    s < gamma0 ψ / (L : ℝ) ^ 3 := by
  obtain ⟨φ, hφ⟩ := (torus 3 L U hU.le).exists_gs (L ^ 3)
  obtain ⟨r, hr, rfl⟩ := ground_gs hψ hφ
  have h1 := no_value (d := 3) (L := L) 0 (Nat.one_le_pow _ _ (NeZero.pos L)) hs hex hU0 hφ
  have h2 : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos Lpos 3
  rw [gamma0_eq, lt_div_iff₀ h2]
  have h3 : gam (r • φ) 0 = gam φ 0 := by rw [gam, gam, map_smul, norm_smul, hr, one_mul]
  rw [h3]; push_cast at h1; exact h1

/-- **Theorem (condensate, `d = 3`, one particle per site).**  For every `L ≥ 30000`, every `0 < U ≤ 5.5` and every ground state `ψ` of `L³`
bosons on `(ℤ/L)³`, more than 30 % of the particles have momentum zero.  The bound does not depend on `L`. -/
theorem condensate (hL : 30000 ≤ L) (hU : 0 < U) (hU0 : U ≤ 11 / 2) {ψ : Fock (Tor 3 L)} (hψ : IsGround L U (L ^ 3) ψ) :
    30 / 100 < gamma0 ψ / (L : ℝ) ^ 3 :=
  above (by norm_num) (fun _ _ _ h1 h2 h3 => excluded2 hL h1 h2 h3) hU hU0 hψ

/-- For `0 < U ≤ 4` more than 35 %. -/
theorem condensate_four (hL : 30000 ≤ L) (hU : 0 < U) (hU0 : U ≤ 4) {ψ : Fock (Tor 3 L)} (hψ : IsGround L U (L ^ 3) ψ) :
    35 / 100 < gamma0 ψ / (L : ℝ) ^ 3 :=
  above (by norm_num) (fun _ _ _ h1 h2 h3 => excluded hL h1 h2 h3) hU hU0 hψ

/-- The same in the form "there are `s > 0` and `L₀`", together with the existence of the ground state. -/
theorem condensate' : ∃ s > (0 : ℝ), ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ U : ℝ, 0 < U → U ≤ 11 / 2 →
    (∃ ψ, IsGround L U (L ^ 3) ψ) ∧ ∀ ψ : Fock (Tor 3 L), IsGround L U (L ^ 3) ψ → s < gamma0 ψ / (L : ℝ) ^ 3 :=
  ⟨30 / 100, by norm_num, 30000, fun L _ hL _ hU hU0 => ⟨ground_exists hU.le _, fun _ hψ => condensate hL hU hU0 hψ⟩⟩

end BoseHubbard
