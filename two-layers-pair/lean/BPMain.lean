/-
Copyright (c) 2027 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BPSectors
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# The pairing inequality for two layers of electrons

`energy p N₁ N₂` is the lowest energy of the Hamiltonian `Ham p` of two equal layers with `N₁` and `N₂` electrons, `energyTJ p N₁ N₂` the same
without doubly occupied sites.  The layers are coupled by antiferromagnetic exchange (`J_x ≥ 0`) and a density term `W_x ≤ 0`; no electron
moves between them.  On every finite set of sites, for all real symmetric couplings in the layers (`Params.Good`):

* `energy_attained`: the infimum is attained by a state of the sector;
* `pairing`: `E(N₁,N₁) + E(N₂,N₂) ≤ 2 E(N₁,N₂)`; `pair_binding_nonneg`: pair binding is not negative;
* `pairing_gap`: if all `W_x < 0`, then also with `(N₁-N₂)² / ∑_x 1/|W_x|` added on the left; `pair_binding_pos`;
* the same without double occupancy (`pairingTJ`, `pairingTJ_gap`), and for the `t-J` layers on a graph with the exchange
  `J (S₁·S₂ - n₁ n₂/4)` between the layers the binding is at least `J / (4 |Λ|)` (`tJ_binding`).

This bound of the binding goes to zero with the size `|Λ|`.  Nothing here says that the pairs condense.
-/

open Matrix Finset
open scoped ComplexConjugate Kronecker

namespace Bilayer
open NoChargedOrder

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-- The sign of a coupled operator under time reversal. -/
def cEps : Λ × Option (Fin 3) → ℝ
  | (_, none) => 1
  | (_, some _) => -1

theorem tw_cOp (i : Λ × Option (Fin 3)) : tw Theta (cOp i) = (cEps i : ℂ) • cOp i := by
  rcases i with ⟨x, _ | a⟩
  · simp only [cOp, cEps, tw_dens, Complex.ofReal_one, one_smul]
  · simp only [cOp, cEps, tw_spin, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul]

omit [LinearOrder Λ] [Fintype Λ] in
theorem cConst_cEps {p : Params Λ} (hp : p.Good) (i : Λ × Option (Fin 3)) : cConst p i * cEps i ≤ 0 := by
  rcases i with ⟨x, _ | a⟩
  · simpa [cConst, cEps] using hp.W_nonpos x
  · simpa [cConst, cEps] using hp.J_nonneg x

/-- The density part of the remainder is bounded below by the difference of the electron numbers. -/
theorem charge_gap {p : Params Λ} (hp : p.Good) (hW : ∀ x, p.W x < 0) {N₁ N₂ : ℕ} {M : Matrix (Conf Λ) (Conf Λ) ℂ}
    (h1 : (num - (N₁ : ℂ) • 1) * M = 0) (h2 : M * (num - (N₂ : ℂ) • 1) = 0) (hM : rtr (Mᴴ * M) = 1) :
    ((N₁ : ℝ) - N₂) ^ 2 / ∑ x, 1 / |p.W x|
      ≤ ∑ i, -(cConst p i * cEps i) * (rtr (cOp i * (M * Mᴴ)) - rtr (cOp i * (Mᴴ * M))) ^ 2 := by
  have a1 : num * M = ((N₁ : ℝ) : ℂ) • M := by
    rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at h1; simpa using h1
  have a2 : M * num = ((N₂ : ℝ) : ℂ) • M := by
    rw [mul_sub, mul_smul_comm, mul_one, sub_eq_zero] at h2; simpa using h2
  set d : Λ → ℝ := fun x => rtr (dens (bil cE) x * (M * Mᴴ)) - rtr (dens (bil cE) x * (Mᴴ * M)) with hd
  have sd : ∑ x, d x = (N₁ : ℝ) - N₂ := by
    have b1 : ∑ x, rtr (dens (bil cE) x * (M * Mᴴ)) = N₁ := by
      rw [← rtr_sum, ← sum_mul]
      change rtr (num * (M * Mᴴ)) = _
      rw [← mul_assoc, a1, smul_mul_assoc, rtr_smul, rtr_comm, hM, mul_one]
    have b2 : ∑ x, rtr (dens (bil cE) x * (Mᴴ * M)) = N₂ := by
      rw [← rtr_sum, ← sum_mul]
      change rtr (num * (Mᴴ * M)) = _
      rw [rtr_comm, mul_assoc, a2, mul_smul_comm, rtr_smul, hM, mul_one]
    rw [hd, sum_sub_distrib, b1, b2]
  have cs : (∑ x, d x) ^ 2 ≤ (∑ x, 1 / |p.W x|) * ∑ x, |p.W x| * d x ^ 2 := by
    refine sum_sq_le_sum_mul_sum_of_sq_eq_mul univ (fun x _ => by positivity) (fun x _ => by positivity) fun x _ => ?_
    have : |p.W x| ≠ 0 := abs_ne_zero.mpr (hW x).ne
    field_simp
  have low : ∑ x, |p.W x| * d x ^ 2
      ≤ ∑ i, -(cConst p i * cEps i) * (rtr (cOp i * (M * Mᴴ)) - rtr (cOp i * (Mᴴ * M))) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun x _ => ?_
    rw [Fintype.sum_option]
    have e : |p.W x| * d x ^ 2 = -(cConst p (x, none) * cEps (x, none))
        * (rtr (cOp (x, none) * (M * Mᴴ)) - rtr (cOp (x, none) * (Mᴴ * M))) ^ 2 := by
      simp only [cConst, cEps, cOp, mul_one, abs_of_neg (hW x), hd]
    rw [e]
    exact le_add_of_nonneg_right (sum_nonneg fun a _ => mul_nonneg (by linarith [cConst_cEps hp (x, some a)]) (sq_nonneg _))
  rw [sd] at cs
  refine div_le_of_le_mul₀ (sum_nonneg fun x _ => by positivity) (le_trans (sum_nonneg fun x _ => by positivity) low) ?_
  rw [mul_comm]
  exact cs.trans (mul_le_mul_of_nonneg_left low (sum_nonneg fun x _ => by positivity))

/-! ## The theorems -/

/-- The lowest energy is attained: it is the minimum of `<ψ, H ψ>` over the normalised states of the sector. -/
theorem energy_attained {p : Params Λ} (hp : p.Good) {N₁ N₂ : ℕ} (h₁ : N₁ ≤ 2 * Fintype.card Λ) (h₂ : N₂ ≤ 2 * Fintype.card Λ) :
    IsLeast (quad (Ham p) '' Sector Λ N₁ N₂) (energy p N₁ N₂) := by
  have hne := (Sector_nonempty (Λ := Λ) h₁ h₂).image (quad (Ham p))
  have hK : IsCompact (quad (Ham p) '' Sector Λ N₁ N₂) := by
    rw [Ham_eq, Sector_eq, image_eq Theta_unit (tw_layerHam hp) (cConst p) cEps tw_cOp (Y := con N₂) (fun _ => num_con_tw N₂)]
    exact (isCompact_Sec _ _).image (continuous_en _ _ _)
  exact ⟨hK.sInf_mem hne, fun _ h => csInf_le hK.bddBelow h⟩

/-- The same without double occupancy. -/
theorem energyTJ_attained {p : Params Λ} (hp : p.Good) {N₁ N₂ : ℕ} (h₁ : N₁ ≤ Fintype.card Λ) (h₂ : N₂ ≤ Fintype.card Λ) :
    IsLeast (quad (Ham p) '' SectorTJ Λ N₁ N₂) (energyTJ p N₁ N₂) := by
  have hne := (SectorTJ_nonempty (Λ := Λ) h₁ h₂).image (quad (Ham p))
  have hK : IsCompact (quad (Ham p) '' SectorTJ Λ N₁ N₂) := by
    rw [Ham_eq, SectorTJ_eq, image_eq Theta_unit (tw_layerHam hp) (cConst p) cEps tw_cOp (conTJ_tw N₂)]
    exact (isCompact_Sec _ _).image (continuous_en _ _ _)
  exact ⟨hK.sInf_mem hne, fun _ h => csInf_le hK.bddBelow h⟩

theorem remainder_nonneg {p : Params Λ} (hp : p.Good) (M : Matrix (Conf Λ) (Conf Λ) ℂ) :
    0 ≤ ∑ i, -(cConst p i * cEps i) * (rtr (cOp i * (M * Mᴴ)) - rtr (cOp i * (Mᴴ * M))) ^ 2 :=
  sum_nonneg fun i _ => mul_nonneg (by linarith [cConst_cEps hp i]) (sq_nonneg _)

/-- **The pairing inequality (B)** for two layers of electrons. -/
theorem pairing {p : Params Λ} (hp : p.Good) {N₁ N₂ : ℕ} (h₁ : N₁ ≤ 2 * Fintype.card Λ) (h₂ : N₂ ≤ 2 * Fintype.card Λ) :
    energy p N₁ N₁ + energy p N₂ N₂ ≤ 2 * energy p N₁ N₂ := by
  have := lowest_ineq Theta_unit (tw_layerHam hp) (cConst p) cEps tw_cOp cOp_star (cConst_cEps hp)
    (X := con N₁) (Y := con N₂) (fun _ => num_con_tw N₁) (fun _ => num_con_tw N₂) (fun _ => num_con_star N₁)
    (fun _ => num_con_star N₂) (Sector_eq (Λ := Λ) N₁ N₂ ▸ Sector_nonempty h₁ h₂) 0 (fun M _ => remainder_nonneg hp M)
  simpa only [energy, Ham_eq, Sector_eq, add_zero] using this

/-- **Pair binding is not negative**: two more electrons cost at most twice as much as one. -/
theorem pair_binding_nonneg {p : Params Λ} (hp : p.Good) {N : ℕ} (hN : N + 1 ≤ 2 * Fintype.card Λ) :
    0 ≤ 2 * energy p N (N + 1) - energy p N N - energy p (N + 1) (N + 1) := by
  linarith [pairing hp (N₁ := N) (by omega) hN]

/-- **The pairing inequality with the cost of the charge difference.** -/
theorem pairing_gap {p : Params Λ} (hp : p.Good) (hW : ∀ x, p.W x < 0) {N₁ N₂ : ℕ} (h₁ : N₁ ≤ 2 * Fintype.card Λ)
    (h₂ : N₂ ≤ 2 * Fintype.card Λ) :
    energy p N₁ N₁ + energy p N₂ N₂ + ((N₁ : ℝ) - N₂) ^ 2 / ∑ x, 1 / |p.W x| ≤ 2 * energy p N₁ N₂ := by
  have := lowest_ineq Theta_unit (tw_layerHam hp) (cConst p) cEps tw_cOp cOp_star (cConst_cEps hp)
    (X := con N₁) (Y := con N₂) (fun _ => num_con_tw N₁) (fun _ => num_con_tw N₂) (fun _ => num_con_star N₁)
    (fun _ => num_con_star N₂) (Sector_eq (Λ := Λ) N₁ N₂ ▸ Sector_nonempty h₁ h₂) _
    (fun M hM => charge_gap hp hW (hM.1 ()) (hM.2.1 ()) hM.2.2)
  simpa only [energy, Ham_eq, Sector_eq] using this

/-- **Pair binding is positive** if the density term between the layers is attractive on every rung. -/
theorem pair_binding_pos [Nonempty Λ] {p : Params Λ} (hp : p.Good) (hW : ∀ x, p.W x < 0) {N : ℕ}
    (hN : N + 1 ≤ 2 * Fintype.card Λ) :
    0 < 2 * energy p N (N + 1) - energy p N N - energy p (N + 1) (N + 1) := by
  have h := pairing_gap hp hW (N₁ := N) (by omega) hN
  have h0 : 0 < ((N : ℝ) - (N + 1 : ℕ)) ^ 2 / ∑ x, 1 / |p.W x| := by
    refine div_pos (by push_cast; norm_num) (sum_pos (fun x _ => ?_) univ_nonempty)
    exact one_div_pos.mpr (abs_pos.mpr (hW x).ne)
  linarith

/-- The pairing inequality without double occupancy. -/
theorem pairingTJ {p : Params Λ} (hp : p.Good) {N₁ N₂ : ℕ} (h₁ : N₁ ≤ Fintype.card Λ) (h₂ : N₂ ≤ Fintype.card Λ) :
    energyTJ p N₁ N₁ + energyTJ p N₂ N₂ ≤ 2 * energyTJ p N₁ N₂ := by
  have := lowest_ineq Theta_unit (tw_layerHam hp) (cConst p) cEps tw_cOp cOp_star (cConst_cEps hp)
    (X := conTJ N₁) (Y := conTJ N₂) (conTJ_tw N₁) (conTJ_tw N₂) (conTJ_star N₁) (conTJ_star N₂)
    (SectorTJ_eq (Λ := Λ) N₁ N₂ ▸ SectorTJ_nonempty h₁ h₂) 0 (fun M _ => remainder_nonneg hp M)
  simpa only [energyTJ, Ham_eq, SectorTJ_eq, add_zero] using this

/-- The pairing inequality without double occupancy, with the cost of the charge difference. -/
theorem pairingTJ_gap {p : Params Λ} (hp : p.Good) (hW : ∀ x, p.W x < 0) {N₁ N₂ : ℕ} (h₁ : N₁ ≤ Fintype.card Λ)
    (h₂ : N₂ ≤ Fintype.card Λ) :
    energyTJ p N₁ N₁ + energyTJ p N₂ N₂ + ((N₁ : ℝ) - N₂) ^ 2 / ∑ x, 1 / |p.W x| ≤ 2 * energyTJ p N₁ N₂ := by
  have := lowest_ineq Theta_unit (tw_layerHam hp) (cConst p) cEps tw_cOp cOp_star (cConst_cEps hp)
    (X := conTJ N₁) (Y := conTJ N₂) (conTJ_tw N₁) (conTJ_tw N₂) (conTJ_star N₁) (conTJ_star N₂)
    (SectorTJ_eq (Λ := Λ) N₁ N₂ ▸ SectorTJ_nonempty h₁ h₂) _
    (fun M hM => charge_gap hp hW (hM.1 none) (hM.2.1 none) hM.2.2)
  simpa only [energyTJ, Ham_eq, SectorTJ_eq] using this

/-! ## Two t-J layers on a graph -/

/-- Two `t-J` layers on the graph `G`: `-t ∑ (c*_x c_y + h.c.) + J' ∑ (S_x·S_y - n_x n_y/4)` over the bonds of each layer and
`J ∑ (S_x1·S_x2 - n_x1 n_x2/4)` over the rungs (sums over ordered pairs count every bond twice). -/
noncomputable def tJ (G : SimpleGraph Λ) [DecidableRel G.Adj] (t J' J : ℝ) : Params Λ where
  A x y := if G.Adj x y then -t else 0
  U _ := 0
  K x y := if G.Adj x y then J' / 2 else 0
  V x y := if G.Adj x y then -J' / 8 else 0
  J _ := J
  W _ := -J / 4

omit [LinearOrder Λ] [Fintype Λ] in
theorem tJ_good (G : SimpleGraph Λ) [DecidableRel G.Adj] (t J' : ℝ) {J : ℝ} (hJ : 0 ≤ J) : (tJ G t J' J).Good where
  A_symm x y := by simp only [tJ, G.adj_comm]
  K_symm x y := by simp only [tJ, G.adj_comm]
  V_symm x y := by simp only [tJ, G.adj_comm]
  J_nonneg _ := hJ
  W_nonpos _ := by simp only [tJ]; linarith

/-- **Two t-J layers coupled by exchange only**: on every finite graph, for every filling, all `t`, `J'` and `J > 0`, the pair binding is at
least `J / (4 |Λ|)`. -/
theorem tJ_binding [Nonempty Λ] (G : SimpleGraph Λ) [DecidableRel G.Adj] (t J' : ℝ) {J : ℝ} (hJ : 0 < J) {N : ℕ}
    (hN : N + 1 ≤ Fintype.card Λ) :
    J / (4 * Fintype.card Λ) ≤ 2 * energyTJ (tJ G t J' J) N (N + 1) - energyTJ (tJ G t J' J) N N
      - energyTJ (tJ G t J' J) (N + 1) (N + 1) := by
  have h := pairingTJ_gap (tJ_good G t J' hJ.le) (fun _ => by simp only [tJ]; linarith) (N₁ := N) (by omega) hN
  have hc : (0 : ℝ) < Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  have e : ((N : ℝ) - (N + 1 : ℕ)) ^ 2 / ∑ x : Λ, 1 / |(tJ G t J' J).W x| = J / (4 * Fintype.card Λ) := by
    have a : ∀ x : Λ, 1 / |(tJ G t J' J).W x| = 4 / J := fun x => by
      have : (tJ G t J' J).W x = -(J / 4) := by simp only [tJ]; ring
      rw [this, abs_neg, abs_of_pos (by positivity), one_div_div]
    rw [sum_congr rfl fun x _ => a x, sum_const, card_univ, nsmul_eq_mul]
    push_cast; field_simp; ring
  rw [e] at h
  linarith

end Bilayer

#print axioms Bilayer.pairing_abstract
#print axioms Bilayer.cc_car
#print axioms Bilayer.Ham_isHermitian
#print axioms Bilayer.energy_attained
#print axioms Bilayer.energyTJ_attained
#print axioms Bilayer.pairing
#print axioms Bilayer.pair_binding_nonneg
#print axioms Bilayer.pairing_gap
#print axioms Bilayer.pair_binding_pos
#print axioms Bilayer.pairingTJ
#print axioms Bilayer.pairingTJ_gap
#print axioms Bilayer.tJ_binding
