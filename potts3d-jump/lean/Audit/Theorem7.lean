/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT4Final7
import Audit.Theorem18

/-!
# Theorem 1.1 of the paper, both parts, in other words
`wt` and `share` are the weight of a colouring and the expected share of one colour on the nearest-neighbour graph (a `SimpleGraph`, file `Audit/Model.lean`).
-/

open Finset Filter Topology

namespace Audit

/-- **Theorem 1.1 for `q` colours, in other words**, with `δ` half of the jump. `p` is the pressure: the limit of `L⁻³ log Z` for `L = 2^k`. `θ β` (`β > 0`) is the
iterated limit of the share of the favoured colour: first `L → ∞`, then `ζ ↓ 0`. `θ` is nondecreasing, continuous from the right and at least `1/q`. There is a `β' > 0` with
`θ < 1/2` exactly below `β'`; the left limit of `θ` at `β'` is at most `1/2 - δ`, the value at `β'` at least `1/2 + δ`; `β' ≥ β_c = inf {β > 0 : θ β > 1/q}`; and the left
derivative of `β ↦ p β 0` at `β'` is smaller than the right derivative. -/
def Words (q : ℕ) (δ : ℝ) : Prop := ∃ (p : ℝ → ℝ → ℝ) (θ : ℝ → ℝ),
    (∀ β ζ : ℝ, Tendsto (fun k : ℕ => Real.log (∑ s : (Fin 3 → ZMod (2 ^ k)) → Fin q, wt β ζ s) / ((2 ^ k : ℕ) : ℝ) ^ 3) atTop (𝓝 (p β ζ))) ∧
    (∀ β > 0, ∀ ε > 0, ∃ r > 0, ∀ ζ, 0 < ζ → ζ < r → ∀ᶠ k : ℕ in atTop, |share q (2 ^ k) β ζ - θ β| < ε) ∧
    MonotoneOn θ (Set.Ioi 0) ∧ (∀ β > 0, Tendsto θ (𝓝[>] β) (𝓝 (θ β))) ∧ (∀ β > 0, 1 / (q : ℝ) ≤ θ β) ∧
    ∃ β' > 0, (∃ l, Tendsto θ (𝓝[<] β') (𝓝 l) ∧ l ≤ 1 / 2 - δ) ∧ 1 / 2 + δ ≤ θ β' ∧ (∀ β > 0, θ β < 1 / 2 ↔ β < β') ∧
      sInf {β | 0 < β ∧ 1 / (q : ℝ) < θ β} ≤ β' ∧
      ∃ eL eR : ℝ, eL < eR ∧ HasDerivWithinAt (fun β => p β 0) eL (Set.Iio β') β' ∧ HasDerivWithinAt (fun β => p β 0) eR (Set.Ioi β') β'

theorem words {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) (h : Potts.FullJump (m + 1) δ) : Words (m + 1) δ := by
  obtain ⟨p, θ, hp, hθ, hmo, β', hβ', hlo, hhi, hE⟩ := h
  obtain ⟨θ', hθ', hlow⟩ := Potts.exists_density hp
  have hge := hhi β' le_rfl
  refine ⟨p, θ, fun β ζ => ?_, fun β hβ ε hε => order_parameter (by omega) hp hθ hβ hε, hmo, fun β hβ => right_cont hp hθ hβ, fun β hβ => ?_, β', hβ',
    ?_, hge, ?_, ?_, hE⟩
  · refine (hp β ζ).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hL : 3 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)
    rw [Potts.press, Z_eq hL]
  · rw [hθ.unique hθ' hβ]; exact hlow β hβ
  · have ub : ∀ y ∈ θ '' Set.Ioo 0 β', y ≤ 1 / 2 - δ := by rintro _ ⟨x, hx, rfl⟩; exact hlo x hx.1 hx.2
    have hne : (Set.Ioo 0 β').Nonempty := Set.nonempty_Ioo.2 hβ'
    exact ⟨_, MonotoneOn.tendsto_nhdsWithin_Ioo_left hne (hmo.mono fun x hx => hx.1) ⟨_, ub⟩, csSup_le (hne.image θ) ub⟩
  · intro β hβ
    refine ⟨fun h => ?_, fun h => by linarith [hlo β hβ h]⟩
    by_contra hc
    linarith [hhi β (not_lt.1 hc)]
  · have h1 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 1)
    have h2 : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h1
    exact csInf_le ⟨0, fun x hx => hx.1.le⟩ ⟨hβ', by linarith⟩

/-- **Theorem 1.1 of the paper**, both parts, for every `q ≥ 7`; for `q ≥ 18` the jump of `θ` is at least `0.2582`. -/
theorem theorem_1_1 {q : ℕ} (hq : 7 ≤ q) : Words q (149 / 5000) ∧ (18 ≤ q → Words q (1291 / 10000)) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  exact ⟨words (by omega) (by norm_num) (Potts.potts_full_7 hq),
    fun h => words (by omega) (by norm_num) ((Potts.potts_jump_18 h).full (by omega) (by norm_num))⟩

end Audit

#print axioms Audit.theorem_1_1
