/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT2Main
import Audit.Model

/-!
# The theorem for `q ≥ 18` in other words
`share` is the expected share of one colour (nearest-neighbour graph as a `SimpleGraph`, file `Audit/Model.lean`).
-/

open Finset Filter Topology

namespace Audit

/-- `θ` is continuous from the right at every `β > 0`. -/
theorem right_cont {m : ℕ} {p : ℝ → ℝ → ℝ} {θ : ℝ → ℝ} (hp : Potts.IsPressure (m + 1) p) (hθ : Potts.IsDensity p θ) {β : ℝ} (hβ : 0 < β) :
    Tendsto θ (𝓝[>] β) (𝓝 (θ β)) := by
  have hm := Potts.theta_mono hp hθ
  have M : MonotoneOn θ (Set.Ioo β (β + 1)) := hm.mono fun x hx => hβ.trans hx.1
  have low : ∀ y ∈ θ '' Set.Ioo β (β + 1), θ β ≤ y := by rintro _ ⟨x, hx, rfl⟩; exact hm hβ (hβ.trans hx.1) hx.1.le
  have hb : BddBelow (θ '' Set.Ioo β (β + 1)) := ⟨θ β, low⟩
  have hne : (Set.Ioo β (β + 1)).Nonempty := Set.nonempty_Ioo.2 (by linarith)
  have h := MonotoneOn.tendsto_nhdsWithin_Ioo_right hne M hb
  have e : sInf (θ '' Set.Ioo β (β + 1)) = θ β := by
    refine le_antisymm (Potts.theta_right hp hθ hβ fun β' h' => ?_) (le_csInf (hne.image θ) low)
    have h1 : β < min β' (β + 1 / 2) := lt_min h' (by linarith)
    have h2 : min β' (β + 1 / 2) < β + 1 := (min_le_right _ _).trans_lt (by linarith)
    exact (csInf_le hb ⟨_, ⟨h1, h2⟩, rfl⟩).trans (hm (hβ.trans h1) (hβ.trans h') (min_le_left _ _))
  rwa [e] at h

/-- The iterated limit determines `θ β`. -/
theorem iter_unique {q : ℕ} {β a b : ℝ}
    (ha : ∀ ε > 0, ∃ δ > 0, ∀ ζ, 0 < ζ → ζ < δ → ∀ᶠ k : ℕ in atTop, |share q (2 ^ k) β ζ - a| < ε)
    (hb : ∀ ε > 0, ∃ δ > 0, ∀ ζ, 0 < ζ → ζ < δ → ∀ᶠ k : ℕ in atTop, |share q (2 ^ k) β ζ - b| < ε) : a = b := by
  by_contra hne
  have hpos : 0 < |a - b| / 2 := by have := abs_pos.2 (sub_ne_zero.2 hne); linarith
  obtain ⟨d, hd, h1⟩ := ha _ hpos
  obtain ⟨e, he, h2⟩ := hb _ hpos
  have hm : 0 < min d e := lt_min hd he
  obtain ⟨k, k1, k2⟩ := ((h1 (min d e / 2) (by linarith) (by linarith [min_le_left d e])).and
    (h2 (min d e / 2) (by linarith) (by linarith [min_le_right d e]))).exists
  have h3 := abs_sub_le a (share q (2 ^ k) β (min d e / 2)) b
  rw [abs_sub_comm a (share q (2 ^ k) β (min d e / 2))] at h3
  linarith

/-- **Part (1) of Theorem 1.1 of the paper for `q ≥ 18`, in other words.** `θ β` (`β > 0`) is the iterated limit of the share of the favoured colour,
`θ` is nondecreasing, continuous from the right and at least `1/q`; there is exactly one `β'` as in the last line: the left limit of `θ` at `β'` is at most `0.3709`, the
value at `β'` at least `0.6291`; and `β' ≥ β_c = inf {β > 0 : θ β > 1/q}`. -/
theorem audit_18 {q : ℕ} (hq : 18 ≤ q) : ∃ θ : ℝ → ℝ,
    (∀ β > 0, ∀ ε > 0, ∃ δ > 0, ∀ ζ, 0 < ζ → ζ < δ → ∀ᶠ k : ℕ in atTop, |share q (2 ^ k) β ζ - θ β| < ε) ∧
    MonotoneOn θ (Set.Ioi 0) ∧ (∀ β > 0, Tendsto θ (𝓝[>] β) (𝓝 (θ β))) ∧ (∀ β > 0, 1 / (q : ℝ) ≤ θ β) ∧
    ∃ β' > 0, (∃ l, Tendsto θ (𝓝[<] β') (𝓝 l) ∧ l ≤ 3709 / 10000) ∧ 6291 / 10000 ≤ θ β' ∧ (∀ β > 0, θ β ≤ 3709 / 10000 ↔ β < β')
      ∧ sInf {β | 0 < β ∧ 1 / (q : ℝ) < θ β} ≤ β' := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  obtain ⟨p, θ, hp, hθ, hm, β', hβ', hlo, hhi⟩ := Potts.potts_jump_18 hq
  obtain ⟨θ', hθ', hlow⟩ := Potts.exists_density hp
  norm_num at hlo hhi
  have hge := hhi β' le_rfl
  refine ⟨θ, fun β hβ ε hε => order_parameter (by omega) hp hθ hβ hε, hm, fun β hβ => right_cont hp hθ hβ, fun β hβ => ?_, β', hβ', ?_, hge, ?_, ?_⟩
  · rw [hθ.unique hθ' hβ]; exact hlow β hβ
  · have ub : ∀ y ∈ θ '' Set.Ioo 0 β', y ≤ 3709 / 10000 := by rintro _ ⟨x, hx, rfl⟩; exact hlo x hx.1 hx.2
    have hne : (Set.Ioo 0 β').Nonempty := Set.nonempty_Ioo.2 hβ'
    exact ⟨_, MonotoneOn.tendsto_nhdsWithin_Ioo_left hne (hm.mono fun x hx => hx.1) ⟨_, ub⟩, csSup_le (hne.image θ) ub⟩
  · intro β hβ
    refine ⟨fun h => ?_, fun h => hlo β hβ h⟩
    by_contra hc
    linarith [hhi β (not_lt.1 hc)]
  · refine csInf_le ⟨0, fun x hx => hx.1.le⟩ ⟨hβ', lt_of_lt_of_le ?_ hge⟩
    have h1 : (18 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hq
    exact (one_div_le_one_div_of_le (by norm_num) h1).trans_lt (by norm_num)

/-- The full statement is false for `δ > 1/2 - 1/q`; so for `q = 2` (Ising) and every `δ > 0`. -/
theorem full_delta_le {m : ℕ} {δ : ℝ} (h : Potts.JumpStatement (m + 1) δ) : δ ≤ 1 / 2 - 1 / ((m + 1 : ℕ) : ℝ) := by
  obtain ⟨p, θ, hp, hθ, _, β', hβ', hlo, _⟩ := h
  obtain ⟨θ', hθ', hlow⟩ := Potts.exists_density hp
  have h0 : 0 < β' / 2 := by linarith
  have h1 := hlow _ h0
  rw [← hθ.unique hθ' h0] at h1
  linarith [hlo _ h0 (by linarith)]

theorem full_not_two {δ : ℝ} (hδ : 0 < δ) : ¬ Potts.JumpStatement 2 δ := fun h => by
  have := full_delta_le (m := 1) h; norm_num at this; linarith

end Audit

#print axioms Audit.audit_18
#print axioms Audit.iter_unique
#print axioms Audit.full_not_two
