/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Law

/-! # Proposition 4.2 (e): the strands of `x` and of `o`

In the matched orientation `a''` of (d) the strand from `x` ends at `u`, and so does the strand from `o`. Before the reversal (which keeps the matching)
the first is the strand from `x` up to its first visit of `u`, the second the strand of `o` followed backwards up to its first visit of `u`. -/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RotatorCurrents

noncomputable section

section one_multigraph
variable {V E : Type*} [Fintype E] {pos : Half E → V} {U : Set V} {a : E → Bool} {π : Half E → Half E} {s : V → ℤ} {i p x : V}

lemma div_not (a : E → Bool) : div pos (fun e => !a e) = -div pos a := funext fun v => by
  simp only [div, Pi.neg_apply, ← sum_neg_distrib]
  exact sum_congr rfl fun h _ => sg_compl a h

lemma matching_not (hπ : Matching pos U a π) : Matching pos U (fun e => !a e) π where
  invol := hπ.invol
  same := hπ.same
  sign h hh := by rw [out_not, out_not, hπ.sign h hh]
  cut := hπ.cut
  maximal h g hh hg h1 h2 := by rw [out_not, out_not, hπ.maximal h g hh hg h1 h2]

/-- Reversal of all edges. -/
lemma card_cfg_neg (U : Set V) (s : V → ℤ) (R : (Half E → Half E) → Prop) :
    ((cfg pos U s).filter fun c => R c.2).card = ((cfg pos U (-s)).filter fun c => R c.2).card := by
  have go : ∀ s, ∀ c ∈ (cfg pos U s).filter (fun c => R c.2), ((fun e => !c.1 e, c.2) : (E → Bool) × (Half E → Half E)) ∈ (cfg pos U (-s)).filter (fun c => R c.2) := by
    intro s c hc
    obtain ⟨h1, h2⟩ := mem_filter.1 hc
    obtain ⟨h3, h4⟩ := mem_cfg.1 h1
    exact mem_filter.2 ⟨mem_cfg.2 ⟨matching_not h3, by rw [div_not, h4]⟩, h2⟩
  refine card_nbij' (fun c => (fun e => !c.1 e, c.2)) (fun c => (fun e => !c.1 e, c.2)) (fun c hc => mem_coe.2 (go s c (mem_coe.1 hc)))
    (fun c hc => ?_) (fun c _ => by simp) (fun c _ => by simp)
  have := go (-s) c (mem_coe.1 hc)
  rw [neg_neg] at this; exact mem_coe.2 this

variable [Fintype V]

/-- Lemma 4.1 for the strand that ends at `i`, followed backwards. -/
theorem card_order_end (hp : p ∉ U) (hx : x ∉ U) (hi : i ∉ U) (hpx : p ≠ x) (sp : s p = 0) (sx : s x = 0) (si : s i = -1) :
    ((cfg pos U s).filter fun c => MeetsBefore pos c.2 i p x).card
      ≤ (orient pos (s + (2 : ℤ) • pt p - (2 : ℤ) • pt x)).card * choicesOff pos U s := by
  rw [card_cfg_neg U s fun π => MeetsBefore pos π i p x]
  refine (card_order (s := -s) hp hx hi hpx (by simp [sp]) (by simp [sx]) (by simp [si])).trans (le_of_eq ?_)
  rw [← card_orient_neg pos (s + (2 : ℤ) • pt p - (2 : ℤ) • pt x), choicesOff_congr (s := -s) (s' := s) fun w _ => by simp]
  congr 3; abel

end one_multigraph

variable {V E₀ : Type*} [Fintype V] [Fintype E₀] {src tgt : E₀ → V} {b : E₀ → ℝ} {x o u w : V}

/-- **Proposition 4.2 (e), the strand from `x`**: `P(it visits w before u, and then u) ≤ S(x,u;o,w) G(u,w) / G(x,o)`. (The paper has the factor 2.) -/
theorem strand_start (hb : ∀ e, 0 ≤ b e) (hxo : x ≠ o) (hx : x ≠ u) (ho : o ≠ u) (hxw : x ≠ w) (how : o ≠ w) (huw : u ≠ w) :
    corr src tgt b (pt x - pt o) * prob₂ src tgt b (pt x - pt o) (pt x - pt o) (fun _ pos π => MeetsBefore pos π x w u)
      ≤ corr src tgt b (pt x + pt u - pt o - pt w) * corr src tgt b (pt w - pt u) :=
  second_order hb hxo hxw how hx ho huw.symm

/-- **Proposition 4.2 (e), the strand of `o`**: `P(from o backwards it visits w before u, and then u) ≤ S(x,w;o,u) G(u,w) / G(x,o)`. -/
theorem strand_end (hb : ∀ e, 0 ≤ b e) (hxo : x ≠ o) (hx : x ≠ u) (ho : o ≠ u) (hxw : x ≠ w) (how : o ≠ w) (huw : u ≠ w) :
    corr src tgt b (pt x - pt o) * prob₂ src tgt b (pt x - pt o) (pt x - pt o) (fun _ pos π => MeetsBefore pos π o w u)
      ≤ corr src tgt b (pt x + pt w - pt o - pt u) * corr src tgt b (pt u - pt w) := by
  have := law_le (src := src) (tgt := tgt) hb (s₀ := pt x - pt o) (s := pt x - pt o) (s₁ := pt x - pt o) (s₂ := 0) (by simp) (by simp) (univ : Finset (Fin 1))
    (t := fun _ => pt x - pt o + (2 : ℤ) • pt w - (2 : ℤ) • pt u) (t₁ := fun _ => pt x + pt w - pt o - pt u) (t₂ := fun _ => pt u - pt w)
    (fun _ _ => by abel) (fun _ _ => by simp only [two_smul]; abel) (P := fun _ pos π => MeetsBefore pos π o w u) fun n f => by
      simpa using card_order_end (pos := posOf src tgt f) (U := ∅) (s := pt x - pt o) (i := o) (p := w) (x := u) (by simp) (by simp) (by simp) huw.symm
        (by simp [pt, hxw.symm, how.symm]) (by simp [pt, hx.symm, ho.symm]) (by simp [pt, hxo.symm])
  simpa [corr_zero hb] using this

end

end RotatorCurrents
