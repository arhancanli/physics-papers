/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Spin
import RotatorCurrents.Ten
import RotatorCurrents.Mono
import RotatorCurrents.Pairings
import RotatorCurrents.After
import RotatorCurrents.Four
import RotatorCurrents.Symmetric
import RotatorCurrents.Double

/-! # Summary: the finite statements of the paper, in its words

Paper: "Gaussian scaling limits of the four-dimensional plane rotator, uniformly up to the critical point from below", Sections 3 to 5.
Notation there and here: `O_S(s)` = `(orient pos s).card`, `M_S` = `choicesOff pos ∅ s`, `N(event)` = number of pairs (orientation, matching) in the
event, `<∏ p_x^{s_x}>` = `corr src tgt b s`.

The weights of walks and what follows from them (Lemmas 3.1 to 3.8 of the published version) are in `LocalTime`, `Split`, `Convolve`, `Walk`, `Tree`, `First`,
`After`, `Four`; reflections (Lemmas 2.1 and 5.3) in `Reflect`, `Symmetric`.

NOT here: the first bound of (3.5) for coinciding points, closed walks, reflections in planes that cut bonds, the infrared bound, the choice of scales (Proposition 4.2 (c),
(f)), infinite volume, and the theorem on scaling limits. -/

open Finset
open scoped Classical Nat

namespace RotatorCurrents

section one_multigraph
variable {V E : Type*} [Fintype V] [Fintype E] {pos : Half E → V}

/-- The number of matched orientations is `O_S(s)` times a number that depends on the multigraph and the divergence only; at a vertex with divergence
`-1, 0, 1` it is `max(in, out)!`. -/
theorem matchings (s : V → ℤ) : (cfg pos ∅ s).card = (orient pos s).card * choicesOff pos ∅ s ∧
    ((∃ a : E → Bool, div pos a = s) → ∀ v, (s v).natAbs ≤ 1 → choices pos s v = ((deg pos v + (s v).natAbs) / 2)!) :=
  ⟨card_cfg ∅ s, fun h _ hv => choices_small hv h⟩

/-- Lemma 3.2 for one multigraph. -/
theorem lemma_two_count {x y v : V} (hxy : x ≠ y) (hx : x ≠ v) (hy : y ≠ v) :
    ((cfg pos ∅ (pt x - pt y)).filter fun c => Meets pos c.2 x v).card = (orient pos (pt x + pt y - (2 : ℤ) • pt v)).card * choicesOff pos ∅ (pt x - pt y) :=
  card_visit hxy hx hy

/-- Lemma 4.1, which is also the count in Proposition 4.2 (b). -/
theorem lemma_nine_a {U : Set V} {s : V → ℤ} {i p x : V} (hp : p ∉ U) (hx : x ∉ U) (hi : i ∉ U) (hpx : p ≠ x) (sp : s p = 0) (sx : s x = 0) (si : s i = 1) :
    ((cfg pos U s).filter fun c => MeetsBefore pos c.2 i p x).card ≤ (orient pos (s - (2 : ℤ) • pt p + (2 : ℤ) • pt x)).card * choicesOff pos U s :=
  card_order hp hx hi hpx sp sx si

/-- Proposition 4.2 (e): loops, and arcs from `u` to `u`, through `w` and `w'`. The paper has the factor `1/2` in addition. -/
theorem proposition_eight_e {U : Set V} {s : V → ℤ} {u w w' : V} (hu : u ∈ U) (hw : w ∉ U) (hw' : w' ∉ U) (hww : w ≠ w') (sw : s w = 0) (sw' : s w' = 0) :
    ((cfg pos U s).filter fun c => LoopThrough pos c.2 u w w').card
      ≤ (deg pos w / 2 + 1) * (deg pos w' / 2 + 1) * ((orient pos (s - (2 : ℤ) • pt w + (2 : ℤ) • pt w')).card * choicesOff pos U s) :=
  card_loops_le hu hw hw' hww sw sw'

end one_multigraph

section graph
variable {V E₀ : Type*} [Fintype V] [Fintype E₀] {src tgt : E₀ → V} {b : E₀ → ℝ}

/-- `<∏ p_x^{s_x}> = Z_s / Z_0`, and `Z_s` is a sum over multigraphs that converges absolutely. -/
theorem currents (s : V → ℤ) : ((corr src tgt b s : ℝ) : ℂ) = spinZ src tgt b s / spinZ src tgt b 0 ∧
    Summable fun n => ∑ f : Fin n → E₀, wt b f * ((orient (posOf src tgt f) s).card : ℝ) :=
  ⟨corr_eq_mean s, summable_total fun _ f => orient_le f s⟩

/-- Identity (3.2). -/
theorem identity_three_one (s₁ s₂ : V → ℤ) :
    total b (fun _ f => ((orient (posOf src tgt f) (s₁ + s₂)).card : ℝ) * (orient (posOf src tgt f) (s₁ - s₂)).card) = Zc src tgt b s₁ * Zc src tgt b s₂ :=
  two_orientations s₁ s₂

/-- Lemma 3.2: `G(x,y) P(w meets v) = V(x,y;v)`. -/
theorem lemma_two (hb : ∀ e, 0 ≤ b e) {x y v : V} (hxy : x ≠ y) (hx : x ≠ v) (hy : y ≠ v) :
    corr src tgt b (pt x - pt y) * prob src tgt b ∅ (pt x - pt y) (fun _ pos π => Meets pos π x v) = corr src tgt b (pt x + pt y - (2 : ℤ) • pt v) :=
  walk_visits hb hxy hx hy

end graph

end RotatorCurrents
