/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Law
import RotatorCurrents.NineB
import RotatorCurrents.NineC

/-! # Lemma 5.2 (v), (vi) -/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RotatorCurrents

noncomputable section

variable {V E₀ : Type*} [Fintype V] [Fintype E₀] {src tgt : E₀ → V} {b : E₀ → ℝ} {x v X O : V}

/-- **Lemma 5.2 (v).** For the sum of independent currents `X → v`, `v → O` and a set `Q` (the sphere `|q - v| = n`): the walk visits `x`, and a strand
through `v` reaches `Q`. -/
theorem sum_through (hb : ∀ e, 0 ≤ b e) (Q : Finset V) (hXO : X ≠ O) (hX : X ≠ x) (hO : O ≠ x) (hXv : X ≠ v) (hOv : O ≠ v) (hxv : x ≠ v) (hvQ : v ∉ Q)
    (hxQ : x ∉ Q) (hXQ : X ∉ Q) (hOQ : O ∉ Q) :
    corr src tgt b (pt X - pt v) * corr src tgt b (pt O - pt v)
        * prob₂ src tgt b (pt X + pt O - (2 : ℤ) • pt v) (pt X - pt O) (fun _ pos π => Meets pos π X x ∧ Through pos π v Q)
      ≤ 2 * (corr src tgt b (pt X - pt v) * corr src tgt b (pt O - pt v)
          * prob₂ src tgt b (pt X + pt O - (2 : ℤ) • pt v) (pt X - pt O) (fun _ pos π => Meets pos π X x ∧ Meets pos π X v))
        + 2 * ∑ q ∈ Q, corr src tgt b (pt X + pt O + pt q - (2 : ℤ) • pt v - pt x) * corr src tgt b (pt x - pt q) := by
  have := law_le_add (src := src) (tgt := tgt) hb (s₀ := pt X + pt O - (2 : ℤ) • pt v) (s := pt X - pt O) (s₁ := pt X - pt v) (s₂ := pt O - pt v)
    (by rw [two_smul]; abel) (by abel) (Q ×ˢ (univ : Finset Bool))
    (t := fun j => pt X + pt O - (2 : ℤ) • pt x - (2 : ℤ) • pt v + (2 : ℤ) • pt j.1)
    (t₁ := fun j => pt X + pt O + pt j.1 - (2 : ℤ) • pt v - pt x) (t₂ := fun j => pt x - pt j.1)
    (fun j _ => by simp only [two_smul]; abel) (fun j _ => by simp only [two_smul]; abel) 2
    (P := fun _ pos π => Meets pos π X x ∧ Through pos π v Q) (P' := fun _ pos π => Meets pos π X x ∧ Meets pos π X v) fun n f => by
      have h := card_through (pos := posOf src tgt f) Q hXO hX hO hXv hOv hxv hvQ hxQ hXQ hOQ
      have e : ∑ j ∈ Q ×ˢ (univ : Finset Bool), (orient (posOf src tgt f) (pt X + pt O - (2 : ℤ) • pt x - (2 : ℤ) • pt v + (2 : ℤ) • pt j.1)).card
          = 2 * ∑ q ∈ Q, (orient (posOf src tgt f) (pt X + pt O - (2 : ℤ) • pt x - (2 : ℤ) • pt v + (2 : ℤ) • pt q)).card := by
        rw [sum_product]
        simp only [sum_const, Finset.card_univ, Fintype.card_bool, smul_eq_mul, ← mul_sum]
      rw [e, mul_assoc]
      exact inst_le_add _ _ _ _ _ _ _ h
  rw [sum_product] at this
  simp only [sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, ← mul_sum] at this
  exact_mod_cast this

/-- **Lemma 5.2 (vi).** The walk visits `x`, but only between its first and its last visit of `B`; `D` is the boundary of `B`. -/
theorem sum_inside (hb : ∀ e, 0 ≤ b e) (B D : Finset V) (hDB : D ⊆ B) (hD : ∀ e, (src e ∈ B → tgt e ∉ B → src e ∈ D) ∧ (tgt e ∈ B → src e ∉ B → tgt e ∈ D))
    (hXO : X ≠ O) (hX : X ∉ B) (hO : O ∉ B) (hx : x ∉ B) (hXx : X ≠ x) (hOx : O ≠ x) :
    corr src tgt b (pt X - pt v) * corr src tgt b (pt O - pt v)
        * prob₂ src tgt b (pt X + pt O - (2 : ℤ) • pt v) (pt X - pt O) (fun _ pos π => Inside pos π X O x B)
      ≤ 2 * ∑ q ∈ D, ∑ p ∈ D, corr src tgt b (pt X + pt O + pt x - pt v - pt p - pt q) * corr src tgt b (pt p + pt q - pt v - pt x) := by
  have := law_le (src := src) (tgt := tgt) hb (s₀ := pt X + pt O - (2 : ℤ) • pt v) (s := pt X - pt O) (s₁ := pt X - pt v) (s₂ := pt O - pt v)
    (by rw [two_smul]; abel) (by abel) (D ×ˢ D ×ˢ (univ : Finset Bool))
    (t := fun j => pt X + pt O - (2 : ℤ) • pt j.1 - (2 : ℤ) • pt j.2.1 + (2 : ℤ) • pt x)
    (t₁ := fun j => pt X + pt O + pt x - pt v - pt j.2.1 - pt j.1) (t₂ := fun j => pt j.2.1 + pt j.1 - pt v - pt x)
    (fun j _ => by simp only [two_smul]; abel) (fun j _ => by simp only [two_smul]; abel)
    (P := fun _ pos π => Inside pos π X O x B) fun n f => by
      refine (card_inside (pos := posOf src tgt f) B D hDB (fun h h1 h2 => ?_) hXO hX hO hx hXx hOx).trans (Nat.mul_le_mul_right _ ?_)
      · rcases h with ⟨i, t⟩
        cases t
        · exact (hD (f i)).1 h1 h2
        · exact (hD (f i)).2 h1 h2
      · rw [sum_product]
        refine sum_le_sum fun q hq => ?_
        rw [sum_product]
        simp only [sum_const, Finset.card_univ, Fintype.card_bool, smul_eq_mul, ← mul_sum]
        rw [← add_sum_erase D _ hq]
        omega
  rw [sum_product] at this
  simp only [sum_product, sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, ← mul_sum] at this
  exact_mod_cast this

end

end RotatorCurrents
