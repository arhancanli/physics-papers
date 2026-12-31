/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Loops

/-! # Lemma 5.1 (a): the statement -/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RotatorCurrents

noncomputable section

variable {V E : Type*} [Fintype E]
variable {pos : Half E → V} {U W T : Set V} {a : E → Bool} {π ρ : Half E → Half E} {s : V → ℤ} {q u v x X O o : V} {e f h g j k : Half E}

/-- The second case (an arc at `x` through `v` that the walk does not use) is at most as frequent as the first (the walk visits `v`). -/
lemma arc_case (hXO : X ≠ O) (hX : X ≠ x) (hO : O ≠ x) :
    ((cfg pos ∅ (pt X - pt O)).filter fun c => Meets pos c.2 X x ∧ ¬Meets pos c.2 X v ∧
        ∃ h k, pos h = v ∧ Conn (cutAt pos {x} c.2) h k ∧ cutAt pos {x} c.2 k = k).card
      ≤ ((cfg pos ∅ (pt X - pt O)).filter fun c => Meets pos c.2 X x ∧ Meets pos c.2 X v).card := by
  simp only [card_filter]
  rw [sum_cfg, sum_cfg]
  refine sum_le_sum fun a ha => ?_
  have hs := mem_orient.1 ha
  rw [sum_glue (v := x) (U := ∅) (by simp), sum_glue (v := x) (U := ∅) (by simp)]
  refine sum_le_sum fun π hπ => ?_
  have hπ' := mem_mat.1 hπ
  have hπ : Matching pos {x} a π := by rwa [insert_empty_eq] at hπ'
  have cg : ∀ ρ, cutAt pos {x} (glue pos x ρ π) = π := fun ρ => cutAt_glue hπ'
  simp only [cg]
  rw [← card_filter, ← card_filter]
  refine le_of_nonempty fun ⟨ρ₀, h₀⟩ => ?_
  obtain ⟨hρ₀, c1, c2, h, k, k1, k2, k3⟩ := mem_filter.1 h₀
  have P₀ := (mem_mat.1 hρ₀).glue (U := ∅) (by simp) hπ'
  have dX : div pos a X = 1 := by rw [hs]; simp [pt, hXO]
  have dO : div pos a O = -1 := by rw [hs]; simp [pt, hXO.symm]
  have d0 : ∀ w, w ≠ X → w ≠ O → div pos a w = 0 := fun w w1 w2 => by rw [hs]; simp [pt, w1, w2]
  have fr : ∀ k, pos k = x → π k = k := fun k hk => hπ.cut k hk
  obtain ⟨i, i1, i2, i3, i4⟩ := free_one hπ (v := X) (by simpa using hX) (Or.inl dX)
  obtain ⟨j, j1, j2, j3, j4⟩ := free_one hπ (v := O) (by simpa using hO) (Or.inr dO)
  have off : ∀ (ρ : Half E → Half E) k, pos k ≠ x → glue pos x ρ π k = π k := fun ρ k hk => by simp [glue, hk]
  have hij : ∀ (ρ : Half E → Half E) k, Matching pos ∅ a (glue pos x ρ π) → glue pos x ρ π k = k → k = i ∨ k = j := by
    intro ρ k hP hk
    rcases free_cases hP (fun w w1 w2 _ => d0 w w1 w2) (h1 := i) (h2 := j) (fun g g1 g2 => i4 g g1 (by rwa [off ρ g (by rwa [g1])] at g2))
      (fun g g1 g2 => j4 g g1 (by rwa [off ρ g (by rwa [g1])] at g2)) hk with K | K | K
    · exact Or.inl K
    · exact Or.inr K
    · exact absurd K (by simp)
  have link : ∀ ρ, Matching pos ∅ a (glue pos x ρ π) → Conn (glue pos x ρ π) i j := by
    intro ρ hP
    obtain ⟨m1, m2, m3, _⟩ := mate_spec hP.toPairing (h := i) (by rw [off ρ i (by rwa [i1]), i2])
    exact (hij ρ _ hP m1).resolve_left m3 ▸ m2
  -- the piece that leaves `x` for good
  have ci : pos (mate π i) = x := by
    obtain ⟨h', g', a1, a2, a3, a4⟩ := (meets_cut hX).2 c1
    rw [cg] at a2 a4
    obtain rfl := i4 h' a1 a2
    rw [← mate_unique hπ.toPairing i2 (fr g' a3) a4 (fun K => hX (by rw [← i1, ← a3, K]))]; exact a3
  obtain ⟨f1, f2, f3, f4⟩ := mate_spec hπ.toPairing j2
  have fx : pos (mate π j) = x := by
    rcases free_cases hπ (fun w w1 w2 _ => d0 w w1 w2) i4 j4 f1 with K | K | K
    · exfalso
      have := mate_mate hπ.toPairing j2
      rw [K] at this; rw [this, j1] at ci; exact hO ci
    · exact absurd K f3
    · exact K
  have fo : out a (mate π j) = true := by rw [f4, sg_eq_neg.1 (j3.trans dO)]; rfl
  -- the arc at `x` through `v`
  have atx : ∀ k, Conn π h k → π k = k → pos k = x := by
    intro k z1 z2
    rcases free_cases hπ (fun w w1 w2 _ => d0 w w1 w2) i4 j4 z2 with K | K | K
    · exact absurd ⟨i, h, i1, by rw [off ρ₀ i (by rwa [i1]), i2], k1, ((K ▸ z1).symm hπ.invol).glue fr⟩ c2
    · exact absurd ⟨i, h, i1, by rw [off ρ₀ i (by rwa [i1]), i2], k1, (link ρ₀ P₀).trans (((K ▸ z1).symm hπ.invol).glue fr)⟩ c2
    · exact K
  obtain ⟨e, e1, e2, e3⟩ : ∃ e, pos e = x ∧ out a e = true ∧ Conn π e h := by
    obtain ⟨m1, m2, m3, m4⟩ := mate_spec hπ.toPairing k3
    cases o : out a k
    · exact ⟨mate π k, atx _ (k2.trans m2) m1, by rw [m4, o]; rfl, (k2.trans m2).symm hπ.invol⟩
    · exact ⟨k, atx k k2 k3, o, k2.symm hπ.invol⟩
  refine card_le_card_of_injOn (fun ρ k => Equiv.swap e (mate π j) (ρ (Equiv.swap e (mate π j) k))) (fun ρ hρ => ?_) (fun ρ _ ρ' _ hh => ?_)
  · obtain ⟨r1, r2, r3, _⟩ := mem_filter.1 (mem_coe.1 hρ)
    have r1 := mem_mat.1 r1
    have hP := r1.glue (U := ∅) (by simp) hπ'
    have n1 : ¬Conn (glue pos x ρ π) e i := fun K => r3 ⟨i, h, i1, by rw [off ρ i (by rwa [i1]), i2], k1, (K.symm hP.invol).trans (e3.glue fr)⟩
    have n2 : ¬Conn (glue pos x ρ π) e j := fun K => n1 (K.trans ((link ρ hP).symm hP.invol))
    have key := merge_swap hπ r1 (d0 x hX.symm hO.symm) hij (by rwa [i1]) i2 e1 e2 fx fo (f2.symm hπ.invol) n1 n2
    have fi : glue pos x (fun k => Equiv.swap e (mate π j) (ρ (Equiv.swap e (mate π j) k))) π i = i := by rw [off _ i (by rwa [i1]), i2]
    exact mem_coe.2 (mem_filter.2 ⟨mem_mat.2 (swap_matching r1 (e1.trans fx.symm) (e2.trans fo.symm)), ⟨i, e, i1, fi, e1, key⟩,
      ⟨i, h, i1, fi, k1, key.trans (e3.glue fr)⟩⟩)
  · funext k
    have := congrFun hh (Equiv.swap e (mate π j) k)
    simpa using this

variable [Fintype V]

/-- **Lemma 5.1 (a), for every multigraph.** `Q` is any set of vertices (in the paper the sphere `|q - v| = n`). The number of pairs (orientation with
divergence `X - O`, matching) in which the walk visits `x` and some strand, arc or loop visits `v` and `Q` is at most twice the number of those in which
the walk visits `x` and `v`, plus `2 M ∑_q O_S(X + O - 2x - 2v + 2q)`. -/
theorem card_through (Q : Finset V) (hXO : X ≠ O) (hX : X ≠ x) (hO : O ≠ x) (hXv : X ≠ v) (hOv : O ≠ v) (hxv : x ≠ v) (hvQ : v ∉ Q) (hxQ : x ∉ Q)
    (hXQ : X ∉ Q) (hOQ : O ∉ Q) :
    ((cfg pos ∅ (pt X - pt O)).filter fun c => Meets pos c.2 X x ∧ Through pos c.2 v Q).card
      ≤ 2 * ((cfg pos ∅ (pt X - pt O)).filter fun c => Meets pos c.2 X x ∧ Meets pos c.2 X v).card
        + 2 * ((∑ q ∈ Q, (orient pos (pt X + pt O - (2 : ℤ) • pt x - (2 : ℤ) • pt v + (2 : ℤ) • pt q)).card) * choicesOff pos ∅ (pt X - pt O)) := by
  let P2 : (E → Bool) × (Half E → Half E) → Prop := fun c => Meets pos c.2 X x ∧ ¬Meets pos c.2 X v ∧
        ∃ h k, pos h = v ∧ Conn (cutAt pos {x} c.2) h k ∧ cutAt pos {x} c.2 k = k
  let P3 : (E → Bool) × (Half E → Half E) → Prop := fun c => Meets pos c.2 X x ∧
        (∀ h k, pos h = v → Conn (cutAt pos {x} c.2) h k → cutAt pos {x} c.2 k ≠ k) ∧ Through pos c.2 v Q
  have h3 : ((cfg pos ∅ (pt X - pt O)).filter P3).card
      ≤ 2 * ((∑ q ∈ Q, (orient pos (pt X + pt O - (2 : ℤ) • pt x - (2 : ℤ) • pt v + (2 : ℤ) • pt q)).card) * choicesOff pos ∅ (pt X - pt O)) := by
    have g1 := card_glue_le (pos := pos) (s := pt X - pt O) (v := x) (U := ∅) (by simp) P3 (fun c => Meets pos c.2 X x ∧ ∃ q ∈ Q, Looped pos c.2 v q)
      fun a π ρ hπ _ ⟨z1, z2, h, g, z3, z4, z5⟩ => by
        have cg : cutAt pos {x} (glue pos x ρ π) = π := cutAt_glue hπ
        simp only [cg] at z2
        refine ⟨by have := (meets_cut hX).2 z1; rwa [cg] at this, pos g, z4, fun h k k1 k2 k3 => absurd k3 (z2 h k k1 k2), h, g, z3, rfl, ?_⟩
        have := Conn.to_cut (pos := pos) (W := {x}) (fun k hk hkx => ?_) z5
        · rwa [cg] at this
        · rw [cg] at hk; exact z2 h k z3 hk (hπ.cut k (Or.inl hkx))
    rw [insert_empty_eq, card_flip_pred hXO hX hO (fun π => ∃ q ∈ Q, Looped pos π v q)] at g1
    refine g1.trans ?_
    have g2 : ((cfg pos {x} (pt X + pt O - (2 : ℤ) • pt x)).filter fun c => ∃ q ∈ Q, Looped pos c.2 v q).card
        ≤ ∑ q ∈ Q, 2 * ((orient pos (pt X + pt O - (2 : ℤ) • pt x - (2 : ℤ) • pt v + (2 : ℤ) • pt q)).card * choicesOff pos {x} (pt X + pt O - (2 : ℤ) • pt x)) := by
      refine le_trans (card_le_card (t := Q.biUnion fun q => (cfg pos {x} (pt X + pt O - (2 : ℤ) • pt x)).filter fun c => Looped pos c.2 v q) fun c hc => ?_)
        (card_biUnion_le.trans (sum_le_sum fun q hq => ?_))
      · obtain ⟨z1, q, z2, z3⟩ := mem_filter.1 hc
        exact mem_biUnion.2 ⟨q, z2, mem_filter.2 ⟨z1, z3⟩⟩
      · have q1 : q ≠ x := fun K => hxQ (K ▸ hq)
        have q2 : q ≠ v := fun K => hvQ (K ▸ hq)
        have q3 : q ≠ X := fun K => hXQ (K ▸ hq)
        have q4 : q ≠ O := fun K => hOQ (K ▸ hq)
        exact card_looped (by simpa using hxv.symm) (by simpa using q1) q2.symm (by simp [pt, hXv.symm, hOv.symm, hxv.symm]) (by simp [pt, q1, q3, q4])
    refine (Nat.mul_le_mul_left _ (inst_le _ _ _ _ g2)).trans (le_of_eq ?_)
    rw [← mul_sum, ← sum_mul, choicesOff_insert (v := x) (U := ∅) (s := pt X - pt O) (by simp), insert_empty_eq,
      choicesOff_congr (s := pt X + pt O - (2 : ℤ) • pt x) (s' := pt X - pt O) fun w hw => ?_]
    · ring
    · simp only [Set.mem_singleton_iff] at hw
      by_cases hwX : w = X
      · subst hwX; simp [pt, hw, hXO]
      · simp [pt, hw, hwX]
  have split : (cfg pos ∅ (pt X - pt O)).filter (fun c => Meets pos c.2 X x ∧ Through pos c.2 v Q)
      ⊆ ((cfg pos ∅ (pt X - pt O)).filter fun c => Meets pos c.2 X x ∧ Meets pos c.2 X v) ∪ (((cfg pos ∅ (pt X - pt O)).filter P2) ∪ ((cfg pos ∅ (pt X - pt O)).filter P3)) := by
    intro c hc
    obtain ⟨z1, z2, z3⟩ := mem_filter.1 hc
    by_cases w1 : Meets pos c.2 X v
    · exact mem_union_left _ (mem_filter.2 ⟨z1, z2, w1⟩)
    refine mem_union_right _ ?_
    by_cases w2 : ∃ h k, pos h = v ∧ Conn (cutAt pos {x} c.2) h k ∧ cutAt pos {x} c.2 k = k
    · exact mem_union_left _ (mem_filter.2 ⟨z1, z2, w1, w2⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨z1, z2, fun h k k1 k2 k3 => w2 ⟨h, k, k1, k2, k3⟩, z3⟩)
  have h2 := arc_case (pos := pos) (v := v) hXO hX hO
  have h4 := (card_le_card split).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have h2' : ((cfg pos ∅ (pt X - pt O)).filter P2).card ≤ ((cfg pos ∅ (pt X - pt O)).filter fun c => Meets pos c.2 X x ∧ Meets pos c.2 X v).card :=
    inst_le _ P2 _ _ h2
  omega

end

end RotatorCurrents
