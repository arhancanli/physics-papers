/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Loops

/-! # Lemma 5.1 (b): the walk visits `x`, but neither before its first nor after its last visit of a set `B`

`B` is the ball `|y - v| ≤ n₀` in the paper and `D` its sphere: a set of vertices of `B` that contains every end in `B` of an edge that leaves `B`. -/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RotatorCurrents

noncomputable section

variable {V E : Type*} [Fintype E]
variable {pos : Half E → V} {a : E → Bool} {π : Half E → Half E} {q x X O : V}

/-- The walk from `X` to `O` visits `x`, but not on its part from `X` to the first visit of `B` and not on its part from the last visit of `B` to `O`:
with all matchings in `B` removed neither the strand of `X` nor the strand of `O` visits `x`. -/
def Inside (pos : Half E → V) (π : Half E → Half E) (X O x : V) (B : Set V) : Prop :=
  Meets pos π X x ∧ ¬Meets pos (cutAt pos B π) X x ∧ ¬Meets pos (cutAt pos B π) O x

/-- What is counted when the matching at the last visited vertex `q` of `B` is removed. -/
def Split (pos : Half E → V) (π : Half E → Half E) (X x q : V) (D : Finset V) : Prop :=
  (∃ p ∈ D.erase q, MeetsBefore pos π X p x) ∨ Looped pos π x q

/-- The two cases of the proof of Lemma 5.1 (b). -/
lemma inside_split {B D : Finset V} (hπ : Matching pos ∅ a π) (hs : div pos a = pt X - pt O) (hXO : X ≠ O) (hX : X ∉ B) (hO : O ∉ B)
    (hD : ∀ h, pos h ∈ B → pos (opp h) ∉ B → pos h ∈ D) (H : Inside pos π X O x B) :
    ∃ q ∈ D, Meets pos π X q ∧ Split pos (cutAt pos {q} π) X x q D := by
  obtain ⟨⟨h', g', a1, a2, a3, a4⟩, H2, H3⟩ := H
  have dX : div pos a X = 1 := by rw [hs]; simp [pt, hXO]
  have dO : div pos a O = -1 := by rw [hs]; simp [pt, hXO.symm]
  have d0 : ∀ w, w ≠ X → w ≠ O → div pos a w = 0 := fun w w1 w2 => by rw [hs]; simp [pt, w1, w2]
  obtain ⟨i, i1, i2, i3, i4⟩ := free_one hπ (v := X) (by simp) (Or.inl dX)
  obtain ⟨j, j1, j2, j3, j4⟩ := free_one hπ (v := O) (by simp) (Or.inr dO)
  obtain rfl := i4 h' a1 a2
  have nij : j ≠ h' := fun K => hXO (by rw [← i1, ← j1, K])
  have hB : Matching pos (B : Set V) a (cutAt pos B π) := by have := hπ.cutAt (B : Set V); rwa [Set.empty_union] at this
  set πB := cutAt pos B π with hπB
  have onB : ∀ k, pos k ∈ B → πB k = k := fun k hk => cutAt_of_mem (mem_coe.2 hk)
  have offB : ∀ k, pos k ∉ B → πB k = π k := fun k hk => cutAt_of_not (fun K => hk (mem_coe.1 K))
  have iB : πB h' = h' := by rw [offB _ (by rwa [i1]), i2]
  have jB : πB j = j := by rw [offB _ (by rwa [j1]), j2]
  have freeB : ∀ k, πB k = k → k = h' ∨ k = j ∨ pos k ∈ B := fun k hk => by
    have := free_cases hB (fun w w1 w2 _ => d0 w w1 w2) (h1 := h') (h2 := j) (fun g g1 g2 => i4 g g1 (by rwa [offB g (by rwa [g1])] at g2))
      (fun g g1 g2 => j4 g g1 (by rwa [offB g (by rwa [g1])] at g2)) hk
    simpa using this
  obtain ⟨m1, m2, m3, _⟩ := mate_spec hB.toPairing iB
  obtain ⟨n1, n2, n3, _⟩ := mate_spec hB.toPairing jB
  have pB : pos (mate πB h') ∈ B := by
    rcases freeB _ m1 with K | K | K
    · exact absurd K m3
    · exfalso
      rw [K] at m2 m3
      refine H2 ⟨h', g', i1, iB, a3, Conn.to_cut (fun k hk hkB => ?_) a4⟩
      rcases (cls_free hB.invol iB jB m2 m3 k).1 ⟨hk, onB k (mem_coe.1 hkB)⟩ with rfl | rfl
      · exact hX (by rw [← i1]; exact mem_coe.1 hkB)
      · exact hO (by rw [← j1]; exact mem_coe.1 hkB)
    · exact K
  have qB : pos (mate πB j) ∈ B := by
    rcases freeB _ n1 with K | K | K
    · exfalso
      have := mate_mate hB.toPairing jB
      rw [K] at this; rw [this, j1] at pB; exact hO pB
    · exact absurd K n3
    · exact K
  have bd : ∀ {i g}, πB i = i → πB g = g → Conn πB i g → g ≠ i → pos i ∉ B → pos g ∈ B → pos g ∈ D := by
    intro i g z1 z2 z3 z4 z5 z6
    refine hD g z6 fun K => ?_
    rcases (cls_free hB.invol z1 z2 z3 z4 (opp g)).1 ⟨z3.trans (Conn.opp g), onB _ K⟩ with K2 | K2
    · exact z5 (K2 ▸ K)
    · exact opp_ne g K2
  have pD := bd iB m1 m2 m3 (by rwa [i1]) pB
  have qD := bd jB n1 n2 n3 (by rwa [j1]) qB
  set q := pos (mate πB j) with hq
  have link : Conn π h' j := by
    obtain ⟨l1, l2, l3, _⟩ := mate_spec hπ.toPairing i2
    rcases free_cases hπ (fun w w1 w2 _ => d0 w w1 w2) i4 j4 l1 with K | K | K
    · exact absurd K l3
    · exact K ▸ l2
    · exact absurd K (by simp)
  refine ⟨q, qD, ⟨h', mate πB j, i1, i2, rfl, link.trans n2.of_cut⟩, ?_⟩
  have hQ : Matching pos ({q} : Set V) a (cutAt pos {q} π) := by have := hπ.cutAt {q}; rwa [Set.empty_union] at this
  set πq := cutAt pos {q} π with hπq
  have offq : ∀ k, pos k ≠ q → πq k = π k := fun k hk => cutAt_of_not (by simpa using hk)
  have onq : ∀ k, pos k = q → πq k = k := fun k hk => cutAt_of_mem (by simpa using hk)
  have Xq : X ≠ q := fun K => hX (K ▸ qB)
  have Oq : O ≠ q := fun K => hO (K ▸ qB)
  have iq : πq h' = h' := by rw [offq _ (by rwa [i1]), i2]
  have jq : πq j = j := by rw [offq _ (by rwa [j1]), j2]
  have mono : ∀ {h k}, Conn πB h k → Conn πq h k := fun K => K.mono fun k => by
    by_cases hk : pos k ∈ B
    · exact Or.inl (onB k hk)
    · exact Or.inr (by rw [offB k hk, offq k (fun K => hk (K ▸ qB))])
  have stay : ∀ {i g}, πB i = i → πB g = g → Conn πB i g → g ≠ i → pos i ∉ B → pos g = q → ∀ {k}, Conn πq i k → Conn πB i k := by
    intro i g z1 z2 z3 z4 z5 z6 k K
    refine K.mem_of_closed (D := {k | Conn πB i k}) (fun k hk => Conn.trans hk (Conn.opp k)) (fun k hk => ?_) (Conn.refl i)
    by_cases w1 : pos k = q
    · rw [onq k w1]; exact hk
    · have w2 : pos k ∉ B := fun w2 => by
        rcases (cls_free hB.invol z1 z2 z3 z4 k).1 ⟨hk, onB k w2⟩ with rfl | rfl
        · exact z5 w2
        · exact w1 z6
      have := Conn.trans hk (Conn.pi (π := πB) k)
      rw [offB k w2, ← offq k w1] at this
      exact this
  by_cases c : Meets pos πq X x
  · left
    refine ⟨pos (mate πB h'), mem_erase.2 ⟨fun K => ?_, pD⟩, ?_, c⟩
    · obtain ⟨h, g, b1, b2, b3, b4⟩ := c
      obtain rfl := i4 h b1 (by rwa [offq _ (by rwa [b1])] at b2)
      exact H2 ⟨h, g, b1, iB, b3, stay iB m1 m2 m3 (by rwa [i1]) K b4⟩
    · have Xx : X ≠ x := fun K => H2 ⟨h', h', i1, iB, by rw [i1, K], Conn.refl _⟩
      refine ⟨h', mate πB h', i1, by rw [cutAt_of_not (by simpa [i1] using Xx), iq], rfl, ?_⟩
      refine (m2.mem_of_closed (D := {k | Conn πB h' k ∧ Conn (cutAt pos {x} πq) h' k}) (fun k hk => ⟨hk.1.trans (Conn.opp k), hk.2.trans (Conn.opp k)⟩)
        (fun k hk => ?_) ⟨Conn.refl _, Conn.refl _⟩).2
      by_cases w1 : pos k ∈ B
      · rw [Set.mem_ofPred_eq, onB k w1]; exact hk
      · have w2 : pos k ≠ x := fun K => H2 ⟨h', k, i1, iB, K, hk.1⟩
        have w3 : pos k ≠ q := fun K => w1 (K ▸ qB)
        have w4 : cutAt pos {x} πq k = πB k := by rw [cutAt_of_not (by simpa using w2), offq k w3, offB k w1]
        exact ⟨hk.1.trans (Conn.pi k), by have := hk.2.trans (Conn.pi (π := cutAt pos {x} πq) k); rwa [w4] at this⟩
  · right
    refine ⟨fun h k b1 b2 b3 => ?_, ?_⟩
    · rcases free_cases hQ (fun w w1 w2 _ => d0 w w1 w2) (h1 := h') (h2 := j) (fun g g1 g2 => i4 g g1 (by rwa [offq g (by rwa [g1])] at g2))
        (fun g g1 g2 => j4 g g1 (by rwa [offq g (by rwa [g1])] at g2)) b3 with K | K | K
      · exact absurd ⟨h', h, i1, iq, b1, (K ▸ b2).symm hQ.invol⟩ c
      · exact absurd ⟨j, h, j1, jB, b1, stay jB n1 n2 n3 (by rwa [j1]) rfl ((K ▸ b2).symm hQ.invol)⟩ H3
      · exact K
    · by_contra K
      refine c ⟨h', g', i1, iq, a3, (Conn.to_cut (pos := pos) (W := {q}) (fun k hk hkq => ?_) (a4.symm hπ.invol)).symm hQ.invol⟩
      exact K ⟨g', k, a3, hkq, hk⟩

variable [Fintype V]

/-- **Lemma 5.1 (b), for every multigraph.** The number of pairs (orientation with divergence `X - O`, matching) in which the walk visits `x`, but only
between its first and its last visit of `B`, is at most `M` times `∑_{p ≠ q} O_S(X + O - 2q - 2p + 2x) + 2 ∑_q O_S(X + O - 4q + 2x)`, with `p`, `q` in
the boundary `D` of `B`. -/
theorem card_inside (B D : Finset V) (hDB : D ⊆ B) (hD : ∀ h, pos h ∈ B → pos (opp h) ∉ B → pos h ∈ D) (hXO : X ≠ O) (hX : X ∉ B) (hO : O ∉ B)
    (hx : x ∉ B) (hXx : X ≠ x) (hOx : O ≠ x) :
    ((cfg pos ∅ (pt X - pt O)).filter fun c => Inside pos c.2 X O x B).card
      ≤ (∑ q ∈ D, (∑ p ∈ D.erase q, (orient pos (pt X + pt O - (2 : ℤ) • pt q - (2 : ℤ) • pt p + (2 : ℤ) • pt x)).card
          + 2 * (orient pos (pt X + pt O - (2 : ℤ) • pt q - (2 : ℤ) • pt q + (2 : ℤ) • pt x)).card)) * choicesOff pos ∅ (pt X - pt O) := by
  have h1 : ((cfg pos ∅ (pt X - pt O)).filter fun c => Inside pos c.2 X O x B).card
      ≤ ∑ q ∈ D, ((cfg pos ∅ (pt X - pt O)).filter fun c => Meets pos c.2 X q ∧ Split pos (cutAt pos {q} c.2) X x q D).card := by
    refine le_trans (card_le_card fun c hc => ?_) card_biUnion_le
    obtain ⟨z1, z2⟩ := mem_filter.1 hc
    obtain ⟨hπ, hs⟩ := mem_cfg.1 z1
    obtain ⟨q, q1, q2⟩ := inside_split hπ hs hXO hX hO hD z2
    exact mem_biUnion.2 ⟨q, q1, mem_filter.2 ⟨z1, q2⟩⟩
  refine h1.trans ?_
  rw [sum_mul]
  refine sum_le_sum fun q hq => ?_
  have qB := hDB hq
  have Xq : X ≠ q := fun K => hX (K ▸ qB)
  have Oq : O ≠ q := fun K => hO (K ▸ qB)
  have xq : x ≠ q := fun K => hx (K ▸ qB)
  rw [card_glue' (v := q) (U := ∅) (by simp) _ (fun c => Meets pos c.2 X q ∧ Split pos c.2 X x q D) (fun a π ρ hπ _ => by
    simp only
    rw [← meets_cut Xq, cutAt_glue hπ])]
  rw [insert_empty_eq, card_flip_pred hXO Xq Oq (fun π => Split pos π X x q D)]
  have h2 : ((cfg pos {q} (pt X + pt O - (2 : ℤ) • pt q)).filter fun c => Split pos c.2 X x q D).card
      ≤ (∑ p ∈ D.erase q, (orient pos (pt X + pt O - (2 : ℤ) • pt q - (2 : ℤ) • pt p + (2 : ℤ) • pt x)).card * choicesOff pos {q} (pt X + pt O - (2 : ℤ) • pt q))
        + 2 * ((orient pos (pt X + pt O - (2 : ℤ) • pt q - (2 : ℤ) • pt q + (2 : ℤ) • pt x)).card * choicesOff pos {q} (pt X + pt O - (2 : ℤ) • pt q)) := by
    refine le_trans (card_le_card (t := ((D.erase q).biUnion fun p => (cfg pos {q} (pt X + pt O - (2 : ℤ) • pt q)).filter fun c => MeetsBefore pos c.2 X p x)
        ∪ ((cfg pos {q} (pt X + pt O - (2 : ℤ) • pt q)).filter fun c => Looped pos c.2 x q)) fun c hc => ?_)
      ((card_union_le _ _).trans (Nat.add_le_add (card_biUnion_le.trans (sum_le_sum fun p hp => ?_)) ?_))
    · obtain ⟨z1, z2⟩ := mem_filter.1 hc
      rcases z2 with ⟨p, p1, p2⟩ | z2
      · exact mem_union_left _ (mem_biUnion.2 ⟨p, p1, mem_filter.2 ⟨z1, p2⟩⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨z1, z2⟩)
    · obtain ⟨p1, p2⟩ := mem_erase.1 hp
      have pB := hDB p2
      have Xp : p ≠ X := fun K => hX (K ▸ pB)
      have Op : p ≠ O := fun K => hO (K ▸ pB)
      have xp : p ≠ x := fun K => hx (K ▸ pB)
      exact card_order (by simpa using p1) (by simpa using xq) (by simpa using Xq) xp (by simp [pt, Xp, Op, p1]) (by simp [pt, hXx.symm, hOx.symm, xq])
        (by simp [pt, hXO, Xq])
    · exact card_ringed (by simpa using xq) rfl (by simp [pt, hXx.symm, hOx.symm, xq])
  refine (Nat.mul_le_mul_left _ h2).trans (le_of_eq ?_)
  rw [← sum_mul, choicesOff_insert (v := q) (U := ∅) (s := pt X - pt O) (by simp), insert_empty_eq,
    choicesOff_congr (s := pt X + pt O - (2 : ℤ) • pt q) (s' := pt X - pt O) fun w hw => ?_]
  · ring
  · simp only [Set.mem_singleton_iff] at hw
    by_cases hwX : w = X
    · subst hwX; simp [pt, hw, hXO]
    · simp [pt, hw, hwX]

end

end RotatorCurrents
