/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Count

/-! # Lemma 3.2: the walk visits a vertex

Number of pairs (orientation with divergence `x - y`, matching) whose strand from `x` visits `v`: it is the number of orientations with
divergence `x + y - 2v` times the number of matchings. -/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

open Finset
open scoped Classical

namespace RotatorCurrents

noncomputable section

variable {V E : Type*} [Fintype E]

/-- The strand of the matching `π` that starts at a free half-edge at `x` visits the vertex `v`. -/
def Meets (pos : Half E → V) (π : Half E → Half E) (x v : V) : Prop := ∃ h g, pos h = x ∧ π h = h ∧ pos g = v ∧ Conn π h g

/-- All half-edges on the strands that start at `y`. -/
def strands (pos : Half E → V) (π : Half E → Half E) (y : V) : Finset (Half E) := univ.filter fun g => ∃ h, pos h = y ∧ π h = h ∧ Conn π h g

variable {pos : Half E → V} {U : Set V} {a : E → Bool} {π ρ : Half E → Half E} {s : V → ℤ} {v x y : V} {h g : Half E}

lemma Conn.mono {π' : Half E → Half E} (H : ∀ k, π' k = k ∨ π' k = π k) (K : Conn π' h g) : Conn π h g := by
  induction K with
  | refl => exact Conn.refl _
  | @tail b c _ hs ih =>
    rcases hs with rfl | rfl
    · exact ih.trans (Conn.opp b)
    · rcases H b with h1 | h1 <;> rw [h1]
      · exact ih
      · exact ih.trans (Conn.pi b)

lemma Conn.of_cut {W : Set V} (K : Conn (cutAt pos W π) h g) : Conn π h g :=
  K.mono fun k => by by_cases hk : pos k ∈ W <;> simp [cutAt, hk]

/-- A strand that does not reach `W` is the same with or without the matching at `W`. -/
lemma Conn.to_cut {W : Set V} (H : ∀ k, Conn (cutAt pos W π) h k → pos k ∉ W) (K : Conn π h g) : Conn (cutAt pos W π) h g := by
  refine K.mem_of_closed (D := {k | Conn (cutAt pos W π) h k}) (fun k hk => Conn.trans hk (Conn.opp k)) (fun k hk => ?_) (Conn.refl h)
  have := Conn.pi (π := cutAt pos W π) k
  rw [cutAt_of_not (H k hk)] at this
  exact Conn.trans hk this

lemma meets_cut (hx : x ≠ v) : Meets pos (cutAt pos {v} π) x v ↔ Meets pos π x v := by
  constructor
  · rintro ⟨h, g, h1, h2, h3, h4⟩
    exact ⟨h, g, h1, by rwa [cutAt_of_not (by simpa [h1] using hx)] at h2, h3, h4.of_cut⟩
  · rintro ⟨h, g, h1, h2, h3, h4⟩
    by_contra H
    refine H ⟨h, g, h1, by rwa [cutAt_of_not (by simpa [h1] using hx)], h3, Conn.to_cut (fun k hk hv => ?_) h4⟩
    exact H ⟨h, k, h1, by rwa [cutAt_of_not (by simpa [h1] using hx)], hv, hk⟩

lemma cutAt_glue (hπ : Matching pos (insert v U) a π) : cutAt pos {v} (glue pos v ρ π) = π := by
  funext h
  by_cases hh : pos h = v
  · simp [cutAt, hh, hπ.cut h (Or.inl hh)]
  · simp [cutAt, glue, hh]

/-- An event that does not depend on the matching at `v` can be counted without it. -/
lemma card_glue (hv : v ∉ U) (P Q : (E → Bool) × (Half E → Half E) → Prop)
    (hPQ : ∀ a π ρ, Matching pos (insert v U) a π → Matching pos {v}ᶜ a ρ → (P (a, glue pos v ρ π) ↔ Q (a, π))) :
    ((cfg pos U s).filter P).card = choices pos s v * ((cfg pos (insert v U) s).filter Q).card := by
  simp only [card_filter]
  rw [sum_cfg, sum_cfg, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_glue hv, mul_sum]
  refine sum_congr rfl fun π hπ => ?_
  have : ∀ ρ ∈ mat pos {v}ᶜ a, (if P (a, glue pos v ρ π) then 1 else 0) = if Q (a, π) then 1 else 0 := by
    intro ρ hρ
    simp only [hPQ a π ρ (mem_mat.1 hπ) (mem_mat.1 hρ)]
  rw [sum_congr rfl this, sum_const, card_loc_eq, mem_orient.1 ha, smul_eq_mul]

/-- With one free half-edge at `x` and at `y`, and divergence `0` elsewhere, there are no other free half-edges outside `U`. -/
lemma free_cases (hπ : Matching pos U a π) (d0 : ∀ w, w ≠ x → w ≠ y → w ∉ U → div pos a w = 0) {h1 h2 : Half E}
    (u1 : ∀ g, pos g = x → π g = g → g = h1) (u2 : ∀ g, pos g = y → π g = g → g = h2) (hg : π g = g) : g = h1 ∨ g = h2 ∨ pos g ∈ U := by
  by_cases a1 : pos g = x
  · exact Or.inl (u1 g a1 hg)
  by_cases a2 : pos g = y
  · exact Or.inr (Or.inl (u2 g a2 hg))
  by_contra H
  push Not at H
  exact free_none hπ H.2.2 (d0 _ a1 a2 H.2.2) rfl hg

lemma strands_eq (h1 : pos h = y) (h2 : π h = h) (hu : ∀ g, pos g = y → π g = g → g = h) : strands pos π y = cls π h := by
  ext g; simp only [strands, mem_filter, mem_univ, true_and, mem_cls]
  exact ⟨fun ⟨k, k1, k2, k3⟩ => hu k k1 k2 ▸ k3, fun H => ⟨h, h1, h2, H⟩⟩

/-- **Lemma 3.2, off `v`.** Reversal of the strand between `y` and `v` is a bijection of the matched orientations with divergence `x - y`
whose strand from `x` ends at `v` onto all matched orientations with divergence `x + y - 2v` (matched everywhere except at `v`). -/
theorem card_visit_cut (hxy : x ≠ y) (hx : x ≠ v) (hy : y ≠ v) :
    ((cfg pos {v} (pt x - pt y)).filter fun c => Meets pos c.2 x v).card = (cfg pos {v} (pt x + pt y - (2 : ℤ) • pt v)).card := by
  have inv (c : (E → Bool) × (Half E → Half E)) :
      (rev (strands pos c.2 y) (rev (strands pos c.2 y) c.1), c.2) = c := by simp
  have mx (b : E → Bool) (π : Half E → Half E) (hπ : Pairing pos b π) (h1 h2 : Half E) (p1 : pos h1 = x) (p2 : pos h2 = y)
      (H : ∀ g, π g = g → g = h1 ∨ g = h2 ∨ pos g ∈ ({v} : Set V)) :
      ∀ h g, pos h ∉ ({v} : Set V) → pos g = pos h → π h = h → π g = g → out b h = out b g := by
    intro h g hh hg k1 k2
    have hg' : pos g ∉ ({v} : Set V) := hg ▸ hh
    rcases H h k1 with rfl | rfl | h3 <;> rcases H g k2 with rfl | rfl | h4
    all_goals first | rfl | exact absurd h3 hh | exact absurd h4 hg' | skip
    · exact absurd (p1.symm.trans (hg.symm.trans p2)) hxy
    · exact absurd (p1.symm.trans (hg.trans p2)) hxy
  refine card_nbij' (fun c => (rev (strands pos c.2 y) c.1, c.2)) (fun c => (rev (strands pos c.2 y) c.1, c.2)) ?_ ?_ (fun c _ => inv c) (fun c _ => inv c)
  · rintro ⟨a, π⟩ hc
    simp only [coe_filter, mem_cfg, Set.mem_ofPred_eq, mem_coe] at hc ⊢
    obtain ⟨⟨hπ, hs⟩, h, g, k1, k2, k3, k4⟩ := hc
    have dx : div pos a x = 1 := by rw [hs]; simp [pt, hxy]
    have dy : div pos a y = -1 := by rw [hs]; simp [pt, hxy.symm]
    have d0 : ∀ w, w ≠ x → w ≠ y → w ∉ ({v} : Set V) → div pos a w = 0 := fun w w1 w2 _ => by rw [hs]; simp [pt, w1, w2]
    obtain ⟨h1, p1, q1, s1, u1⟩ := free_one hπ (by simpa using hx) (Or.inl dx)
    obtain ⟨h2, p2, q2, s2, u2⟩ := free_one hπ (by simpa using hy) (Or.inr dy)
    obtain rfl := u1 h k1 k2
    have hg : π g = g := hπ.cut g (by simp [k3])
    obtain ⟨m1, m2, m3, m4⟩ := mate_spec hπ.toPairing q2
    have mv : pos (mate π h2) = v := by
      rcases free_cases hπ d0 u1 u2 m1 with H | H | H
      · exfalso
        have c1 : Conn π h h2 := (H ▸ m2).symm hπ.invol
        have c2 := Conn.end_unique hπ.invol k2 q2 hg c1 k4 (fun K => hxy (by rw [← p1, ← p2, K])) (fun K => hx (by rw [← p1, ← k3, K]))
        exact hy (by rw [← p2, c2, k3])
      · exact absurd H m3
      · simpa using H
    rw [strands_eq p2 q2 u2]
    refine ⟨hπ.rev (closed_cls h2) (mx _ π (hπ.toPairing.rev (closed_cls h2)) h h2 p1 p2 fun g hg => free_cases hπ d0 u1 u2 hg), ?_⟩
    · rw [div_rev_strand hπ.toPairing q2 m1 m2 m3, hs, s2, dy, p2, mv]
      funext w; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rintro ⟨a, π⟩ hc
    simp only [coe_filter, mem_cfg, Set.mem_ofPred_eq, mem_coe] at hc ⊢
    obtain ⟨hπ, hs⟩ := hc
    have dx : div pos a x = 1 := by rw [hs]; simp [pt, hxy, hx]
    have dy : div pos a y = 1 := by rw [hs]; simp [pt, hxy.symm, hy]
    have d0 : ∀ w, w ≠ x → w ≠ y → w ∉ ({v} : Set V) → div pos a w = 0 := fun w w1 w2 w3 => by
      rw [hs]; simp only [Set.mem_singleton_iff] at w3; simp [pt, w1, w2, w3]
    obtain ⟨h1, p1, q1, s1, u1⟩ := free_one hπ (by simpa using hx) (Or.inl dx)
    obtain ⟨h2, p2, q2, s2, u2⟩ := free_one hπ (by simpa using hy) (Or.inl dy)
    have o1 := sg_eq_one.1 (s1.trans dx)
    have o2 := sg_eq_one.1 (s2.trans dy)
    obtain ⟨m1, m2, m3, m4⟩ := mate_spec hπ.toPairing q2
    obtain ⟨n1, n2, n3, n4⟩ := mate_spec hπ.toPairing q1
    have mv : pos (mate π h2) = v := by
      rcases free_cases hπ d0 u1 u2 m1 with H | H | H
      · rw [H, o1, o2] at m4; simp at m4
      · exact absurd H m3
      · simpa using H
    have nv : pos (mate π h1) = v := by
      rcases free_cases hπ d0 u1 u2 n1 with H | H | H
      · exact absurd H n3
      · rw [H, o1, o2] at n4; simp at n4
      · simpa using H
    rw [strands_eq p2 q2 u2]
    refine ⟨⟨hπ.rev (closed_cls h2) (mx _ π (hπ.toPairing.rev (closed_cls h2)) h1 h2 p1 p2 fun g hg => free_cases hπ d0 u1 u2 hg), ?_⟩, h1, mate π h1, p1, q1, nv, n2⟩
    · rw [div_rev_strand hπ.toPairing q2 m1 m2 m3, hs, s2, dy, p2, mv]
      funext w; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

variable [Fintype V]

lemma choicesOff_congr {s' : V → ℤ} (H : ∀ w, w ∉ U → (s w).natAbs = (s' w).natAbs) : choicesOff pos U s = choicesOff pos U s' :=
  prod_congr rfl fun w hw => by simp only [choices, H w (mem_filter.1 hw).2]

/-- **Lemma 3.2 (visits), for every multigraph.** Among the pairs (orientation with divergence `x - y`, matching at all vertices) those whose strand
from `x` visits `v` are as many as the orientations with divergence `x + y - 2v`, times the number of matchings. -/
theorem card_visit (hxy : x ≠ y) (hx : x ≠ v) (hy : y ≠ v) :
    ((cfg pos ∅ (pt x - pt y)).filter fun c => Meets pos c.2 x v).card
      = (orient pos (pt x + pt y - (2 : ℤ) • pt v)).card * choicesOff pos ∅ (pt x - pt y) := by
  rw [card_glue (v := v) (U := ∅) (by simp) _ (fun c => Meets pos c.2 x v) (fun a π ρ hπ _ => by
    simp only
    rw [← meets_cut hx, cutAt_glue hπ])]
  rw [insert_empty_eq, card_visit_cut hxy hx hy, card_cfg, choicesOff_insert (v := v) (U := ∅) (by simp), insert_empty_eq,
    choicesOff_congr (s := pt x + pt y - (2 : ℤ) • pt v) (s' := pt x - pt y)]
  · ring
  · intro w hw
    simp only [Set.mem_singleton_iff] at hw
    by_cases hwx : w = x
    · subst hwx; simp [pt, hw, hxy]
    · simp [pt, hw, hwx]

end

end RotatorCurrents
