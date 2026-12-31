/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Pieces

/-! # Proposition 4.2 (d): the reversal map

The matching is off `u`. On the event that the strand from `x` ends at `u` one reverses the strand between `o` and `u` and every loop and arc that
touches the inner region `A`. This is a bijection onto all matched orientations with divergence `x + o - 2u`. On the good event it changes every edge
that touches `A` and no edge that has an end outside `B`. -/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RotatorCurrents

noncomputable section

variable {V E : Type*} [Fintype E]
variable {pos : Half E → V} {U A B : Set V} {a a₀ : E → Bool} {π : Half E → Half E} {s : V → ℤ} {o u v x : V} {f h g k : Half E}

/-- What is reversed: everything that touches `A` or belongs to the strand of `o`, except the strand of `x`. -/
def flipped (pos : Half E → V) (A : Set V) (x o : V) (π : Half E → Half E) : Finset (Half E) :=
  univ.filter fun k => k ∉ strands pos π x ∧ (k ∈ strands pos π o ∨ ∃ g, Conn π k g ∧ pos g ∈ A)

lemma mem_flipped : k ∈ flipped pos A x o π ↔ k ∉ strands pos π x ∧ (k ∈ strands pos π o ∨ ∃ g, Conn π k g ∧ pos g ∈ A) := by simp [flipped]

lemma mem_strands : g ∈ strands pos π x ↔ ∃ h, pos h = x ∧ π h = h ∧ Conn π h g := by simp [strands]

lemma strands_conn (H : Conn π k g) (hk : k ∈ strands pos π x) : g ∈ strands pos π x := by
  obtain ⟨h, h1, h2, h3⟩ := mem_strands.1 hk
  exact mem_strands.2 ⟨h, h1, h2, h3.trans H⟩

lemma flipped_conn (hπ : ∀ k, π (π k) = k) (H : Conn π k g) (hk : k ∈ flipped pos A x o π) : g ∈ flipped pos A x o π := by
  obtain ⟨h1, h2⟩ := mem_flipped.1 hk
  refine mem_flipped.2 ⟨fun K => h1 (strands_conn (H.symm hπ) K), ?_⟩
  rcases h2 with h2 | ⟨j, h2, h3⟩
  · exact Or.inl (strands_conn H h2)
  · exact Or.inr ⟨j, (H.symm hπ).trans h2, h3⟩

lemma flipped_closed (hπ : ∀ k, π (π k) = k) : Closed π (flipped pos A x o π) :=
  ⟨fun k hk => flipped_conn hπ (Conn.opp k) hk, fun k hk => flipped_conn hπ (Conn.pi k) hk⟩

/-- Divergence after the reversal of a closed set all of whose free half-edges except `f` lie at `u`. -/
lemma div_rev_one (hπ : Pairing pos a π) {D : Finset (Half E)} (hD : Closed π D) (hf : f ∈ D) (h0 : π f = f) (hu : pos f ≠ u)
    (H : ∀ k ∈ D, π k = k → k = f ∨ pos k = u) :
    div pos (rev D a) = div pos a - (2 * sg a f) • pt (pos f) + (2 * sg a f) • pt u := by
  have tot := sum_closed_free hπ hD
  rw [← sum_filter_add_sum_filter_not _ (fun k => pos k = u), filter_filter, filter_filter] at tot
  have e1 : D.filter (fun k => π k = k ∧ ¬pos k = u) = {f} := by
    ext k; simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨k1, k2, k3⟩; exact (H k k1 k2).resolve_right k3
    · rintro rfl; exact ⟨hf, h0, hu⟩
  rw [e1, sum_singleton] at tot
  funext v
  rw [div_rev hπ hD]
  have : ∑ k ∈ D with pos k = v ∧ π k = k, sg a k = sg a f * pt (pos f) v - sg a f * pt u v := by
    by_cases hv : v = u
    · subst hv
      have e2 : D.filter (fun k => pos k = v ∧ π k = k) = D.filter (fun k => π k = k ∧ pos k = v) := by
        ext k; simp only [mem_filter]; tauto
      rw [e2, pt_ne hu.symm, pt_self]; linarith
    · have e2 : D.filter (fun k => pos k = v ∧ π k = k) = ({f} : Finset (Half E)).filter fun k => pos k = v := by
        rw [← e1]; ext k; simp only [mem_filter]
        constructor
        · rintro ⟨k1, k2, k3⟩; exact ⟨⟨k1, k3, fun h => hv (k2 ▸ h)⟩, k2⟩
        · rintro ⟨⟨k1, k2, _⟩, k3⟩; exact ⟨k1, k3, k2⟩
      rw [e2, sum_filter, sum_singleton, pt_ne hv]
      simp only [pt, eq_comm (a := v)]
      split_ifs <;> ring
  rw [this]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The common step of both directions of the bijection. -/
lemma flip_step (hxo : x ≠ o) (hx : x ≠ u) (ho : o ≠ u) (hπ : Matching pos {u} a π) (dx : div pos a x = 1)
    (dy : div pos a o = 1 ∨ div pos a o = -1) (d0 : ∀ w, w ≠ x → w ≠ o → w ≠ u → div pos a w = 0) (hm : Meets pos π x u) :
    Matching pos {u} (rev (flipped pos A x o π) a) π
      ∧ div pos (rev (flipped pos A x o π) a) = div pos a - (2 * div pos a o) • pt o + (2 * div pos a o) • pt u := by
  obtain ⟨h1, p1, q1, s1, u1⟩ := free_one hπ (by simpa using hx) (Or.inl dx)
  obtain ⟨h2, p2, q2, s2, u2⟩ := free_one hπ (by simpa using ho) dy
  have fc : ∀ g, π g = g → g = h1 ∨ g = h2 ∨ pos g ∈ ({u} : Set V) := fun g hg => free_cases hπ d0 u1 u2 hg
  have hD := flipped_closed (pos := pos) (A := A) (x := x) (o := o) hπ.invol
  have m1 : h1 ∉ flipped pos A x o π := fun K => (mem_flipped.1 K).1 (mem_strands.2 ⟨h1, p1, q1, Conn.refl _⟩)
  have m2 : h2 ∈ flipped pos A x o π := by
    refine mem_flipped.2 ⟨fun K => ?_, Or.inl (mem_strands.2 ⟨h2, p2, q2, Conn.refl _⟩)⟩
    obtain ⟨h, k1, k2, k3⟩ := mem_strands.1 K
    obtain ⟨h', g, j1, j2, j3, j4⟩ := hm
    obtain rfl := u1 h k1 k2
    obtain rfl := u1 h' j1 j2
    have := Conn.end_unique hπ.invol j2 q2 (hπ.cut g (by simp [j3])) k3 j4 (fun K => hxo (by rw [← p1, ← p2, K]))
      (fun K => hx (by rw [← p1, ← j3, K]))
    exact ho (by rw [← p2, this, j3])
  refine ⟨hπ.rev hD fun h g hh hg k1 k2 => ?_, ?_⟩
  · have hg' : pos g ∉ ({u} : Set V) := hg ▸ hh
    rcases fc h k1 with rfl | rfl | h3 <;> rcases fc g k2 with rfl | rfl | h4
    all_goals first | rfl | exact absurd h3 hh | exact absurd h4 hg' | skip
    · exact absurd (p1.symm.trans (hg.symm.trans p2)) hxo
    · exact absurd (p1.symm.trans (hg.trans p2)) hxo
  · rw [div_rev_one hπ.toPairing hD m2 q2 (by rwa [p2]) (fun k k1 k2 => ?_), s2, p2]
    rcases fc k k2 with rfl | rfl | h3
    · exact absurd k1 m1
    · exact Or.inl rfl
    · exact Or.inr (by simpa using h3)

/-- **Proposition 4.2 (d), the bijection.** `(a, π) ↦ (a'', π)` maps the matched orientations with divergence `x - o` whose strand from `x` ends at `u`
one to one onto all matched orientations with divergence `x + o - 2u`; the same map is its inverse. -/
theorem flip_bijection (A : Set V) (hxo : x ≠ o) (hx : x ≠ u) (ho : o ≠ u) :
    Set.InvOn (fun c => (rev (flipped pos A x o c.2) c.1, c.2)) (fun c => (rev (flipped pos A x o c.2) c.1, c.2))
        {c | c ∈ cfg pos {u} (pt x - pt o) ∧ Meets pos c.2 x u} {c | c ∈ cfg pos {u} (pt x + pt o - (2 : ℤ) • pt u)}
      ∧ Set.BijOn (fun c => (rev (flipped pos A x o c.2) c.1, c.2))
        {c | c ∈ cfg pos {u} (pt x - pt o) ∧ Meets pos c.2 x u} {c | c ∈ cfg pos {u} (pt x + pt o - (2 : ℤ) • pt u)} := by
  have I : Set.InvOn (fun c => (rev (flipped pos A x o c.2) c.1, c.2)) (fun c => (rev (flipped pos A x o c.2) c.1, c.2))
        {c | c ∈ cfg pos {u} (pt x - pt o) ∧ Meets pos c.2 x u} {c | c ∈ cfg pos {u} (pt x + pt o - (2 : ℤ) • pt u)} :=
    ⟨fun c _ => by simp, fun c _ => by simp⟩
  refine ⟨I, I.bijOn ?_ ?_⟩
  · rintro ⟨a, π⟩ ⟨hc, hm⟩
    obtain ⟨hπ, hs⟩ := mem_cfg.1 hc
    have dy : div pos a o = -1 := by rw [hs]; simp [pt, hxo.symm]
    obtain ⟨k1, k2⟩ := flip_step (A := A) hxo hx ho hπ (by rw [hs]; simp [pt, hxo]) (Or.inr dy) (fun w w1 w2 _ => by rw [hs]; simp [pt, w1, w2]) hm
    refine mem_cfg.2 ⟨k1, ?_⟩
    rw [k2, dy, hs]; funext w; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rintro ⟨a, π⟩ hc
    obtain ⟨hπ, hs⟩ := mem_cfg.1 hc
    have dx : div pos a x = 1 := by rw [hs]; simp [pt, hxo, hx]
    have dy : div pos a o = 1 := by rw [hs]; simp [pt, hxo.symm, ho]
    have d0 : ∀ w, w ≠ x → w ≠ o → w ≠ u → div pos a w = 0 := fun w w1 w2 w3 => by rw [hs]; simp [pt, w1, w2, w3]
    have hm : Meets pos π x u := by
      obtain ⟨h1, p1, q1, s1, u1⟩ := free_one hπ (by simpa using hx) (Or.inl dx)
      obtain ⟨h2, p2, q2, s2, u2⟩ := free_one hπ (by simpa using ho) (Or.inl dy)
      obtain ⟨n1, n2, n3, n4⟩ := mate_spec hπ.toPairing q1
      refine ⟨h1, mate π h1, p1, q1, ?_, n2⟩
      rcases free_cases hπ (fun w w1 w2 w3 => d0 w w1 w2 (by simpa using w3)) u1 u2 n1 with H | H | H
      · exact absurd H n3
      · rw [H, sg_eq_one.1 (s1.trans dx), sg_eq_one.1 (s2.trans dy)] at n4; simp at n4
      · simpa using H
    obtain ⟨k1, k2⟩ := flip_step (A := A) hxo hx ho hπ dx (Or.inl dy) d0 hm
    refine ⟨mem_cfg.2 ⟨k1, ?_⟩, hm⟩
    rw [k2, dy, hs]; funext w; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The good event: the strand of `x` avoids `A`, the strand of `o` stays inside `B`, no other strand, loop or arc touches both `A` and the outside of `B`. -/
def Good (pos : Half E → V) (A B : Set V) (x o : V) (π : Half E → Half E) : Prop :=
  (∀ k ∈ strands pos π x, pos k ∉ A) ∧ (∀ k ∈ strands pos π o, pos k ∈ B) ∧
    ∀ k g, k ∉ strands pos π x → k ∉ strands pos π o → Conn π k g → pos k ∈ A → pos g ∈ B

/-- **Proposition 4.2 (d), the good event.** For a second orientation `a₀` let `r` be the set of edges where `a₀` and `a` agree, `r₁` those where `a₀` and
`a''` agree, `r₂` those where they differ. On the good event `r = r₂` on the edges that touch `A` and `r = r₁` on the edges with an end outside `B`. -/
theorem flip_good (hπ : Pairing pos a π) (hg : Good pos A B x o π) (e : E) :
    ((∃ t, pos (e, t) ∈ A) → (a₀ e = a e ↔ a₀ e ≠ rev (flipped pos A x o π) a e))
      ∧ ((∃ t, pos (e, t) ∉ B) → (a₀ e = a e ↔ a₀ e = rev (flipped pos A x o π) a e)) := by
  obtain ⟨g1, g2, g3⟩ := hg
  have hD := flipped_closed (pos := pos) (A := A) (x := x) (o := o) hπ.invol
  have edge : ∀ t, (e, t) ∈ flipped pos A x o π ↔ (e, true) ∈ flipped pos A x o π := by
    intro t
    cases t
    · exact ⟨fun H => by simpa [opp] using hD.1 _ H, fun H => by simpa [opp] using hD.1 _ H⟩
    · rfl
  constructor
  · rintro ⟨t, ht⟩
    have : (e, true) ∈ flipped pos A x o π := (edge t).1 (mem_flipped.2 ⟨fun K => g1 _ K ht, Or.inr ⟨_, Conn.refl _, ht⟩⟩)
    simp only [rev, this, decide_true, Bool.xor_true]
    cases a₀ e <;> cases a e <;> simp
  · rintro ⟨t, ht⟩
    have : (e, true) ∉ flipped pos A x o π := by
      rw [← edge t]
      intro K
      obtain ⟨k1, k2⟩ := mem_flipped.1 K
      have k3 : (e, t) ∉ strands pos π o := fun K => ht (g2 _ K)
      obtain ⟨g, k4, k5⟩ := k2.resolve_left k3
      exact ht (g3 g _ (fun K => k1 (strands_conn (k4.symm hπ.invol) K)) (fun K => k3 (strands_conn (k4.symm hπ.invol) K)) (k4.symm hπ.invol) k5)
    simp [rev, this]

end

end RotatorCurrents
