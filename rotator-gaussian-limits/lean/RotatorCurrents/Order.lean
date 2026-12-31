/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Visit
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Field

/-! # Lemma 4.1: the walk visits `p` before `x` and later visits `x`

The number of these configurations is at most the number of orientations with divergence `s - 2p + 2x` times the number of matchings. The matching at
`p` is uniform: the strand that arrives at `p` leaves it for good through each of the pieces that do not return to `p` equally often (exchange of two
half-edges at `p`). -/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RotatorCurrents

noncomputable section

variable {V E : Type*} [Fintype E]

/-- The strand of `π` that starts at `i` visits `p` before its first visit of `x`, and it visits `x`. (With the matching at `x` removed the strand
stops at its first visit of `x`.) -/
def MeetsBefore (pos : Half E → V) (π : Half E → Half E) (i p x : V) : Prop := Meets pos (cutAt pos {x} π) i p ∧ Meets pos π i x

/-- Half-edges at `p` of sign `t` whose piece (with the matching at `p` removed) ends at a vertex with the property `Q`. -/
def ends (pos : Half E → V) (p : V) (t : Bool) (Q : V → Prop) (a : E → Bool) (π : Half E → Half E) : Finset (Half E) :=
  univ.filter fun e => pos e = p ∧ out a e = t ∧ Q (pos (mate π e))

variable {pos : Half E → V} {U W T : Set V} {a : E → Bool} {π ρ : Half E → Half E} {s : V → ℤ} {i p x v : V} {e e' h g k : Half E}

@[simp] lemma mem_ends {t : Bool} {Q : V → Prop} : e ∈ ends pos p t Q a π ↔ pos e = p ∧ out a e = t ∧ Q (pos (mate π e)) := by simp [ends]

/-- As many pieces leave `p` without return as arrive at `p` from elsewhere. -/
lemma card_ends (hπ : Matching pos T a π) (hp : p ∈ T) (dp : div pos a p = 0) :
    (ends pos p true (· ≠ p) a π).card = (ends pos p false (· ≠ p) a π).card := by
  have fr : ∀ h, pos h = p → π h = h := fun h hh => hπ.cut h (hh ▸ hp)
  have h0 : ∑ h with pos h = p ∧ pos (mate π h) = p, sg a h = 0 := by
    refine sum_involution (fun h _ => mate π h) (fun h hh => ?_) (fun h hh _ => ?_) (fun h hh => ?_) (fun h hh => ?_)
    all_goals have hh := (mem_filter.1 hh).2; have m := mate_spec hπ.toPairing (fr h hh.1)
    · rw [sg_not m.2.2.2]; ring
    · exact m.2.2.1
    · exact mem_filter.2 ⟨mem_univ _, hh.2, by rw [mate_mate hπ.toPairing (fr h hh.1)]; exact hh.1⟩
    · exact mate_mate hπ.toPairing (fr h hh.1)
  have h1 : div pos a p = ∑ h with pos h = p ∧ pos (mate π h) = p, sg a h
      + (((ends pos p true (· ≠ p) a π).card : ℤ) - (ends pos p false (· ≠ p) a π).card) := by
    simp only [div, ends, card_filter, sum_filter, Nat.cast_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun h _ => ?_
    by_cases k1 : pos h = p <;> by_cases k2 : pos (mate π h) = p <;> cases k3 : out a h <;> simp [k1, k2, k3, sg]
  rw [dp, h0] at h1
  omega

/-- The exchange of two half-edges of the same vertex and sign respects the matchings at that vertex. -/
lemma swap_matching (hρ : Matching pos U a ρ) (h1 : pos e = pos e') (h2 : out a e = out a e') :
    Matching pos U a fun k => Equiv.swap e e' (ρ (Equiv.swap e e' k)) := by
  have p1 : ∀ k, pos (Equiv.swap e e' k) = pos k := fun k => by
    rw [Equiv.swap_apply_def]; split_ifs with a1 a2 <;> [rw [a1, h1]; rw [a2, h1]; rfl]
  have p2 : ∀ k, out a (Equiv.swap e e' k) = out a k := fun k => by
    rw [Equiv.swap_apply_def]; split_ifs with a1 a2 <;> [rw [a1, h2]; rw [a2, h2]; rfl]
  have p3 : ∀ k, Equiv.swap e e' (Equiv.swap e e' k) = k := fun k => by simp
  have p4 : ∀ k, Equiv.swap e e' (ρ (Equiv.swap e e' k)) = k ↔ ρ (Equiv.swap e e' k) = Equiv.swap e e' k := fun k =>
    ⟨fun H => by rw [← p3 (ρ _), H], fun H => by rw [H, p3]⟩
  refine ⟨⟨fun k => ?_, fun k => ?_, fun k hk => ?_⟩, fun k hk => ?_, fun h g hh hg k1 k2 => ?_⟩
  · simp only [p3, hρ.invol]
  · simp only [p1, hρ.same]
  · rw [p2, hρ.sign _ (fun H => hk ((p4 k).2 H)), p2]
  · exact (p4 k).2 (hρ.cut _ (by rwa [p1]))
  · rw [← p2 h, ← p2 g]
    exact hρ.maximal _ _ (by rwa [p1]) (by rw [p1, p1, hg]) ((p4 h).1 k1) ((p4 g).1 k2)

lemma Conn.glue (hπ : ∀ k, pos k = p → π k = k) (H : Conn π h g) : Conn (glue pos p ρ π) h g :=
  H.mono fun k => by by_cases hk : pos k = p <;> simp [RotatorCurrents.glue, hk, hπ]

/-- **The first exit is uniform (exchange).** If the strand from `f` leaves `p` for good through `e`, then after the exchange of `e` and `e'` in the
matching at `p` it leaves through `e'`. -/
lemma exit_swap (hp : p ∉ W) (hπ : Matching pos (insert p W) a π) (hρ : Matching pos {p}ᶜ a ρ) (dp : div pos a p = 0)
    (he : e ∈ ends pos p true (· ≠ p) a π) (he' : e' ∈ ends pos p true (· ≠ p) a π) {f : Half E} (f1 : pos f ≠ p) (f2 : π f = f) (f3 : out a f = true)
    (H : Conn (glue pos p ρ π) f e) : Conn (glue pos p (fun k => Equiv.swap e e' (ρ (Equiv.swap e e' k))) π) f e' := by
  obtain ⟨e1, e2, e3⟩ := mem_ends.1 he
  obtain ⟨e1', e2', e3'⟩ := mem_ends.1 he'
  by_cases hee : e = e'
  · subst hee; simpa using H
  have fr : ∀ k, pos k = p → π k = k := fun k hk => hπ.cut k (Or.inl hk)
  have hρ₂ := swap_matching hρ (e1.trans e1'.symm) (e2.trans e2'.symm)
  set ρ₂ := fun k => Equiv.swap e e' (ρ (Equiv.swap e e' k)) with hρ2
  have P := hρ.glue hp hπ
  have P₂ := hρ₂.glue hp hπ
  set π₁ := glue pos p ρ π with hπ1
  set π₂ := glue pos p ρ₂ π with hπ2
  have off : ∀ (ρ : Half E → Half E) k, pos k ≠ p → glue pos p ρ π k = π k := fun ρ k hk => by simp [glue, hk]
  have sw : ∀ k, k ≠ e → k ≠ e' → Equiv.swap e e' k = k := fun k => Equiv.swap_apply_of_ne_of_ne
  have ne : ∀ k, pos k ≠ p → k ≠ e ∧ k ≠ e' := fun k hk => ⟨fun K => hk (K ▸ e1), fun K => hk (K ▸ e1')⟩
  have form : ∀ k, π₂ k = Equiv.swap e e' (π₁ (Equiv.swap e e' k)) := by
    intro k
    by_cases hk : pos k = p
    · have : pos (Equiv.swap e e' k) = p := by
        rw [Equiv.swap_apply_def]; split_ifs <;> assumption
      simp only [hπ1, hπ2, glue, hk, this, ite_true, hρ2]
    · have hk' : pos (π k) ≠ p := by rwa [hπ.same]
      rw [sw k (ne k hk).1 (ne k hk).2, hπ2, hπ1, off _ k hk, off _ k hk, sw _ (ne _ hk').1 (ne _ hk').2]
  obtain ⟨m1, m2, m3, m4⟩ := mate_spec hπ.toPairing (fr e e1)
  obtain ⟨m1', m2', m3', m4'⟩ := mate_spec hπ.toPairing (fr e' e1')
  have ff : π₁ f = f := by rw [hπ1, off _ f f1, f2]
  have tf : π₁ (mate π e) = mate π e := by rw [hπ1, off _ _ e3, m1]
  have tf' : π₁ (mate π e') = mate π e' := by rw [hπ1, off _ _ e3', m1']
  have t1 : mate π e = mate π₁ f := mate_unique P.toPairing ff tf (H.trans (m2.glue fr)) (fun K => by rw [K, f3, e2] at m4; simp at m4)
  have inD : ∀ k, Conn π e k → pos k = p → k = e := fun k k1 k2 => by
    rcases (cls_free hπ.invol (fr e e1) m1 m2 m3 k).1 ⟨k1, fr k k2⟩ with K | K
    · exact K
    · exact absurd (K ▸ k2) e3
  have inD' : ∀ k, Conn π e' k → pos k = p → k = e' := fun k k1 k2 => by
    rcases (cls_free hπ.invol (fr e' e1') m1' m2' m3' k).1 ⟨k1, fr k k2⟩ with K | K
    · exact K
    · exact absurd (K ▸ k2) e3'
  have fD : ¬Conn π e f := by
    intro K
    rcases (cls_free hπ.invol (fr e e1) m1 m2 m3 f).1 ⟨K, f2⟩ with K | K
    · exact f1 (K ▸ e1)
    · rw [← K, f3, e2] at m4; simp at m4
  have CD : ∀ k, Conn π₁ f k → ¬Conn π e' k := by
    intro k k1 k2
    have k3 : Conn π₁ f (mate π e') := k1.trans (((k2.symm hπ.invol).trans m2').glue fr)
    have t2 : mate π e' = mate π₁ f := mate_unique P.toPairing ff tf' k3 (fun K => by rw [K, f3, e2'] at m4'; simp at m4')
    exact hee (by rw [← mate_mate hπ.toPairing (fr e e1), t1, ← t2, mate_mate hπ.toPairing (fr e' e1')])
  have n1 : π₁ e ≠ e := free_none P hp dp e1
  have key := Conn.mem_of_closed (π := π₂) (D := {k | (Conn π₁ f k ∧ ¬Conn π e k) ∨ Conn π e' k}) (h := f) (g := mate π₂ f) ?_ ?_
    (mate_spec P₂.toPairing (by rw [hπ2, off _ f f1, f2])).2.1 (Or.inl ⟨Conn.refl f, fD⟩)
  · obtain ⟨z1, z2, z3, z4⟩ := mate_spec P₂.toPairing (h := f) (by rw [hπ2, off _ f f1, f2])
    rcases key with ⟨k1, k2⟩ | k1
    · exfalso
      have y1 : mate π₂ f ≠ e := fun K => k2 (K ▸ Conn.refl _)
      have y2 : mate π₂ f ≠ e' := fun K => CD _ k1 (K ▸ Conn.refl _)
      rw [form, sw _ y1 y2] at z1
      have z5 : π₁ (mate π₂ f) = mate π₂ f := by
        have := congrArg (Equiv.swap e e') z1
        rwa [sw _ y1 y2, Equiv.swap_apply_self] at this
      have := mate_unique P.toPairing ff z5 k1 z3
      rw [← t1] at this
      exact k2 (this ▸ m2)
    · exact z2.trans ((k1.symm hπ.invol).glue fr)
  · rintro k (⟨k1, k2⟩ | k1)
    · exact Or.inl ⟨k1.trans (Conn.opp k), fun K => k2 (by have := K.trans (Conn.opp _); rwa [opp_opp] at this)⟩
    · exact Or.inr (k1.trans (Conn.opp k))
  · rintro k (⟨k1, k2⟩ | k1)
    · have y1 : k ≠ e := fun K => k2 (K ▸ Conn.refl _)
      have y2 : k ≠ e' := fun K => CD _ k1 (K ▸ Conn.refl _)
      have k3 := k1.trans (Conn.pi k)
      show (_ ∧ _) ∨ _
      rw [form, sw k y1 y2]
      by_cases y3 : π₁ k = e
      · rw [y3, Equiv.swap_apply_left]; exact Or.inr (Conn.refl _)
      · have y4 : π₁ k ≠ e' := fun K => CD _ k3 (K ▸ Conn.refl _)
        rw [sw _ y3 y4]
        refine Or.inl ⟨k3, fun K => ?_⟩
        have y5 : pos (π₁ k) ≠ p := fun K2 => y3 (inD _ K K2)
        have y6 : π (π₁ k) = k := by rw [← off ρ _ y5]; exact P.invol k
        exact k2 (by have := K.trans (Conn.pi _); rwa [y6] at this)
    · show (_ ∧ _) ∨ _
      rw [form]
      by_cases y1 : k = e'
      · subst y1
        rw [Equiv.swap_apply_right]
        have k3 := H.trans (Conn.pi e)
        have y4 : π₁ e ≠ k := fun K => CD _ k3 (K ▸ Conn.refl _)
        rw [sw _ n1 y4]
        exact Or.inl ⟨k3, fun K => n1 (inD _ K ((P.same e).trans e1))⟩
      · have y5 : pos k ≠ p := fun K => y1 (inD' _ k1 K)
        have y6 : pos (π k) ≠ p := by rwa [hπ.same]
        rw [sw k (ne k y5).1 (ne k y5).2, hπ1, off _ k y5, sw _ (ne _ y6).1 (ne _ y6).2]
        exact Or.inr (k1.trans (Conn.pi k))

/-- **Uniform exit.** Among the matchings at `p`, those that lead the strand from `i` through `p` to `x` are at most the fraction
(pieces `p -> x`) / (pieces `x -> p`, plus one) of all. -/
lemma exit_bound (hp : p ∉ W) (hx : x ∈ W) (hi : i ∉ W) (hip : i ≠ p) (hπ : Matching pos (insert p W) a π) (dp : div pos a p = 0) (di : div pos a i = 1) :
    ((mat pos {p}ᶜ a).filter fun ρ => Meets pos (glue pos p ρ π) i p ∧ Meets pos (glue pos p ρ π) i x).card * ((ends pos p false (· = x) a π).card + 1)
      ≤ (ends pos p true (· = x) a π).card * (mat pos {p}ᶜ a).card := by
  have hxp : x ≠ p := fun K => hp (K ▸ hx)
  have hix : i ≠ x := fun K => hi (K ▸ hx)
  have fr : ∀ k, pos k = p → π k = k := fun k hk => hπ.cut k (Or.inl hk)
  obtain ⟨f, f1, f2, f3, fu⟩ := free_one hπ (v := i) (by simp [hip, hi]) (Or.inl di)
  have f4 : out a f = true := sg_eq_one.1 (f3.trans di)
  have fp : pos f ≠ p := by rwa [f1]
  let A : Half E → Finset (Half E → Half E) := fun e => (mat pos {p}ᶜ a).filter fun ρ => Conn (glue pos p ρ π) f e
  have off : ∀ (ρ : Half E → Half E) k, pos k ≠ p → glue pos p ρ π k = π k := fun ρ k hk => by simp [glue, hk]
  -- the cut strand reaches `p`
  have reach : ∀ ρ g q, Matching pos {p}ᶜ a ρ → π g = g → Conn π f g → g ≠ f → pos g ≠ p → pos q = p → ¬Conn (glue pos p ρ π) f q := by
    intro ρ g q _ g1 g2 g3 g4 q1 q2
    have c0 : cutAt pos {p} (glue pos p ρ π) = π := cutAt_glue hπ
    have := Conn.to_cut (pos := pos) (W := {p}) (π := glue pos p ρ π) (h := f) (g := q) (fun k hk hkp => ?_) q2
    · rw [c0] at this
      rcases (cls_free hπ.invol f2 g1 g2 g3 q).1 ⟨this, fr q q1⟩ with K | K
      · exact fp (K ▸ q1)
      · exact g4 (K ▸ q1)
    · rw [c0] at hk
      have hkp : pos k = p := hkp
      rcases (cls_free hπ.invol f2 g1 g2 g3 k).1 ⟨hk, fr k hkp⟩ with K | K
      · exact fp (K ▸ hkp)
      · exact g4 (K ▸ hkp)
  have cover : ∀ ρ ∈ (mat pos {p}ᶜ a).filter (fun ρ => Meets pos (glue pos p ρ π) i p ∧ Meets pos (glue pos p ρ π) i x),
      (∃ e ∈ ends pos p true (· = x) a π, ρ ∈ A e) ∧ pos (mate π f) = p := by
    intro ρ hρ
    obtain ⟨hρ, ⟨h, q, a1, a2, a3, a4⟩, ⟨h', g, b1, b2, b3, b4⟩⟩ := mem_filter.1 hρ
    have hρ' := mem_mat.1 hρ
    have P := hρ'.glue hp hπ
    obtain rfl := fu h a1 (by rw [← off ρ h (by rwa [a1])]; exact a2)
    obtain rfl := fu h' b1 (by rw [← off ρ h' (by rwa [b1])]; exact b2)
    have gp : pos g ≠ p := by rwa [b3]
    have g1 : π g = g := hπ.cut g (Or.inr (b3 ▸ hx))
    have g2 : g ≠ h' := fun K => hix (by rw [← b1, ← b3, K])
    obtain ⟨m1, m2, m3, m4⟩ := mate_spec hπ.toPairing g1
    obtain ⟨n1, n2, n3, n4⟩ := mate_spec hπ.toPairing f2
    have g3 : g = mate (glue pos p ρ π) h' := mate_unique P.toPairing a2 (by rw [off ρ g gp, g1]) b4 g2
    have ep : pos (mate π g) = p := by
      by_contra K
      have c1 : Conn (glue pos p ρ π) h' (mate π g) := b4.trans (m2.glue fr)
      by_cases c2 : mate π g = h'
      · exact reach ρ g q hρ' g1 (by have := m2.symm hπ.invol; rwa [c2] at this) g2 gp a3 a4
      · exact m3 ((mate_unique P.toPairing a2 (by rw [off ρ _ K, m1]) c1 c2).trans g3.symm)
    have o1 : out a g = false := by
      have := (mate_spec P.toPairing a2).2.2.2
      rw [← g3, f4] at this; simpa using this
    refine ⟨⟨mate π g, mem_ends.2 ⟨ep, by rw [m4, o1]; rfl, by rw [mate_mate hπ.toPairing g1, b3]⟩, mem_filter.2 ⟨hρ, b4.trans (m2.glue fr)⟩⟩, ?_⟩
    by_contra K
    exact reach ρ _ q hρ' n1 n2 n3 K a3 a4
  rcases ((mat pos {p}ᶜ a).filter fun ρ => Meets pos (glue pos p ρ π) i p ∧ Meets pos (glue pos p ρ π) i x).eq_empty_or_nonempty with H | ⟨ρ₀, h₀⟩
  · rw [H]; simp
  obtain ⟨⟨e₀, he₀, _⟩, fe⟩ := cover ρ₀ h₀
  have sub : ∀ e ∈ ends pos p true (· = x) a π, e ∈ ends pos p true (· ≠ p) a π := fun e he => by
    obtain ⟨k1, k2, k3⟩ := mem_ends.1 he
    exact mem_ends.2 ⟨k1, k2, by rw [k3]; exact hxp⟩
  have unif : ∀ e ∈ ends pos p true (· ≠ p) a π, (A e).card = (A e₀).card := by
    have le : ∀ e ∈ ends pos p true (· ≠ p) a π, ∀ e' ∈ ends pos p true (· ≠ p) a π, (A e).card ≤ (A e').card := by
      intro e he e' he'
      refine card_le_card_of_injOn (fun ρ k => Equiv.swap e e' (ρ (Equiv.swap e e' k))) (fun ρ hρ => ?_) (fun ρ _ ρ' _ hh => ?_)
      · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hρ)
        have h1 := mem_mat.1 h1
        refine mem_coe.2 (mem_filter.2 ⟨mem_mat.2 (swap_matching h1 ?_ ?_), exit_swap hp hπ h1 dp he he' fp f2 f4 h2⟩)
        · rw [(mem_ends.1 he).1, (mem_ends.1 he').1]
        · rw [(mem_ends.1 he).2.1, (mem_ends.1 he').2.1]
      · funext k
        have := congrFun hh (Equiv.swap e e' k)
        simpa using this
    exact fun e he => le_antisymm (le e he e₀ (sub e₀ he₀)) (le e₀ (sub e₀ he₀) e he)
  have disj : ∀ e ∈ ends pos p true (· ≠ p) a π, ∀ e' ∈ ends pos p true (· ≠ p) a π, e ≠ e' → Disjoint (A e) (A e') := by
    intro e he e' he' hne
    rw [disjoint_left]
    intro ρ h1 h2
    obtain ⟨h1, h3⟩ := mem_filter.1 h1
    obtain ⟨_, h4⟩ := mem_filter.1 h2
    have P := (mem_mat.1 h1).glue hp hπ
    have ff : glue pos p ρ π f = f := by rw [off _ f fp, f2]
    have go : ∀ e ∈ ends pos p true (· ≠ p) a π, Conn (glue pos p ρ π) f e → mate π e = mate (glue pos p ρ π) f := by
      intro e he hc
      obtain ⟨k1, k2, k3⟩ := mem_ends.1 he
      obtain ⟨m1, m2, m3, m4⟩ := mate_spec hπ.toPairing (fr e k1)
      exact mate_unique P.toPairing ff (by rw [off _ _ k3, m1]) (hc.trans (m2.glue fr)) (fun K => by rw [K, f4, k2] at m4; simp at m4)
    exact hne (by rw [← mate_mate hπ.toPairing (fr e (mem_ends.1 he).1), go e he h3, ← go e' he' h4, mate_mate hπ.toPairing (fr e' (mem_ends.1 he').1)])
  have b1 : (ends pos p true (· ≠ p) a π).card * (A e₀).card ≤ (mat pos {p}ᶜ a).card := by
    rw [← smul_eq_mul, ← sum_const, ← sum_congr rfl unif, ← card_biUnion disj]
    exact card_le_card fun ρ hρ => by
      obtain ⟨e, _, h1⟩ := mem_biUnion.1 hρ
      exact (mem_filter.1 h1).1
  have b2 : ((mat pos {p}ᶜ a).filter fun ρ => Meets pos (glue pos p ρ π) i p ∧ Meets pos (glue pos p ρ π) i x).card
      ≤ (ends pos p true (· = x) a π).card * (A e₀).card := by
    rw [← smul_eq_mul, ← sum_const, ← sum_congr rfl fun e he => unif e (sub e he)]
    refine le_trans (card_le_card fun ρ hρ => ?_) card_biUnion_le
    obtain ⟨⟨e, h1, h2⟩, _⟩ := cover ρ hρ
    exact mem_biUnion.2 ⟨e, h1, h2⟩
  have b3 : (ends pos p false (· = x) a π).card + 1 ≤ (ends pos p true (· ≠ p) a π).card := by
    rw [card_ends hπ (Or.inl rfl) dp]
    obtain ⟨n1, n2, n3, n4⟩ := mate_spec hπ.toPairing f2
    have mm := mate_mate hπ.toPairing f2
    have : mate π f ∉ ends pos p false (· = x) a π := fun K => by
      have := (mem_ends.1 K).2.2
      rw [mm, f1] at this; exact hix this
    rw [← card_insert_of_notMem this]
    refine card_le_card fun e he => ?_
    rcases mem_insert.1 he with rfl | he
    · exact mem_ends.2 ⟨fe, by rw [n4, f4]; rfl, by rwa [mm]⟩
    · obtain ⟨k1, k2, k3⟩ := mem_ends.1 he
      exact mem_ends.2 ⟨k1, k2, by rw [k3]; exact hxp⟩
  calc _ ≤ ((ends pos p true (· = x) a π).card * (A e₀).card) * (ends pos p true (· ≠ p) a π).card := Nat.mul_le_mul b2 b3
    _ = (ends pos p true (· = x) a π).card * ((ends pos p true (· ≠ p) a π).card * (A e₀).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ b1

end

end RotatorCurrents
