/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Order

/-! # Lemma 4.1: the count

Reversal of one piece from `p` to `x` is a bijection between pairs (configuration, piece `p -> x`) and pairs (configuration of divergence
`s - 2p + 2x`, piece `x -> p`). Together with the uniform exit this gives the bound. -/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RotatorCurrents

noncomputable section

variable {V E : Type*} [Fintype E]
variable {pos : Half E → V} {U W T : Set V} {a : E → Bool} {π ρ : Half E → Half E} {s : V → ℤ} {i p x v : V} {e e' h g k : Half E}

/-- The count of an event does not depend on how it is decided. -/
lemma inst_le {α : Type*} (S : Finset α) (P : α → Prop) (i₁ i₂ : DecidablePred P) {K : ℕ} (h : (@filter α P i₁ S).card ≤ K) : (@filter α P i₂ S).card ≤ K := by
  have : i₁ = i₂ := Subsingleton.elim _ _
  subst this; exact h

lemma inst_le_add {α : Type*} (S : Finset α) (P P' : α → Prop) (i₁ i₂ : DecidablePred P) (i₃ i₄ : DecidablePred P') {c K : ℕ}
    (h : (@filter α P i₁ S).card ≤ c * (@filter α P' i₃ S).card + K) : (@filter α P i₂ S).card ≤ c * (@filter α P' i₄ S).card + K := by
  have h1 : i₁ = i₂ := Subsingleton.elim _ _
  have h2 : i₃ = i₄ := Subsingleton.elim _ _
  subst h1; subst h2; exact h

lemma le_of_nonempty {α : Type*} {S : Finset α} {n : ℕ} (h : S.Nonempty → S.card ≤ n) : S.card ≤ n := by
  rcases S.eq_empty_or_nonempty with H | H
  · rw [H, card_empty]; exact Nat.zero_le _
  · exact h H

lemma card_glue' (hv : v ∉ U) (P Q : (E → Bool) × (Half E → Half E) → Prop) [i₁ : DecidablePred P] [i₂ : DecidablePred Q]
    (hPQ : ∀ a π ρ, Matching pos (insert v U) a π → Matching pos {v}ᶜ a ρ → (P (a, glue pos v ρ π) ↔ Q (a, π))) :
    ((cfg pos U s).filter P).card = choices pos s v * ((cfg pos (insert v U) s).filter Q).card := by
  have h := card_glue (s := s) hv P Q hPQ
  have h1 : i₁ = fun c => Classical.propDecidable (P c) := Subsingleton.elim _ _
  have h2 : i₂ = fun c => Classical.propDecidable (Q c) := Subsingleton.elim _ _
  rw [h1, h2]; exact h

lemma ext_sg {t : Bool} (h : out a e = t) : sg a e = if t then 1 else -1 := by unfold sg; rw [h]

/-- Reversal of a piece between `p` and `x`. -/
lemma reverse_piece (hpx : p ≠ x) (hp : p ∈ T) (hx : x ∈ T) (t : Bool) (hc : (a, π) ∈ cfg pos T s) (he : e ∈ ends pos p t (· = x) a π) :
    (rev (cls π e) a, π) ∈ cfg pos T (s - (if t then (2 : ℤ) else -2) • pt p + (if t then (2 : ℤ) else -2) • pt x)
      ∧ (∀ k, pos k = p → k ≠ e → out (rev (cls π e) a) k = out a k) ∧ out (rev (cls π e) a) e = !t := by
  obtain ⟨hπ, hs⟩ := mem_cfg.1 hc
  obtain ⟨e1, e2, e3⟩ := mem_ends.1 he
  have fe : π e = e := hπ.cut e (e1 ▸ hp)
  obtain ⟨m1, m2, m3, m4⟩ := mate_spec hπ.toPairing fe
  have cl := cls_free hπ.invol fe m1 m2 m3
  have hC := closed_cls (π := π) e
  have nT : ∀ k, π k = k → pos k ∉ T → k ∉ cls π e := by
    intro k k1 k2 k3
    rcases (cl k).1 ⟨mem_cls.1 k3, k1⟩ with rfl | rfl
    · exact k2 (e1 ▸ hp)
    · exact k2 (e3 ▸ hx)
  refine ⟨mem_cfg.2 ⟨hπ.rev hC fun h g hh hg h1 h2 => ?_, ?_⟩, fun k k1 k2 => ?_, ?_⟩
  · rw [out_rev hC, out_rev hC, hπ.maximal h g hh hg h1 h2]
    simp [nT h h1 hh, nT g h2 (by rwa [hg])]
  · rw [div_rev_strand hπ.toPairing fe m1 m2 m3, hs, e1, e3, ext_sg e2]
    cases t <;> simp
  · rw [out_rev hC]
    have : k ∉ cls π e := fun k3 => by
      rcases (cl k).1 ⟨mem_cls.1 k3, hπ.cut k (k1 ▸ hp)⟩ with rfl | rfl
      · exact k2 rfl
      · exact hpx (k1.symm.trans e3)
    simp [this]
  · rw [out_rev hC, e2]; simp [Conn.refl]

lemma reverse_mem_ends (hpx : p ≠ x) (hp : p ∈ T) (hx : x ∈ T) (t : Bool) (hc : (a, π) ∈ cfg pos T s) (he : e ∈ ends pos p t (· = x) a π) :
    e ∈ ends pos p (!t) (· = x) (rev (cls π e) a) π :=
  mem_ends.2 ⟨(mem_ends.1 he).1, (reverse_piece hpx hp hx t hc he).2.2, (mem_ends.1 he).2.2⟩

lemma reverse_ends (hpx : p ≠ x) (hp : p ∈ T) (hx : x ∈ T) (hc : (a, π) ∈ cfg pos T s) (he : e ∈ ends pos p true (· = x) a π) :
    (ends pos p false (· = x) (rev (cls π e) a) π).card = (ends pos p false (· = x) a π).card + 1 := by
  obtain ⟨_, h2, h3⟩ := reverse_piece hpx hp hx true hc he
  obtain ⟨e1, e2, e3⟩ := mem_ends.1 he
  have : e ∉ ends pos p false (· = x) a π := fun K => by
    have := (mem_ends.1 K).2.1; rw [e2] at this; simp at this
  rw [← card_insert_of_notMem this]
  congr 1
  ext k
  rw [mem_insert, mem_ends, mem_ends]
  by_cases hk : k = e
  · subst hk; simp [e1, e3, h3]
  · by_cases hk' : pos k = p
    · simp [hk, hk', h2 k hk' hk]
    · simp [hk, hk']

/-- **Weighted double counting** of the pieces between `p` and `x`. -/
lemma sum_pieces (hpx : p ≠ x) (hp : p ∈ T) (hx : x ∈ T) :
    ∑ c ∈ cfg pos T s, ((ends pos p true (· = x) c.1 c.2).card : ℚ) / ((ends pos p false (· = x) c.1 c.2).card + 1)
      ≤ (cfg pos T (s - (2 : ℤ) • pt p + (2 : ℤ) • pt x)).card := by
  have h1 : ∑ c ∈ cfg pos T s, ((ends pos p true (· = x) c.1 c.2).card : ℚ) / ((ends pos p false (· = x) c.1 c.2).card + 1)
      = ∑ c ∈ cfg pos T (s - (2 : ℤ) • pt p + (2 : ℤ) • pt x), ∑ e ∈ ends pos p false (· = x) c.1 c.2,
          (1 : ℚ) / (ends pos p false (· = x) c.1 c.2).card := by
    have h2 : ∀ c ∈ cfg pos T s, ((ends pos p true (· = x) c.1 c.2).card : ℚ) / ((ends pos p false (· = x) c.1 c.2).card + 1)
        = ∑ e ∈ ends pos p true (· = x) c.1 c.2, (1 : ℚ) / ((ends pos p false (· = x) c.1 c.2).card + 1) := fun c _ => by
      rw [sum_const, nsmul_eq_mul]; ring
    rw [sum_congr rfl h2, sum_sigma', sum_sigma']
    refine sum_nbij' (fun q => ⟨(rev (cls q.1.2 q.2) q.1.1, q.1.2), q.2⟩) (fun q => ⟨(rev (cls q.1.2 q.2) q.1.1, q.1.2), q.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨a, π⟩, e⟩ hq
      obtain ⟨q1, q2⟩ := mem_sigma.1 hq
      have := (reverse_piece hpx hp hx true q1 q2).1
      exact mem_sigma.2 ⟨by simpa using this, reverse_mem_ends hpx hp hx true q1 q2⟩
    · rintro ⟨⟨a, π⟩, e⟩ hq
      obtain ⟨q1, q2⟩ := mem_sigma.1 hq
      have := (reverse_piece hpx hp hx false q1 q2).1
      refine mem_sigma.2 ⟨?_, reverse_mem_ends hpx hp hx false q1 q2⟩
      convert this using 2
      funext w; simp; ring
    · rintro ⟨⟨a, π⟩, e⟩ _; simp
    · rintro ⟨⟨a, π⟩, e⟩ _; simp
    · rintro ⟨⟨a, π⟩, e⟩ hq
      obtain ⟨q1, q2⟩ := mem_sigma.1 hq
      simp only
      rw [reverse_ends hpx hp hx q1 q2]; push_cast; rfl
  rw [h1, ← nsmul_one, ← sum_const]
  refine sum_le_sum fun c _ => ?_
  rw [sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (ends pos p false (· = x) c.1 c.2).card with h | h
  · rw [h]; simp
  · rw [mul_one_div_cancel (by exact_mod_cast h.ne')]

/-- The count with the vertex `x` left unmatched. -/
lemma card_order_cut (hp : p ∉ W) (hx : x ∈ W) (hi : i ∉ W) (hpx : p ≠ x) (sp : s p = 0) (si : s i = 1) :
    ((cfg pos W s).filter fun c => Meets pos c.2 i p ∧ Meets pos c.2 i x).card
      ≤ choices pos s p * (cfg pos (insert p W) (s - (2 : ℤ) • pt p + (2 : ℤ) • pt x)).card := by
  have hip : i ≠ p := fun K => by rw [K, sp] at si; simp at si
  have h1 : (((cfg pos W s).filter fun c => Meets pos c.2 i p ∧ Meets pos c.2 i x).card : ℚ)
      = ∑ c ∈ cfg pos (insert p W) s, (((mat pos {p}ᶜ c.1).filter fun ρ => Meets pos (glue pos p ρ c.2) i p ∧ Meets pos (glue pos p ρ c.2) i x).card : ℚ) := by
    rw [card_filter, Nat.cast_sum, sum_cfg, sum_cfg]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_glue hp]
    refine sum_congr rfl fun π _ => ?_
    rw [card_filter, Nat.cast_sum]
  have h2 : ∀ c ∈ cfg pos (insert p W) s,
      (((mat pos {p}ᶜ c.1).filter fun ρ => Meets pos (glue pos p ρ c.2) i p ∧ Meets pos (glue pos p ρ c.2) i x).card : ℚ)
        ≤ choices pos s p * (((ends pos p true (· = x) c.1 c.2).card : ℚ) / ((ends pos p false (· = x) c.1 c.2).card + 1)) := by
    rintro ⟨a, π⟩ hc
    obtain ⟨hπ, hs⟩ := mem_cfg.1 hc
    have := exit_bound (i := i) (x := x) hp hx hi hip hπ (by rw [hs, sp]) (by rw [hs, si])
    rw [card_loc_eq, hs] at this
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm (choices pos s p : ℚ)]
    exact_mod_cast this
  have h3 := (sum_le_sum h2).trans (le_of_eq (mul_sum _ _ _).symm)
  rw [← h1] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_left (sum_pieces (s := s) (T := insert p W) hpx (Or.inl rfl) (Or.inr hx)) (by positivity))
  exact_mod_cast h4

variable [Fintype V]

/-- **Lemma 4.1, for every multigraph.** Let the divergence `s` vanish at `p` and at `x` and be `1` at `i`; the vertices of `U` are left unmatched.
The number of pairs (orientation with divergence `s`, matching) whose strand from `i` visits `p` before `x` and then visits `x` is at most the number of
orientations with divergence `s - 2p + 2x` times the number of matchings. This is also the count in Proposition 4.2 (b). -/
theorem card_order (hp : p ∉ U) (hx : x ∉ U) (hi : i ∉ U) (hpx : p ≠ x) (sp : s p = 0) (sx : s x = 0) (si : s i = 1) :
    ((cfg pos U s).filter fun c => MeetsBefore pos c.2 i p x).card
      ≤ (orient pos (s - (2 : ℤ) • pt p + (2 : ℤ) • pt x)).card * choicesOff pos U s := by
  have hix : i ≠ x := fun K => by rw [K, sx] at si; simp at si
  have hip : i ≠ p := fun K => by rw [K, sp] at si; simp at si
  have hp2 : p ∉ insert x U := by simp [hpx, hp]
  rw [card_glue' (v := x) hx _ (fun c => Meets pos c.2 i p ∧ Meets pos c.2 i x) (fun a π ρ hπ _ => by
    simp only [MeetsBefore]
    rw [← meets_cut hix, cutAt_glue hπ])]
  refine (Nat.mul_le_mul_left _ (card_order_cut (pos := pos) (s := s) hp2 (Or.inl rfl) (by simp [hix, hi]) hpx sp si)).trans (le_of_eq ?_)
  rw [card_cfg, choicesOff_insert (s := s) hx, choicesOff_insert (s := s) hp2,
    choicesOff_congr (s := s - (2 : ℤ) • pt p + (2 : ℤ) • pt x) (s' := s)]
  · ring
  · intro w hw
    simp only [Set.mem_insert_iff, not_or] at hw
    simp [pt, hw.1, hw.2.1]

end

end RotatorCurrents
