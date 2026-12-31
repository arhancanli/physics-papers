/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Mixing
import RotatorCurrents.Twice

/-! # Lemma 5.1 (a): the walk visits `x`, and a strand through `v` reaches a set `Q`

`Q` is the sphere `|q - v| = n` in the paper. Three cases: the walk visits `v`; the walk avoids `v`, which lies on an arc that begins and ends at `x`
(exchange of two half-edges at `x`: at most as many as in the first case); `v` lies on closed loops only (reversal of a piece from `v` to `Q`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

open Finset
open scoped Classical

namespace RotatorCurrents

noncomputable section

variable {V E : Type*} [Fintype E]
variable {pos : Half E → V} {U W T : Set V} {a : E → Bool} {π ρ : Half E → Half E} {s : V → ℤ} {q u v x X O o : V} {e f h g j k : Half E}

/-- Some strand, arc or loop of `π` visits `v` and a vertex of `Q`. -/
def Through (pos : Half E → V) (π : Half E → Half E) (v : V) (Q : Finset V) : Prop := ∃ h g, pos h = v ∧ pos g ∈ Q ∧ Conn π h g

/-- The strands, arcs and loops through `v` have no free ends except at `q`, and one of them visits `q`. -/
def Looped (pos : Half E → V) (π : Half E → Half E) (v q : V) : Prop :=
  (∀ h k, pos h = v → Conn π h k → π k = k → pos k = q) ∧ ∃ h g, pos h = v ∧ pos g = q ∧ Conn π h g

lemma card_glue_le (hv : v ∉ U) (P Q : (E → Bool) × (Half E → Half E) → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ a π ρ, Matching pos (insert v U) a π → Matching pos {v}ᶜ a ρ → P (a, glue pos v ρ π) → Q (a, π)) :
    ((cfg pos U s).filter P).card ≤ choices pos s v * ((cfg pos (insert v U) s).filter Q).card := by
  simp only [card_filter]
  rw [sum_cfg, sum_cfg, mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [sum_glue hv, mul_sum]
  refine sum_le_sum fun π hπ => ?_
  have : ∀ ρ ∈ mat pos {v}ᶜ a, (if P (a, glue pos v ρ π) then 1 else 0) ≤ if Q (a, π) then 1 else 0 := by
    intro ρ hρ
    have := hPQ a π ρ (mem_mat.1 hπ) (mem_mat.1 hρ)
    split_ifs with h1 h2 <;> first | exact le_refl _ | exact Nat.zero_le _ | exact absurd (this h1) h2
  refine (sum_le_sum this).trans (le_of_eq ?_)
  rw [sum_const, card_loc_eq, mem_orient.1 ha, smul_eq_mul]

/-- Reversal between `o` and `u` keeps the matching, so it keeps every event of the matching. -/
lemma card_flip_pred (hxo : x ≠ o) (hx : x ≠ u) (ho : o ≠ u) (R : (Half E → Half E) → Prop)
    [DecidablePred fun c : (E → Bool) × (Half E → Half E) => Meets pos c.2 x u ∧ R c.2] [DecidablePred fun c : (E → Bool) × (Half E → Half E) => R c.2] :
    ((cfg pos {u} (pt x - pt o)).filter fun c => Meets pos c.2 x u ∧ R c.2).card = ((cfg pos {u} (pt x + pt o - (2 : ℤ) • pt u)).filter fun c => R c.2).card := by
  obtain ⟨⟨i1, i2⟩, b1, b2, b3⟩ := flip_bijection (pos := pos) (∅ : Set V) hxo hx ho
  refine card_nbij (fun c => (rev (flipped pos ∅ x o c.2) c.1, c.2)) (fun c hc => ?_) (fun c hc c' hc' H => ?_) (fun c hc => ?_)
  · obtain ⟨h1, h2, h3⟩ := mem_filter.1 (mem_coe.1 hc)
    exact mem_coe.2 (mem_filter.2 ⟨b1 ⟨h1, h2⟩, h3⟩)
  · obtain ⟨h1, h2, _⟩ := mem_filter.1 (mem_coe.1 hc)
    obtain ⟨h1', h2', _⟩ := mem_filter.1 (mem_coe.1 hc')
    exact b2 ⟨h1, h2⟩ ⟨h1', h2'⟩ H
  · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hc)
    obtain ⟨c', ⟨h3, h4⟩, h5⟩ := b3 h1
    refine ⟨c', mem_coe.2 (mem_filter.2 ⟨h3, h4, ?_⟩), h5⟩
    rw [← h5] at h2; exact h2

/-- **Exchange at `x`**: a loop through `e` that is not on the strand from `f` becomes part of it. -/
lemma merge_swap (hπ : Matching pos {x} a π) (hρ : Matching pos {x}ᶜ a ρ) (dx : div pos a x = 0) {i j e f : Half E} (hij : ∀ (ρ : Half E → Half E) k,
      Matching pos ∅ a (glue pos x ρ π) → glue pos x ρ π k = k → k = i ∨ k = j)
    (i1 : pos i ≠ x) (i2 : π i = i) (e1 : pos e = x) (e2 : out a e = true) (f1 : pos f = x) (f2 : out a f = true) (hf : Conn π f j)
    (ne : ¬Conn (glue pos x ρ π) e i) (ne' : ¬Conn (glue pos x ρ π) e j) :
    Conn (glue pos x (fun k => Equiv.swap e f (ρ (Equiv.swap e f k))) π) i e := by
  have hπ' : Matching pos (insert x ∅) a π := by rwa [insert_empty_eq]
  have fr : ∀ k, pos k = x → π k = k := fun k hk => hπ.cut k hk
  have hρ₂ := swap_matching hρ (e1.trans f1.symm) (e2.trans f2.symm)
  set ρ₂ := fun k => Equiv.swap e f (ρ (Equiv.swap e f k)) with hρ2
  have P := hρ.glue (U := ∅) (by simp) hπ'
  have P₂ := hρ₂.glue (U := ∅) (by simp) hπ'
  have ij₁ := hij ρ
  have ij₂ := hij ρ₂
  set π₁ := glue pos x ρ π with hπ1
  set π₂ := glue pos x ρ₂ π with hπ2
  have off : ∀ (ρ : Half E → Half E) k, pos k ≠ x → glue pos x ρ π k = π k := fun ρ k hk => by simp [glue, hk]
  have sw : ∀ k, k ≠ e → k ≠ f → Equiv.swap e f k = k := fun k => Equiv.swap_apply_of_ne_of_ne
  have form : ∀ k, π₂ k = Equiv.swap e f (π₁ (Equiv.swap e f k)) := by
    intro k
    by_cases hk : pos k = x
    · have : pos (Equiv.swap e f k) = x := by rw [Equiv.swap_apply_def]; split_ifs <;> assumption
      simp only [hπ1, hπ2, glue, hk, this, ite_true, hρ2]
    · have nn : ∀ k, pos k ≠ x → k ≠ e ∧ k ≠ f := fun k hk => ⟨fun K => hk (K ▸ e1), fun K => hk (K ▸ f1)⟩
      have hk' : pos (π k) ≠ x := by rwa [hπ.same]
      rw [sw k (nn k hk).1 (nn k hk).2, hπ2, hπ1, off _ k hk, off _ k hk, sw _ (nn _ hk').1 (nn _ hk').2]
  have nef : ¬Conn π₁ e f := fun K => ne' (K.trans (hf.glue fr))
  have n1 : π₁ e ≠ e := free_none P (by simp) dx e1
  have n2 : π₁ e ≠ f := fun K => nef (by have := Conn.pi (π := π₁) e; rwa [K] at this)
  -- the loop through `e`, opened at `e`
  have Pu := unpair_pairing P.toPairing e e
  have ue : unpair π₁ e e e = e := unpair_free_iff.2 (Or.inl (Or.inl rfl))
  obtain ⟨m1, m2, m3, m4⟩ := mate_spec Pu ue
  have m5 : mate (unpair π₁ e e) e = π₁ e := by
    have c1 : Conn π₁ e (mate (unpair π₁ e e) e) := m2.mono unpair_mono
    rcases unpair_free_iff.1 m1 with (K | K | K | K) | K
    · exact absurd K m3
    · exact K
    · exact absurd K m3
    · exact K
    · rcases ij₁ _ P K with K | K
      · exact absurd (K ▸ c1) ne
      · exact absurd (K ▸ c1) ne'
  rw [m5] at m2
  have step : Conn π₂ e (π₁ e) := by
    refine (m2.mem_of_closed (D := {k | Conn π₂ e k ∧ Conn π₁ e k}) (fun k hk => ⟨hk.1.trans (Conn.opp k), hk.2.trans (Conn.opp k)⟩) (fun k hk => ?_)
      ⟨Conn.refl _, Conn.refl _⟩).1
    by_cases S : k = e ∨ k = π₁ e ∨ k = e ∨ k = π₁ e
    · have : unpair π₁ e e k = k := unpair_free_iff.2 (Or.inl S)
      rw [Set.mem_ofPred_eq, this]; exact hk
    · have h1 : unpair π₁ e e k = π₁ k := by simp only [unpair, S, ite_false]
      have h2 := hk.2.trans (Conn.pi k)
      have h3 : π₂ k = π₁ k := by
        rw [form, sw k (fun K => S (Or.inl K)) (fun K => nef (K ▸ hk.2)), sw _ (fun K => S (Or.inr (Or.inl (by rw [← K, P.invol])))) (fun K => nef (K ▸ h2))]
      rw [Set.mem_ofPred_eq, h1]
      exact ⟨by have := hk.1.trans (Conn.pi (π := π₂) k); rwa [h3] at this, h2⟩
  have fi : π₂ i = i := by rw [hπ2, off _ i i1, i2]
  obtain ⟨n1', n2', n3', n4'⟩ := mate_spec P₂.toPairing fi
  have h4 : mate π₂ i = j := (ij₂ _ P₂ n1').resolve_left n3'
  have h5 : π₂ f = π₁ e := by rw [form, Equiv.swap_apply_right, sw _ n1 n2]
  have h6 : Conn π₂ i (π₁ e) := by
    refine (h4 ▸ n2').trans (((hf.glue fr).symm P₂.invol).trans ?_)
    have := Conn.pi (π := π₂) f
    rwa [h5] at this
  exact h6.trans (step.symm P₂.invol)

/-- Pieces between `v` and `q` after the matchings at `v` and `q` are removed, when all strands through `v` are loops. -/
lemma looped_ends (hvq : v ≠ q) (hπ' : Matching pos T a π) (hv : v ∈ T) (dv : div pos a v = 0) {π₁ : Half E → Half E}
    (same : ∀ k, pos (π₁ k) = pos k)
    (hq : ∀ k, pos k = q → π k = k) (hoff : ∀ k, pos k ≠ v → pos k ≠ q → π k = π₁ k) (H : Looped pos π₁ v q) :
    (ends pos v true (· = q) a π).card = (ends pos v false (· = q) a π).card ∧ 0 < (ends pos v true (· = q) a π).card := by
  obtain ⟨H1, h, g, p1, p2, p3⟩ := H
  have fr : ∀ k, pos k = v → π k = k := fun k hk => hπ'.cut k (hk ▸ hv)
  have mono : ∀ {h g}, Conn π h g → Conn π₁ h g := fun K => K.mono fun k => by
    by_cases c1 : pos k = v
    · exact Or.inl (fr k c1)
    by_cases c2 : pos k = q
    · exact Or.inl (hq k c2)
    · exact Or.inr (hoff k c1 c2)
  have mm : ∀ e, pos e = v → pos (mate π e) = v ∨ pos (mate π e) = q := by
    intro e he
    obtain ⟨m1, m2, m3, m4⟩ := mate_spec hπ'.toPairing (fr e he)
    by_contra K
    rw [not_or] at K
    exact K.2 (H1 e _ he (mono m2) (by rw [← hoff _ K.1 K.2, m1]))
  have eq : ∀ t, ends pos v t (· = q) a π = ends pos v t (· ≠ v) a π := by
    intro t; ext e
    rw [mem_ends, mem_ends]
    constructor
    · rintro ⟨k1, k2, k3⟩; exact ⟨k1, k2, by rw [k3]; exact hvq.symm⟩
    · rintro ⟨k1, k2, k3⟩; exact ⟨k1, k2, (mm e k1).resolve_left k3⟩
  have cc : (ends pos v true (· = q) a π).card = (ends pos v false (· = q) a π).card := by rw [eq, eq]; exact card_ends hπ' hv dv
  refine ⟨cc, ?_⟩
  by_contra K
  have z1 : ends pos v true (· = q) a π = ∅ := card_eq_zero.1 (by omega)
  have z2 : ends pos v false (· = q) a π = ∅ := card_eq_zero.1 (by omega)
  have no : ∀ e, pos e = v → pos (mate π e) ≠ q := by
    intro e he K2
    cases o : out a e
    · exact absurd (z2 ▸ mem_ends.2 ⟨he, o, K2⟩) (notMem_empty _)
    · exact absurd (z1 ▸ mem_ends.2 ⟨he, o, K2⟩) (notMem_empty _)
  have key := p3.mem_of_closed (D := {k | ∃ e, pos e = v ∧ Conn π e k}) (fun k ⟨e, k1, k2⟩ => ⟨e, k1, k2.trans (Conn.opp k)⟩) (fun k ⟨e, k1, k2⟩ => ?_)
    ⟨h, p1, Conn.refl h⟩
  · obtain ⟨e, k1, k2⟩ := key
    obtain ⟨m1, m2, m3, m4⟩ := mate_spec hπ'.toPairing (fr e k1)
    rcases (cls_free hπ'.invol (fr e k1) m1 m2 m3 g).1 ⟨k2, hq g p2⟩ with K2 | K2
    · exact hvq (by rw [← k1, ← K2, p2])
    · exact no e k1 (by rw [← K2, p2])
  · by_cases c1 : pos k = v
    · exact ⟨π₁ k, (same k).trans c1, Conn.refl _⟩
    · have c2 : pos k ≠ q := fun c2 => by
        obtain ⟨m1, m2, m3, m4⟩ := mate_spec hπ'.toPairing (fr e k1)
        rcases (cls_free hπ'.invol (fr e k1) m1 m2 m3 k).1 ⟨k2, hq k c2⟩ with K2 | K2
        · exact c1 (K2 ▸ k1)
        · exact no e k1 (by rw [← K2, c2])
      exact ⟨e, k1, by have := k2.trans (Conn.pi k); rwa [hoff k c1 c2] at this⟩

/-- **The third case**: closed loops through `v` and `q`, with the vertices of `W` unmatched. -/
lemma card_looped [Fintype V] (hv : v ∉ W) (hq : q ∉ W) (hvq : v ≠ q) (sv : s v = 0) (_sq : s q = 0) :
    ((cfg pos W s).filter fun c => Looped pos c.2 v q).card ≤ 2 * ((orient pos (s - (2 : ℤ) • pt v + (2 : ℤ) • pt q)).card * choicesOff pos W s) := by
  have hq2 : q ∉ insert v W := by simp [hvq.symm, hq]
  let T : Set V := insert q (insert v W)
  let Z : (E → Bool) × (Half E → Half E) → Prop := fun c =>
    (ends pos v true (· = q) c.1 c.2).card = (ends pos v false (· = q) c.1 c.2).card ∧ 0 < (ends pos v true (· = q) c.1 c.2).card
  have h1 : ((cfg pos W s).filter fun c => Looped pos c.2 v q).card ≤ choices pos s v * ((cfg pos (insert v W) s).filter fun c => div pos c.1 v = 0 ∧ Z (c.1, cutAt pos {q} c.2)).card := by
    refine (card_le_card (t := (cfg pos W s).filter fun c => div pos c.1 v = 0 ∧ Looped pos c.2 v q) fun c hc => ?_).trans
      (card_glue_le hv _ _ fun a π ρ hπ hρ H => ?_)
    · obtain ⟨k1, k2⟩ := mem_filter.1 hc
      exact mem_filter.2 ⟨k1, by rw [(mem_cfg.1 k1).2, sv], k2⟩
    · obtain ⟨dv, H⟩ := H
      have P := hρ.glue hv hπ
      have C := hπ.cutAt {q}
      refine ⟨dv, looped_ends hvq C (Or.inl (Or.inl rfl)) dv P.same (fun k hk => cutAt_of_mem hk) (fun k k1 k2 => ?_) H⟩
      change cutAt pos {q} π k = glue pos v ρ π k
      rw [cutAt_of_not (by simpa using k2)]; simp [glue, k1]
  have h2 : ((cfg pos (insert v W) s).filter fun c => div pos c.1 v = 0 ∧ Z (c.1, cutAt pos {q} c.2)).card ≤ choices pos s q * ((cfg pos T s).filter Z).card :=
    card_glue_le hq2 _ _ fun a π ρ hπ _ H => by
      have := H.2; rwa [cutAt_glue hπ] at this
  have h3 : ((cfg pos T s).filter Z).card ≤ 2 * (cfg pos T (s - (2 : ℤ) • pt v + (2 : ℤ) • pt q)).card := by
    have := sum_pieces (pos := pos) (s := s) (T := T) hvq (Or.inr (Or.inl rfl)) (Or.inl rfl)
    have h4 : (((cfg pos T s).filter Z).card : ℚ) ≤ 2 * ∑ c ∈ cfg pos T s, ((ends pos v true (· = q) c.1 c.2).card : ℚ) / ((ends pos v false (· = q) c.1 c.2).card + 1) := by
      rw [card_filter, Nat.cast_sum, mul_sum]
      refine sum_le_sum fun c _ => ?_
      by_cases hZ : Z c
      · rw [ite_eq_left hZ, ← hZ.1]
        have h5 : (1 : ℚ) ≤ (ends pos v true (· = q) c.1 c.2).card := by exact_mod_cast hZ.2
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; push_cast; linarith
      · rw [ite_eq_right hZ]; push_cast; positivity
    have h5 := h4.trans (mul_le_mul_of_nonneg_left this (by norm_num))
    exact_mod_cast h5
  rw [card_cfg] at h3
  have h6 : choicesOff pos T (s - (2 : ℤ) • pt v + (2 : ℤ) • pt q) = choicesOff pos T s := choicesOff_congr fun w hw => by
    simp only [T, Set.mem_insert_iff, not_or] at hw
    simp [pt, hw.1, hw.2.1]
  rw [h6] at h3
  rw [choicesOff_insert (s := s) hv, choicesOff_insert (s := s) hq2]
  calc _ ≤ choices pos s v * (choices pos s q * (2 * ((orient pos (s - (2 : ℤ) • pt v + (2 : ℤ) • pt q)).card * choicesOff pos T s))) :=
        h1.trans (Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ h3)))
    _ = _ := by ring

/-- Pieces `p -> x` seen from `x`. -/
lemma ends_swap (hπ : Matching pos T a π) (hv : v ∈ T) (hq : q ∈ T) (t : Bool) : (ends pos v t (· = q) a π).card = (ends pos q (!t) (· = v) a π).card := by
  have go : ∀ {v q : V} {t : Bool}, v ∈ T → ∀ e ∈ ends pos v t (· = q) a π, mate π e ∈ ends pos q (!t) (· = v) a π ∧ mate π (mate π e) = e := by
    intro v q t hv e he
    obtain ⟨k1, k2, k3⟩ := mem_ends.1 he
    have fe := hπ.cut e (k1 ▸ hv)
    have mm := mate_mate hπ.toPairing fe
    exact ⟨mem_ends.2 ⟨k3, by rw [(mate_spec hπ.toPairing fe).2.2.2, k2], by rw [mm, k1]⟩, mm⟩
  refine card_nbij' (mate π) (mate π) (fun e he => mem_coe.2 (go hv e (mem_coe.1 he)).1) (fun e he => ?_) (fun e he => (go hv e (mem_coe.1 he)).2)
    (fun e he => (go hq e (mem_coe.1 he)).2)
  have := (go hq e (mem_coe.1 he)).1
  rw [Bool.not_not] at this; exact mem_coe.2 this

/-- **Arcs from `q` to `q` through `x`** (case two in the proof of Lemma 5.1 (b)). -/
lemma card_ringed [Fintype V] (hx : x ∉ W) (hq : q ∈ W) (sx : s x = 0) :
    ((cfg pos W s).filter fun c => Looped pos c.2 x q).card ≤ 2 * ((orient pos (s - (2 : ℤ) • pt q + (2 : ℤ) • pt x)).card * choicesOff pos W s) := by
  have hxq : x ≠ q := fun K => hx (K ▸ hq)
  let T : Set V := insert x W
  let Z : (E → Bool) × (Half E → Half E) → Prop := fun c =>
    (ends pos q true (· = x) c.1 c.2).card = (ends pos q false (· = x) c.1 c.2).card ∧ 0 < (ends pos q true (· = x) c.1 c.2).card
  have h1 : ((cfg pos W s).filter fun c => Looped pos c.2 x q).card ≤ choices pos s x * ((cfg pos T s).filter Z).card := by
    refine (card_le_card (t := (cfg pos W s).filter fun c => div pos c.1 x = 0 ∧ Looped pos c.2 x q) fun c hc => ?_).trans
      (card_glue_le hx _ _ fun a π ρ hπ hρ H => ?_)
    · obtain ⟨k1, k2⟩ := mem_filter.1 hc
      exact mem_filter.2 ⟨k1, by rw [(mem_cfg.1 k1).2, sx], k2⟩
    · obtain ⟨dx, H⟩ := H
      have P := hρ.glue hx hπ
      have := looped_ends hxq hπ (Or.inl rfl) dx P.same (fun k hk => hπ.cut k (Or.inr (hk ▸ hq))) (fun k k1 _ => by simp [glue, k1]) H
      rw [ends_swap hπ (Or.inl rfl) (Or.inr hq), ends_swap hπ (Or.inl rfl) (Or.inr hq)] at this
      simp only [Bool.not_true, Bool.not_false] at this
      exact ⟨this.1.symm, by rw [← this.1]; exact this.2⟩
  have h3 : ((cfg pos T s).filter Z).card ≤ 2 * (cfg pos T (s - (2 : ℤ) • pt q + (2 : ℤ) • pt x)).card := by
    have := sum_pieces (pos := pos) (s := s) (T := T) hxq.symm (Or.inr hq) (Or.inl rfl)
    have h4 : (((cfg pos T s).filter Z).card : ℚ) ≤ 2 * ∑ c ∈ cfg pos T s, ((ends pos q true (· = x) c.1 c.2).card : ℚ) / ((ends pos q false (· = x) c.1 c.2).card + 1) := by
      rw [card_filter, Nat.cast_sum, mul_sum]
      refine sum_le_sum fun c _ => ?_
      by_cases hZ : Z c
      · rw [ite_eq_left hZ, ← hZ.1]
        have h5 : (1 : ℚ) ≤ (ends pos q true (· = x) c.1 c.2).card := by exact_mod_cast hZ.2
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; push_cast; linarith
      · rw [ite_eq_right hZ]; push_cast; positivity
    have h5 := h4.trans (mul_le_mul_of_nonneg_left this (by norm_num))
    exact_mod_cast h5
  rw [card_cfg] at h3
  have h6 : choicesOff pos T (s - (2 : ℤ) • pt q + (2 : ℤ) • pt x) = choicesOff pos T s := choicesOff_congr fun w hw => by
    simp only [T, Set.mem_insert_iff, not_or] at hw
    have : w ≠ q := fun K => hw.2 (K ▸ hq)
    simp [pt, hw.1, this]
  rw [h6] at h3
  rw [choicesOff_insert (s := s) hx]
  calc _ ≤ choices pos s x * (2 * ((orient pos (s - (2 : ℤ) • pt q + (2 : ℤ) • pt x)).card * choicesOff pos T s)) := h1.trans (Nat.mul_le_mul_left _ h3)
    _ = _ := by ring

end

end RotatorCurrents
