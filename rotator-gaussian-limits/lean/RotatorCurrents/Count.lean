/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Core
import Mathlib.Data.Fintype.CardEmbedding

/-! # The number of matchings of an orientation

At a vertex of degree `d` and divergence `s` there are `max(in, out)! / |s|!` maximal matchings, with `max(in, out) = (d + |s|) / 2`.
So the number of pairs (orientation, matching) with a given divergence is the number of orientations times a factor that depends on the
multigraph and the divergence only. -/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RotatorCurrents

noncomputable section

variable {V E : Type*} [Fintype E]

/-- Orientations with divergence `s`; their number is `O_S(s)`. -/
def orient (pos : Half E → V) (s : V → ℤ) : Finset (E → Bool) := univ.filter fun a => div pos a = s

/-- Matchings of the orientation `a`, with the vertices of `U` left unmatched. -/
def mat (pos : Half E → V) (U : Set V) (a : E → Bool) : Finset (Half E → Half E) := univ.filter (Matching pos U a)

/-- Pairs of an orientation with divergence `s` and a matching off `U`. -/
def cfg (pos : Half E → V) (U : Set V) (s : V → ℤ) : Finset ((E → Bool) × (Half E → Half E)) :=
  univ.filter fun c => Matching pos U c.1 c.2 ∧ div pos c.1 = s

/-- Degree of a vertex (an edge from a vertex to itself counts twice). -/
def deg (pos : Half E → V) (v : V) : ℕ := (univ.filter fun h => pos h = v).card

/-- Number of maximal matchings at a vertex, for a divergence `s`. -/
def choices (pos : Half E → V) (s : V → ℤ) (v : V) : ℕ :=
  ((deg pos v + (s v).natAbs) / 2).descFactorial ((deg pos v - (s v).natAbs) / 2)

variable {pos : Half E → V} {U : Set V} {a : E → Bool} {π ρ : Half E → Half E} {s : V → ℤ} {v : V}

@[simp] lemma mem_orient : a ∈ orient pos s ↔ div pos a = s := by simp [orient]
@[simp] lemma mem_mat : π ∈ mat pos U a ↔ Matching pos U a π := by simp [mat]
@[simp] lemma mem_cfg {c : (E → Bool) × (Half E → Half E)} : c ∈ cfg pos U s ↔ Matching pos U c.1 c.2 ∧ div pos c.1 = s := by simp [cfg]

/-- The matching with all pairs at the vertices of `W` removed. -/
def cutAt (pos : Half E → V) (W : Set V) (π : Half E → Half E) : Half E → Half E := fun h => if pos h ∈ W then h else π h

/-- `ρ` at the vertex `v`, `π` elsewhere. -/
def glue (pos : Half E → V) (v : V) (ρ π : Half E → Half E) : Half E → Half E := fun h => if pos h = v then ρ h else π h

lemma cutAt_of_mem {W : Set V} {h : Half E} (hh : pos h ∈ W) : cutAt pos W π h = h := by simp [cutAt, hh]
lemma cutAt_of_not {W : Set V} {h : Half E} (hh : pos h ∉ W) : cutAt pos W π h = π h := by simp [cutAt, hh]

lemma Matching.cutAt (hπ : Matching pos U a π) (W : Set V) : Matching pos (U ∪ W) a (cutAt pos W π) where
  invol h := by
    by_cases hh : pos h ∈ W
    · rw [cutAt_of_mem hh, cutAt_of_mem hh]
    · rw [cutAt_of_not hh, cutAt_of_not (by rwa [hπ.same]), hπ.invol]
  same h := by
    by_cases hh : pos h ∈ W
    · rw [cutAt_of_mem hh]
    · rw [cutAt_of_not hh, hπ.same]
  sign h := by
    by_cases hh : pos h ∈ W
    · rw [cutAt_of_mem hh]; exact fun H => absurd rfl H
    · rw [cutAt_of_not hh]; exact hπ.sign h
  cut h hh := by
    by_cases hw : pos h ∈ W
    · exact cutAt_of_mem hw
    · rw [cutAt_of_not hw]; exact hπ.cut h (hh.resolve_right hw)
  maximal h g hh hg := by
    have h1 : pos h ∉ W := fun H => hh (Or.inr H)
    rw [cutAt_of_not h1, cutAt_of_not (by rwa [hg])]
    exact hπ.maximal h g (fun H => hh (Or.inl H)) hg

lemma Matching.glue (hv : v ∉ U) (hρ : Matching pos {v}ᶜ a ρ) (hπ : Matching pos (insert v U) a π) : Matching pos U a (glue pos v ρ π) where
  invol h := by
    by_cases hh : pos h = v
    · simp [RotatorCurrents.glue, hh, hρ.same, hρ.invol]
    · simp [RotatorCurrents.glue, hh, hπ.same, hπ.invol]
  same h := by
    by_cases hh : pos h = v
    · simp [RotatorCurrents.glue, hh, hρ.same]
    · simp [RotatorCurrents.glue, hh, hπ.same]
  sign h := by
    by_cases hh : pos h = v
    · simpa [RotatorCurrents.glue, hh] using hρ.sign h
    · simpa [RotatorCurrents.glue, hh] using hπ.sign h
  cut h hh := by
    have h1 : pos h ≠ v := fun H => hv (H ▸ hh)
    simp only [RotatorCurrents.glue, h1, ite_false]; exact hπ.cut h (Or.inr hh)
  maximal h g hh hg := by
    by_cases hv : pos h = v
    · simpa [RotatorCurrents.glue, hv, hg] using hρ.maximal h g (by simp [hv]) hg
    · simpa [RotatorCurrents.glue, hv, hg] using hπ.maximal h g (by simp [hv, hh]) hg

/-- Every matching off `U` consists of a matching at `v` and a matching off `U` and `v`, chosen independently. -/
lemma sum_glue {M : Type*} [AddCommMonoid M] (hv : v ∉ U) (F : (Half E → Half E) → M) :
    ∑ π ∈ mat pos U a, F π = ∑ π ∈ mat pos (insert v U) a, ∑ ρ ∈ mat pos {v}ᶜ a, F (glue pos v ρ π) := by
  rw [← sum_product']
  symm
  refine sum_nbij' (fun p => glue pos v p.2 p.1) (fun π => (cutAt pos {v} π, cutAt pos {v}ᶜ π)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨π, ρ⟩ hp
    simp only [mem_product, mem_mat] at hp ⊢
    exact hp.2.glue hv hp.1
  · intro π hπ
    simp only [mem_product, mem_mat] at hπ ⊢
    refine ⟨by have := hπ.cutAt {v}; rwa [Set.union_singleton] at this, ?_⟩
    have := hπ.cutAt {v}ᶜ
    rwa [Set.union_eq_self_of_subset_left] at this
    intro w hw H
    exact hv (H ▸ hw)
  · rintro ⟨π, ρ⟩ hp
    simp only [mem_product, mem_mat] at hp
    refine Prod.ext (funext fun h => ?_) (funext fun h => ?_)
    · by_cases hh : pos h = v
      · simp [cutAt, hh, hp.1.cut h (Or.inl hh)]
      · simp [cutAt, glue, hh]
    · by_cases hh : pos h = v
      · simp [cutAt, glue, hh]
      · simp [cutAt, hh, hp.2.cut h hh]
  · intro π _
    funext h
    by_cases hh : pos h = v <;> simp [cutAt, glue, hh]
  · intro _ _; rfl

/-- The half-edges at `v` that are outgoing (`t = true`) or incoming (`t = false`). -/
def side (pos : Half E → V) (a : E → Bool) (v : V) (t : Bool) : Finset (Half E) := univ.filter fun h => pos h = v ∧ out a h = t

@[simp] lemma mem_side {t : Bool} {h : Half E} : h ∈ side pos a v t ↔ pos h = v ∧ out a h = t := by simp [side]

lemma side_deg : (side pos a v true).card + (side pos a v false).card = deg pos v := by
  simp only [side, deg, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  by_cases hh : pos h = v <;> cases h1 : out a h <;> simp [hh]

lemma side_div : div pos a v = ((side pos a v true).card : ℤ) - (side pos a v false).card := by
  simp only [div, side, card_filter, sum_filter, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun h _ => ?_
  by_cases hh : pos h = v <;> cases h1 : out a h <;> simp [hh, sg, h1]

/-- The matching at `v` given by an injection of the smaller side into the larger one. -/
def ext {t : Bool} (j : side pos a v t ↪ side pos a v (!t)) : Half E → Half E := fun h =>
  if hA : h ∈ side pos a v t then (j ⟨h, hA⟩).1 else if hB : ∃ x, (j x).1 = h then (Classical.choose hB).1 else h

lemma ext_left {t : Bool} (j : side pos a v t ↪ side pos a v (!t)) (x) : ext j x.1 = (j x).1 := by simp [ext, x.2]

lemma not_left {t : Bool} (j : side pos a v t ↪ side pos a v (!t)) (x) : (j x).1 ∉ side pos a v t := by
  intro H
  have h1 := (mem_side.1 H).2
  have h2 := (mem_side.1 (j x).2).2
  rw [h1] at h2; cases t <;> simp at h2

lemma ext_right {t : Bool} (j : side pos a v t ↪ side pos a v (!t)) (x) : ext j (j x).1 = x.1 := by
  have hB : ∃ y, (j y).1 = (j x).1 := ⟨x, rfl⟩
  rw [ext, dite_eq_right (not_left j x), dite_eq_left hB]
  exact congrArg Subtype.val (j.injective (Subtype.ext (Classical.choose_spec hB)))

lemma ext_other {t : Bool} (j : side pos a v t ↪ side pos a v (!t)) {h} (h1 : h ∉ side pos a v t) (h2 : ¬∃ x, (j x).1 = h) : ext j h = h := by
  rw [ext, dite_eq_right h1, dite_eq_right h2]

lemma ext_cases {t : Bool} (j : side pos a v t ↪ side pos a v (!t)) (h : Half E) :
    (∃ x : side pos a v t, x.1 = h) ∨ (∃ x, (j x).1 = h) ∨ (h ∉ side pos a v t ∧ ¬∃ x, (j x).1 = h) := by
  by_cases h1 : h ∈ side pos a v t
  · exact Or.inl ⟨⟨h, h1⟩, rfl⟩
  · by_cases h2 : ∃ x, (j x).1 = h
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

lemma ext_matching {t : Bool} (j : side pos a v t ↪ side pos a v (!t)) : Matching pos {v}ᶜ a (ext j) where
  invol h := by
    rcases ext_cases j h with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨h1, h2⟩
    · rw [ext_left, ext_right]
    · rw [ext_right, ext_left]
    · rw [ext_other j h1 h2, ext_other j h1 h2]
  same h := by
    rcases ext_cases j h with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨h1, h2⟩
    · rw [ext_left, (mem_side.1 x.2).1, (mem_side.1 (j x).2).1]
    · rw [ext_right, (mem_side.1 x.2).1, (mem_side.1 (j x).2).1]
    · rw [ext_other j h1 h2]
  sign h := by
    rcases ext_cases j h with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨h1, h2⟩
    · rw [ext_left, (mem_side.1 x.2).2, (mem_side.1 (j x).2).2]; exact fun _ => rfl
    · rw [ext_right, (mem_side.1 x.2).2, (mem_side.1 (j x).2).2]; simp
    · rw [ext_other j h1 h2]; exact fun H => absurd rfl H
  cut h hh := by
    rcases ext_cases j h with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨h1, h2⟩
    · exact absurd (mem_side.1 x.2).1 hh
    · exact absurd (mem_side.1 (j x).2).1 hh
    · exact ext_other j h1 h2
  maximal := by
    have key : ∀ h, pos h = v → ext j h = h → out a h = !t := by
      intro h h0 hh
      rcases ext_cases j h with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨h1, h2⟩
      · rw [ext_left] at hh
        exact absurd (hh ▸ x.2) (not_left j x)
      · exact (mem_side.1 (j x).2).2
      · have : out a h ≠ t := fun H => h1 (mem_side.2 ⟨h0, H⟩)
        cases t <;> simpa using this
    intro h g hh hg h1 h2
    have h0 : pos h = v := by simpa using hh
    rw [key h h0 h1, key g (hg.trans h0) h2]

lemma side_matched {t : Bool} (hρ : Matching pos {v}ᶜ a ρ) (hc : (side pos a v t).card ≤ (side pos a v (!t)).card) {x} (hx : x ∈ side pos a v t) :
    ρ x ≠ x := by
  intro H
  have h1 : ((side pos a v (!t))).card ≤ ((side pos a v t).erase x).card := by
    refine card_le_card_of_injOn ρ (fun y hy => ?_) (fun y _ z _ hyz => ?_)
    · have hy := mem_side.1 (mem_coe.1 hy)
      have hx := mem_side.1 hx
      have h2 : ρ y ≠ y := by
        intro H2
        have := hρ.maximal x y (by simp [hx.1]) (hy.1.trans hx.1.symm) H H2
        rw [hx.2, hy.2] at this; cases t <;> simp at this
      refine mem_coe.2 (mem_erase.2 ⟨fun H3 => ?_, mem_side.2 ⟨(hρ.same y).trans hy.1, by rw [hρ.sign y h2, hy.2, Bool.not_not]⟩⟩)
      have := congrArg ρ H3
      rw [hρ.invol, H] at this
      exact h2 (by rw [this, H])
    · have := congrArg ρ hyz
      rwa [hρ.invol, hρ.invol] at this
  rw [card_erase_of_mem hx] at h1
  have := card_pos.2 ⟨x, hx⟩
  omega

lemma card_loc (t : Bool) (hc : (side pos a v t).card ≤ (side pos a v (!t)).card) :
    (mat pos {v}ᶜ a).card = (side pos a v (!t)).card.descFactorial (side pos a v t).card := by
  have h0 := Fintype.card_embedding_eq (α := side pos a v t) (β := side pos a v (!t))
  rw [Fintype.card_coe, Fintype.card_coe] at h0
  rw [← h0, ← Finset.card_univ]
  symm
  refine card_bij (fun j _ => ext j) (fun j _ => mem_mat.2 (ext_matching j)) (fun i _ j _ hij => ?_) (fun ρ hρ => ?_)
  · refine DFunLike.ext _ _ fun x => Subtype.ext ?_
    rw [← ext_left, ← ext_left]; exact congrFun hij x.1
  · have hρ := mem_mat.1 hρ
    have hm (x : side pos a v t) : ρ x.1 ∈ side pos a v (!t) :=
      mem_side.2 ⟨(hρ.same _).trans (mem_side.1 x.2).1, by rw [hρ.sign _ (side_matched hρ hc x.2), (mem_side.1 x.2).2]⟩
    let j : side pos a v t ↪ side pos a v (!t) := ⟨fun x => ⟨ρ x.1, hm x⟩, fun x y hxy => by
      have := congrArg ρ (congrArg Subtype.val hxy)
      simp only [hρ.invol] at this
      exact Subtype.ext this⟩
    refine ⟨j, mem_univ _, funext fun h => ?_⟩
    rcases ext_cases j h with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨h1, h2⟩
    · rw [ext_left]; rfl
    · rw [ext_right]; exact (hρ.invol _).symm
    · rw [ext_other j h1 h2]
      by_contra H
      have h3 : ρ h ≠ h := fun K => H K.symm
      have h4 : pos h = v := by by_contra K; exact h3 (hρ.cut h K)
      have h5 : out a h = !t := by
        have : out a h ≠ t := fun K => h1 (mem_side.2 ⟨h4, K⟩)
        cases t <;> simpa using this
      have h6 : ρ h ∈ side pos a v t := mem_side.2 ⟨(hρ.same h).trans h4, by rw [hρ.sign h h3, h5, Bool.not_not]⟩
      exact h2 ⟨⟨ρ h, h6⟩, hρ.invol h⟩

lemma card_loc_eq : (mat pos {v}ᶜ a).card = choices pos (div pos a) v := by
  have h1 := side_deg (pos := pos) (a := a) (v := v)
  have h2 := side_div (pos := pos) (a := a) (v := v)
  unfold choices
  rcases le_total (side pos a v true).card (side pos a v false).card with h | h
  · rw [card_loc true h]
    congr 1 <;> (try simp only [Bool.not_true]) <;> omega
  · rw [card_loc false h]
    congr 1 <;> (try simp only [Bool.not_false]) <;> omega

variable [Fintype V]

/-- The number of matchings off `U` of an orientation: one factor for each vertex outside `U`. -/
def choicesOff (pos : Half E → V) (U : Set V) (s : V → ℤ) : ℕ := ∏ v with v ∉ U, choices pos s v

lemma choicesOff_insert (hv : v ∉ U) : choicesOff pos U s = choices pos s v * choicesOff pos (insert v U) s := by
  have h1 : univ.filter (fun w => w ∉ U) = insert v (univ.filter fun w => w ∉ insert v U) := by
    ext w; by_cases h : w = v <;> simp [h, hv]
  rw [choicesOff, h1, prod_insert (by simp)]
  congr 1
  exact prod_congr (by ext; simp) fun _ _ => rfl

lemma card_mat (U : Set V) : (mat pos U a).card = choicesOff pos U (div pos a) := by
  suffices H : ∀ W : Finset V, ∀ U : Set V, (∀ v, v ∈ W ↔ v ∉ U) → (mat pos U a).card = choicesOff pos U (div pos a) from
    H (univ.filter fun v => v ∉ U) U (by simp)
  intro W
  induction W using Finset.induction_on with
  | empty =>
    intro U hU
    have hU : ∀ v, v ∈ U := fun v => by by_contra H; simpa using (hU v).2 H
    have h1 : mat pos U a = {id} := by
      ext π; simp only [mem_mat, mem_singleton]
      constructor
      · exact fun H => funext fun h => H.cut h (hU _)
      · rintro rfl
        exact ⟨⟨fun _ => rfl, fun _ => rfl, fun _ H => absurd rfl H⟩, fun _ _ => rfl, fun h _ H => absurd (hU _) H⟩
    rw [h1, card_singleton, choicesOff, filter_false_of_mem (fun v _ => not_not.2 (hU v)), prod_empty]
  | insert v W hv ih =>
    intro U hU
    have h1 : v ∉ U := (hU v).1 (mem_insert_self _ _)
    have h2 := ih (insert v U) (fun w => by
      by_cases h : w = v
      · simp [h, hv]
      · have := hU w; simp only [mem_insert, h, false_or] at this; simp [h, this])
    have h3 := sum_glue (pos := pos) (a := a) h1 (fun _ => 1)
    simp only [sum_const, smul_eq_mul, mul_one] at h3
    rw [h3, h2, card_loc_eq, choicesOff_insert h1, mul_comm]

omit [Fintype V] in
lemma sum_cfg {M : Type*} [AddCommMonoid M] (F : (E → Bool) × (Half E → Half E) → M) :
    ∑ c ∈ cfg pos U s, F c = ∑ a ∈ orient pos s, ∑ π ∈ mat pos U a, F (a, π) := by
  simp only [cfg, orient, mat, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : div pos a = s <;> simp [h]

/-- **Number of pairs (orientation, matching)**: the number of orientations times a factor that depends on the multigraph and the divergence only. -/
theorem card_cfg (U : Set V) (s : V → ℤ) : (cfg pos U s).card = (orient pos s).card * choicesOff pos U s := by
  have h := sum_cfg (pos := pos) (U := U) (s := s) (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at h
  rw [h, sum_congr rfl fun a ha => by rw [card_mat, mem_orient.1 ha], sum_const, smul_eq_mul]

/-- For divergence `-1`, `0`, `1` the factor is `max(in, out)!`. -/
lemma choices_small (h : (s v).natAbs ≤ 1) (hd : ∃ a : E → Bool, div pos a = s) :
    choices pos s v = ((deg pos v + (s v).natAbs) / 2).factorial := by
  obtain ⟨a, rfl⟩ := hd
  have h1 := side_deg (pos := pos) (a := a) (v := v)
  have h2 := side_div (pos := pos) (a := a) (v := v)
  unfold choices
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h0
  · rw [h0]; simp [Nat.descFactorial_self]
  · rw [h0]
    obtain ⟨n, hn⟩ : ∃ n, (deg pos v + 1) / 2 = n + 1 := ⟨(deg pos v + 1) / 2 - 1, by omega⟩
    have hn' : (deg pos v - 1) / 2 = n := by omega
    rw [hn, hn']
    have := Nat.factorial_mul_descFactorial (n := n + 1) (k := n) (by omega)
    simpa using this

end

end RotatorCurrents
