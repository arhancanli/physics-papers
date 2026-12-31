/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Tree

/-! # Cutting a walk at its first visit of a vertex; the first common vertex of two walks -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped Classical Nat

namespace RotatorCurrents

noncomputable section

variable {V E₀ : Type*} [Fintype V] [Fintype E₀] {src tgt : E₀ → V} {b : E₀ → ℝ}

/-! ## Events, whatever the way to decide them -/

section
variable {α : Type*} {p q : α → Prop} {S : Finset α}

lemma of_filter {i : DecidablePred p} {a : α} (h : a ∈ @filter α p i S) : a ∈ S ∧ p a := (@mem_filter α p i S a).1 h
lemma to_filter {i : DecidablePred p} {a : α} (h : a ∈ S ∧ p a) : a ∈ @filter α p i S := (@mem_filter α p i S a).2 h
lemma no_filter {i : DecidablePred p} (h : ∀ a ∈ S, ¬p a) : (@filter α p i S).card = 0 :=
  card_eq_zero.2 (eq_empty_of_forall_notMem fun a ha => h a (of_filter ha).1 (of_filter ha).2)
lemma card_filter_imp {i : DecidablePred p} {j : DecidablePred q} (h : ∀ a ∈ S, p a → q a) : (@filter α p i S).card ≤ (@filter α q j S).card :=
  card_le_card fun a ha => to_filter ⟨(of_filter ha).1, h a (of_filter ha).1 (of_filter ha).2⟩
lemma card_filter_iff {i : DecidablePred p} {j : DecidablePred q} (h : ∀ a ∈ S, p a ↔ q a) : (@filter α p i S).card = (@filter α q j S).card :=
  le_antisymm (card_filter_imp fun a ha => (h a ha).1) (card_filter_imp fun a ha => (h a ha).2)
lemma one_filter {i : DecidablePred p} (h : ∀ a ∈ S, ∀ b ∈ S, p a → p b → a = b) : (@filter α p i S).card ≤ 1 :=
  card_le_one.2 fun a ha b hb => h a (of_filter ha).1 b (of_filter hb).1 (of_filter ha).2 (of_filter hb).2

end

/-! ## Sums of probabilities -/

/-- Comparison of sums of probabilities by counting, for every configuration, the events that occur. -/
lemma sum_prob_le (hb : ∀ e, 0 ≤ b e) {ι κ : Type*} (S : Finset ι) (T : Finset κ) {U : Set V} {s : V → ℤ}
    (R : ι → ∀ n, (Half (Fin n) → V) → (Half (Fin n) → Half (Fin n)) → Prop) (R' : κ → ∀ n, (Half (Fin n) → V) → (Half (Fin n) → Half (Fin n)) → Prop)
    (H : ∀ n (f : Fin n → E₀), ∀ c ∈ cfg (posOf src tgt f) U s,
      (S.filter fun i => R i n (posOf src tgt f) c.2).card ≤ (T.filter fun j => R' j n (posOf src tgt f) c.2).card) :
    ∑ i ∈ S, prob src tgt b U s (R i) ≤ ∑ j ∈ T, prob src tgt b U s (R' j) := by
  unfold prob
  rw [← sum_div, ← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Zc_nonneg hb s)
  have f1 : ∀ i ∈ S, Fine b fun n f => (((cfg (posOf src tgt f) U s).filter fun c => R i n (posOf src tgt f) c.2).card : ℝ) / choicesOff (posOf src tgt f) U s :=
    fun i _ => summable_total fun n f => ratio_abs f U s _
  have f2 : ∀ j ∈ T, Fine b fun n f => (((cfg (posOf src tgt f) U s).filter fun c => R' j n (posOf src tgt f) c.2).card : ℝ) / choicesOff (posOf src tgt f) U s :=
    fun j _ => summable_total fun n f => ratio_abs f U s _
  have g1 := total_sum (b := b) S f1
  have g2 := total_sum (b := b) T f2
  rw [← g1.2, ← g2.2]
  refine total_mono' hb g1.1 g2.1 fun n f => ?_
  rw [← sum_div, ← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h : ∑ i ∈ S, ((cfg (posOf src tgt f) U s).filter fun c => R i n (posOf src tgt f) c.2).card
      ≤ ∑ j ∈ T, ((cfg (posOf src tgt f) U s).filter fun c => R' j n (posOf src tgt f) c.2).card := by
    simp only [card_filter]
    rw [sum_comm, sum_comm (s := T)]
    refine sum_le_sum fun c hc => ?_
    rw [← card_filter, ← card_filter]
    exact H n f c hc
  exact_mod_cast h

/-- An event that implies one of several events. -/
lemma prob_le_sum (hb : ∀ e, 0 ≤ b e) {κ : Type*} (T : Finset κ) {U : Set V} {s : V → ℤ}
    (P : ∀ n, (Half (Fin n) → V) → (Half (Fin n) → Half (Fin n)) → Prop) (R' : κ → ∀ n, (Half (Fin n) → V) → (Half (Fin n) → Half (Fin n)) → Prop)
    (H : ∀ n (f : Fin n → E₀), ∀ c ∈ cfg (posOf src tgt f) U s, P n (posOf src tgt f) c.2 → ∃ j ∈ T, R' j n (posOf src tgt f) c.2) :
    prob src tgt b U s P ≤ ∑ j ∈ T, prob src tgt b U s (R' j) := by
  have := sum_prob_le (src := src) (tgt := tgt) (b := b) hb ({()} : Finset Unit) T (U := U) (s := s) (fun _ => P) R' fun n f c hc => by
    by_cases h : P n (posOf src tgt f) c.2
    · obtain ⟨j, hj, r⟩ := H n f c hc h
      exact (card_le_one.2 fun _ _ _ _ => rfl).trans (card_pos.2 ⟨j, to_filter ⟨hj, r⟩⟩)
    · rw [no_filter fun _ _ => h]; exact Nat.zero_le _
  simpa using this

/-! ## The first part of a walk -/

/-- The law of the range of the walk `x → v` up to its first visit of `v`. -/
def firstLaw (src tgt : E₀ → V) (b : E₀ → ℝ) (x v : V) (A : Finset V) : ℝ := prob src tgt b {v} (pt x - pt v) fun _ pos π => walkRange pos π x = A

/-- `P^{xy}` (the walk visits `v`, and its part up to the first visit of `v` has the range `A`). -/
def firstPart (src tgt : E₀ → V) (b : E₀ → ℝ) (x y v : V) (A : Finset V) : ℝ :=
  prob src tgt b ∅ (pt x - pt y) fun _ pos π => Meets pos π x v ∧ walkRange pos (cutAt pos {v} π) x = A

lemma firstPart_nonneg (hb : ∀ e, 0 ≤ b e) (x y v : V) (A : Finset V) : 0 ≤ firstPart src tgt b x y v A := (prob_mem hb _ _ _).1
lemma firstLaw_nonneg (hb : ∀ e, 0 ≤ b e) (x v : V) (A : Finset V) : 0 ≤ firstLaw src tgt b x v A := (prob_mem hb _ _ _).1

/-- Without the matching at `v`, the strand that visits `v` ends there. -/
lemma meets_ends {E : Type*} [Fintype E] {pos : Half E → V} {a : E → Bool} {π : Half E → Half E} {x v : V} (hπ : Matching pos {v} a π) (hx : x ≠ v) :
    Meets pos π x v ↔ EndsAt pos π x v :=
  ⟨fun ⟨h, g, h1, h2, h3, h4⟩ => ⟨h, g, h1, h2, h3, hπ.cut g h3, fun K => hx (by rw [← h1, ← h3, K]), h4⟩, fun ⟨h, g, h1, h2, h3, _, _, h4⟩ => ⟨h, g, h1, h2, h3, h4⟩⟩

/-- The matching at `v` does not matter for the first part. -/
lemma firstPart_cut (hb : ∀ e, 0 ≤ b e) {x y v : V} (hx : x ≠ v) (A : Finset V) :
    Zc src tgt b (pt x - pt y) * firstPart src tgt b x y v A
      = total b fun _ f => (((cfg (posOf src tgt f) {v} (pt x - pt y)).filter fun c => EndsWith (posOf src tgt f) c.2 x v (Is A)).card : ℝ)
        / choicesOff (posOf src tgt f) {v} (pt x - pt y) := by
  rw [firstPart, Zc_mul_prob hb]
  refine tsum_congr fun n => sum_congr rfl fun f _ => ?_
  beta_reduce
  congr 1
  rw [card_glue (v := v) (U := ∅) (by simp) _ (fun c => Meets (posOf src tgt f) c.2 x v ∧ walkRange (posOf src tgt f) c.2 x = A) (fun a π ρ hπ _ => by
    simp only
    rw [← meets_cut hx, cutAt_glue hπ]), choicesOff_insert (v := v) (U := ∅) (by simp), insert_empty_eq, Nat.cast_mul, Nat.cast_mul]
  have c0 : ((choices (posOf src tgt f) (pt x - pt y) v : ℕ) : ℝ) ≠ 0 := by
    have := choicesOff_pos (posOf src tgt f) ∅ (pt x - pt y)
    rw [choicesOff_insert (v := v) (U := ∅) (by simp)] at this
    exact_mod_cast (Nat.pos_of_mul_pos_right this).ne'
  rw [mul_div_mul_left _ _ c0]
  refine congrArg (fun k : ℕ => (k : ℝ) / _) (card_filter_iff fun c hc => ?_)
  rw [meets_ends (mem_cfg.1 hc).1 hx]; rfl

/-- **Cutting at the first visit of `v`** (Lemma 3.4 in the form in which it is used for second parts):
`G(x,y) P^{xy}(ω visits v, first part has range A) ≤ G(x,v) P^{xv}(first part has range A) G(v,y)`. -/
theorem cut_at_first (hb : ∀ e, 0 ≤ b e) {x y v : V} (hxy : x ≠ y) (hx : x ≠ v) (A : Finset V) :
    corr src tgt b (pt x - pt y) * firstPart src tgt b x y v A
      ≤ corr src tgt b (pt x - pt v) * firstLaw src tgt b x v A * corr src tgt b (pt v - pt y) := by
  have z0 := Zc_zero_pos (src := src) (tgt := tgt) hb
  have h1 : Zc src tgt b (pt x - pt v) * firstLaw src tgt b x v A = total b fun _ g => (if Is A (verts (posOf src tgt g)) then
      ((walks (posOf src tgt g) {v} x v).card : ℝ) else 0) * ZK src tgt b (time (posOf src tgt g) {v}) 0 := walk_law hb (by simpa using hx) hx (by simp) (Is A)
  have h2 : Zc src tgt b (pt x - pt y) * firstPart src tgt b x y v A ≤ (Zc src tgt b (pt x - pt v) * firstLaw src tgt b x v A) * corr src tgt b (pt v - pt y) := by
    rw [firstPart_cut hb hx]
    by_cases hvy : v = y
    · subst hvy
      rw [sub_self, corr_zero hb, mul_one, firstLaw, Zc_mul_prob hb]
      exact total_mono hb (fun n f => ratio_abs f _ _ _) (fun n f => ratio_abs f _ _ _) fun n f => div_le_div_of_nonneg_right (Nat.cast_le.2 (card_filter_imp fun c _ h => h.2)) (Nat.cast_nonneg _)
    · have h3 := walk_split (src := src) (tgt := tgt) (b := b) (U := {v}) (s := pt x - pt y) (x := x) (y := v) (by simpa using hx) (by simp [pt, hxy])
        (Or.inl rfl) (fun w _ => unit_charge x y w hxy) (K := 0) (fun _ _ => rfl) (Is A)
      simp only [loc_zero, mul_one, zero_add] at h3
      rw [h3, h1, show (pt x - pt y - pt x + pt v : V → ℤ) = pt v - pt y by abel, mul_comm, ← total_smul]
      have f1 := walk_fine (src := src) (tgt := tgt) hb (U := {v}) hx 0 (pt v - pt y) (Is A)
      have f2 := walk_fine (src := src) (tgt := tgt) hb (U := {v}) hx 0 0 (Is A)
      simp only [zero_add] at f1 f2
      refine total_mono' hb f1 ((f2.mul_left (corr src tgt b (pt v - pt y))).congr fun n => by rw [mul_sum]; exact sum_congr rfl fun f _ => by ring) fun n g => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (second_walk hb _ _) (by split_ifs <;> positivity)
  have h3 : corr src tgt b (pt x - pt y) * firstPart src tgt b x y v A = Zc src tgt b (pt x - pt y) * firstPart src tgt b x y v A / Zc src tgt b 0 := by
    unfold corr; ring
  have h4 : corr src tgt b (pt x - pt v) * firstLaw src tgt b x v A * corr src tgt b (pt v - pt y)
      = Zc src tgt b (pt x - pt v) * firstLaw src tgt b x v A * corr src tgt b (pt v - pt y) / Zc src tgt b 0 := by
    conv_lhs => rw [show corr src tgt b (pt x - pt v) = Zc src tgt b (pt x - pt v) / Zc src tgt b 0 from rfl]
    ring
  rw [h3, h4]
  exact div_le_div_of_nonneg_right h2 z0.le

/-! ## The first common vertex -/

/-- A strand that visits the set `B` has a first vertex in `B`. -/
lemma first_vertex {E : Type*} [Fintype E] {pos : Half E → V} {a : E → Bool} {π : Half E → Half E} {x : V} {B : Finset V} (hπ : Pairing pos a π) (hx : x ∉ B)
    (h1 : ¬Disjoint (walkRange pos π x) B) (hu : ∀ h g, pos h = x → pos g = x → π h = h → π g = g → g = h) :
    ∃ v ∈ B, Meets pos π x v ∧ walkRange pos (cutAt pos {v} π) x ∩ B = {v} := by
  obtain ⟨w, w1, w2⟩ := not_disjoint_iff.1 h1
  obtain ⟨h, k, p1, p2, p3, p4⟩ := mem_walkRange.1 w1
  let ρ := cutAt pos (B : Set V) π
  have cB : ∀ g, pos g ∈ B → ρ g = g := fun g hg => cutAt_of_mem (by simpa using hg)
  have cN : ∀ g, pos g ∉ B → ρ g = π g := fun g hg => cutAt_of_not (by simpa using hg)
  have hρ : Pairing pos a ρ :=
    { invol := fun g => by
        by_cases hg : pos g ∈ B
        · rw [cB g hg, cB g hg]
        · rw [cN g hg, cN _ (by rwa [hπ.same]), hπ.invol]
      same := fun g => by
        by_cases hg : pos g ∈ B
        · rw [cB g hg]
        · rw [cN g hg, hπ.same]
      sign := fun g hg => by
        by_cases hg' : pos g ∈ B
        · exact absurd (cB g hg') hg
        · rw [cN g hg'] at hg ⊢; exact hπ.sign g hg }
  have h0 : ρ h = h := by rw [cN h (by rwa [p1]), p2]
  -- the strand without the matchings in `B` reaches `B`
  obtain ⟨g, g1, g2⟩ : ∃ g, Conn ρ h g ∧ pos g ∈ B := by
    by_contra N; push Not at N
    have := Conn.to_cut (pos := pos) (π := π) (W := (B : Set V)) (h := h) (g := k) (fun j hj => by simpa using N j hj) p4
    exact N k this (by rwa [p3])
  have gh : g ≠ h := fun K => hx (by rw [← p1, ← K]; exact g2)
  have only : ∀ j, Conn ρ h j → pos j ∈ B → j = g := fun j hj hB =>
    Conn.end_unique hρ.invol h0 (cB j hB) (cB g g2) hj g1 (fun K => hx (by rw [← p1, ← K]; exact hB)) gh
  have same : ∀ j, Conn (cutAt pos {pos g} π) h j ↔ Conn ρ h j := fun j => by
    constructor
    · intro H
      refine H.mem_of_closed (D := {j | Conn ρ h j}) (fun j hj => Conn.trans hj (Conn.opp j)) (fun j hj => ?_) (Conn.refl h)
      by_cases hv : pos j = pos g
      · rw [cutAt_of_mem (by simpa using hv)]; exact hj
      · have : pos j ∉ B := fun hB => hv (by rw [only j hj hB])
        rw [cutAt_of_not (by simpa using hv), ← cN j this]
        exact Conn.trans hj (Conn.pi j)
    · intro H
      refine H.mem_of_closed (D := {j | Conn (cutAt pos {pos g} π) h j}) (fun j hj => Conn.trans hj (Conn.opp j)) (fun j hj => ?_) (Conn.refl h)
      by_cases hB : pos j ∈ B
      · rw [cB j hB]; exact hj
      · have : pos j ≠ pos g := fun K => hB (by rw [K]; exact g2)
        have e : ρ j = cutAt pos {pos g} π j := by rw [cN j hB, cutAt_of_not (by simpa using this)]
        rw [e]; exact Conn.trans hj (Conn.pi j)
  have h2 : cutAt pos {pos g} π h = h := by rw [cutAt_of_not (by simpa [p1] using fun K : x = pos g => hx (K ▸ g2)), p2]
  refine ⟨pos g, g2, ⟨h, g, p1, p2, rfl, ((same g).2 g1).of_cut⟩, ?_⟩
  ext v
  rw [mem_inter, mem_singleton, mem_walkRange]
  constructor
  · rintro ⟨⟨h', j, q1, q2, q3, q4⟩, hv⟩
    have q2' : π h' = h' := by rwa [cutAt_of_not (by simpa [q1] using fun K : x = pos g => hx (K ▸ g2))] at q2
    obtain rfl := hu h h' p1 q1 p2 q2'
    rw [← q3, only j ((same j).1 q4) (by rwa [q3])]
  · rintro rfl
    exact ⟨⟨h, g, p1, h2, rfl, (same g).2 g1⟩, g2⟩

lemma free_start {E : Type*} [Fintype E] {pos : Half E → V} {x y : V} (hxy : x ≠ y) {c : (E → Bool) × (Half E → Half E)} (hc : c ∈ cfg pos ∅ (pt x - pt y)) :
    ∀ h g, pos h = x → pos g = x → c.2 h = h → c.2 g = g → g = h := by
  obtain ⟨hπ, hs⟩ := mem_cfg.1 hc
  obtain ⟨k, -, -, -, q⟩ := free_one hπ (v := x) (by simp) (Or.inl (by rw [hs]; simp [pt, hxy]))
  intro h g h1 g1 h2 g2
  rw [q g g1 g2, q h h1 h2]

/-- `Q_v(x,z)`: the probability that two independent walks `x → v` and `z → v`, each stopped at its first visit of `v`, have no common vertex except `v`;
it is `1` for `v = x` and for `v = z`. -/
def onlyAt (src tgt : E₀ → V) (b : E₀ → ℝ) (x z v : V) : ℝ :=
  if v = x ∨ v = z then 1 else ∑ A : Finset V, ∑ B : Finset V, if A ∩ B = {v} then firstLaw src tgt b x v A * firstLaw src tgt b z v B else 0

lemma prob_visit_le (hb : ∀ e, 0 ≤ b e) {x y v : V} (hxy : x ≠ y) (hx : x ≠ v) :
    corr src tgt b (pt x - pt y) * prob src tgt b ∅ (pt x - pt y) (fun _ pos π => Meets pos π x v) ≤ corr src tgt b (pt x - pt v) * corr src tgt b (pt v - pt y) := by
  by_cases hy : v = y
  · subst hy
    rw [sub_self, corr_zero hb, mul_one]
    exact mul_le_of_le_one_right (corr_nonneg hb _) (prob_mem hb _ _ _).2
  · rw [walk_visits hb hxy hx (Ne.symm hy)]; exact V_le hb hxy hx (Ne.symm hy)

/-- The probabilities of different ranges add up to at most one. -/
lemma rangeLaw_le_one (hb : ∀ e, 0 ≤ b e) (x y : V) (S : Finset (Finset V)) : ∑ A ∈ S, rangeLaw src tgt b x y A ≤ 1 := by
  have := sum_prob_le (src := src) (tgt := tgt) (b := b) hb S ({()} : Finset Unit) (U := ∅) (s := pt x - pt y) (fun A _ pos π => walkRange pos π x = A)
    (fun _ _ _ _ => True) fun n f c _ => by
      simp only [filter_true, card_singleton]
      exact one_filter fun A _ B _ h1 h2 => h1.symm.trans h2
  refine this.trans ?_
  rw [sum_singleton]; exact (prob_mem hb _ _ _).2

/-- The first walk meets `B` for the first time in some vertex `v`. -/
lemma meets_first (hb : ∀ e, 0 ≤ b e) {x y : V} (hxy : x ≠ y) {B : Finset V} (hB : x ∉ B) :
    ∑ A with ¬Disjoint A B, rangeLaw src tgt b x y A ≤ ∑ v ∈ B, ∑ A with A ∩ B = {v}, firstPart src tgt b x y v A := by
  have := sum_prob_le (src := src) (tgt := tgt) (b := b) hb (univ.filter fun A : Finset V => ¬Disjoint A B) (B.sigma fun v => univ.filter fun A : Finset V => A ∩ B = {v})
    (U := ∅) (s := pt x - pt y) (fun A _ pos π => walkRange pos π x = A) (fun j _ pos π => Meets pos π x j.1 ∧ walkRange pos (cutAt pos {j.1} π) x = j.2) fun n f c hc => by
      by_cases h : ¬Disjoint (walkRange (posOf src tgt f) c.2 x) B
      · obtain ⟨v, v1, v2, v3⟩ := first_vertex (mem_cfg.1 hc).1.toPairing hB h (free_start hxy hc)
        refine (one_filter fun A _ B _ h1 h2 => h1.symm.trans h2).trans (card_pos.2 ⟨⟨v, walkRange (posOf src tgt f) (cutAt (posOf src tgt f) {v} c.2) x⟩, ?_⟩)
        exact to_filter ⟨mem_sigma.2 ⟨v1, to_filter ⟨mem_univ _, v3⟩⟩, v2, rfl⟩
      · rw [no_filter fun A hA K => h (by rw [K]; exact (of_filter hA).2)]; exact Nat.zero_le _
  rw [sum_sigma] at this
  exact this

/-- The part of the second walk up to `v` is a part of it. -/
lemma second_first (hb : ∀ e, 0 ≤ b e) {z t v : V} (hz : z ≠ v) (A : Finset V) :
    ∑ B with A ∩ B = {v}, rangeLaw src tgt b z t B ≤ ∑ B with A ∩ B = {v}, firstPart src tgt b z t v B := by
  refine sum_prob_le (src := src) (tgt := tgt) (b := b) hb _ _ (U := ∅) (s := pt z - pt t) (fun B _ pos π => walkRange pos π z = B)
    (fun B _ pos π => Meets pos π z v ∧ walkRange pos (cutAt pos {v} π) z = B) fun n f c hc => ?_
  by_cases h : A ∩ walkRange (posOf src tgt f) c.2 z = {v}
  · have hv : v ∈ A ∩ walkRange (posOf src tgt f) c.2 z := by rw [h]; exact mem_singleton_self v
    obtain ⟨vA, vB⟩ := mem_inter.1 hv
    have m := mem_walkRange.1 vB
    refine (one_filter fun A _ B _ h1 h2 => h1.symm.trans h2).trans
      (card_pos.2 ⟨walkRange (posOf src tgt f) (cutAt (posOf src tgt f) {v} c.2) z, to_filter ⟨to_filter ⟨mem_univ _, ?_⟩, m, rfl⟩⟩)
    refine Subset.antisymm (fun w hw => ?_) (singleton_subset_iff.2 (mem_inter.2 ⟨vA, mem_walkRange.2 ((meets_cut hz).2 m)⟩))
    obtain ⟨w1, w2⟩ := mem_inter.1 hw
    rw [← h]
    refine mem_inter.2 ⟨w1, ?_⟩
    by_cases hwv : w = v
    · rw [hwv]; exact vB
    · obtain ⟨h1, g, p1, p2, p3, p4⟩ := mem_walkRange.1 w2
      exact mem_walkRange.2 ⟨h1, g, p1, by rwa [cutAt_of_not (by simpa [p1] using hz)] at p2, p3, p4.of_cut⟩
  · rw [no_filter fun B hB K => h (by rw [K]; exact (of_filter hB).2)]; exact Nat.zero_le _

lemma firstPart_sum (hb : ∀ e, 0 ≤ b e) (x y v : V) :
    ∑ A, firstPart src tgt b x y v A ≤ prob src tgt b ∅ (pt x - pt y) fun _ pos π => Meets pos π x v := by
  have := sum_prob_le (src := src) (tgt := tgt) (b := b) hb (univ : Finset (Finset V)) ({()} : Finset Unit) (U := ∅) (s := pt x - pt y)
    (fun A _ pos π => Meets pos π x v ∧ walkRange pos (cutAt pos {v} π) x = A) (fun _ _ pos π => Meets pos π x v) fun n f c _ => by
      by_cases h : Meets (posOf src tgt f) c.2 x v
      · simp only [h, true_and, filter_true, card_singleton]
        exact one_filter fun A _ B _ h1 h2 => h1.symm.trans h2
      · simp [h]
  rwa [sum_singleton] at this

/-- The two walks meet: the first vertex of the first walk on the second one. -/
lemma meet_le (hb : ∀ e, 0 ≤ b e) {x y z t : V} (hxy : x ≠ y) :
    meet src tgt b x y z t ≤ ∑ B with x ∈ B, rangeLaw src tgt b z t B
      + ∑ v ∈ univ.erase x, ∑ A, firstPart src tgt b x y v A * ∑ B with A ∩ B = {v}, rangeLaw src tgt b z t B := by
  have r0 : ∀ A, 0 ≤ rangeLaw src tgt b x y A := fun A => rangeLaw_nonneg hb _ _ _
  have r0' : ∀ A, 0 ≤ rangeLaw src tgt b z t A := fun A => rangeLaw_nonneg hb _ _ _
  have F0 : ∀ v A, 0 ≤ firstPart src tgt b x y v A := fun v A => firstPart_nonneg hb _ _ _ _
  have e1 : meet src tgt b x y z t = ∑ B, (∑ A with ¬Disjoint A B, rangeLaw src tgt b x y A) * rangeLaw src tgt b z t B := by
    rw [meet, sum_comm]
    refine sum_congr rfl fun B _ => ?_
    rw [sum_filter, sum_mul]
    exact sum_congr rfl fun A _ => by by_cases h : Disjoint A B <;> simp [h]
  have e2 : ∀ v, ∑ A, firstPart src tgt b x y v A * ∑ B with A ∩ B = {v}, rangeLaw src tgt b z t B
      = ∑ B, (∑ A with A ∩ B = {v}, firstPart src tgt b x y v A) * rangeLaw src tgt b z t B := fun v => by
    simp only [sum_filter, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun B _ => sum_congr rfl fun A _ => by by_cases h : A ∩ B = {v} <;> simp [h]
  rw [e1, sum_congr rfl fun v _ => e2 v, sum_comm, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun B _ => ?_
  rw [← sum_mul]
  by_cases hB : x ∈ B
  · simp only [hB, ite_true]
    have h1 := mul_le_mul_of_nonneg_right (rangeLaw_le_one (src := src) (tgt := tgt) hb x y (univ.filter fun A => ¬Disjoint A B)) (r0' B)
    have h2 : 0 ≤ (∑ v ∈ univ.erase x, ∑ A with A ∩ B = {v}, firstPart src tgt b x y v A) * rangeLaw src tgt b z t B :=
      mul_nonneg (sum_nonneg fun v _ => sum_nonneg fun A _ => F0 v A) (r0' B)
    linarith
  · simp only [hB, ite_false, zero_add]
    refine mul_le_mul_of_nonneg_right ((meets_first hb hxy hB).trans ?_) (r0' B)
    exact sum_le_sum_of_subset_of_nonneg (fun v hv => mem_erase.2 ⟨fun K => hB (K ▸ hv), mem_univ _⟩) fun v _ _ => sum_nonneg fun A _ => F0 v A

/-- **First common vertex** (Lemma 3.8). `G(x,y) G(z,t) P(the two walks meet) ≤ ∑_v G(x,v) G(v,y) G(z,v) G(v,t) Q_v(x,z)`. -/
theorem first_common_vertex (hb : ∀ e, 0 ≤ b e) {x y z t : V} (hxy : x ≠ y) (hzt : z ≠ t) :
    corr src tgt b (pt x - pt y) * corr src tgt b (pt z - pt t) * meet src tgt b x y z t
      ≤ ∑ v, corr src tgt b (pt x - pt v) * corr src tgt b (pt v - pt y) * (corr src tgt b (pt z - pt v) * corr src tgt b (pt v - pt t)) * onlyAt src tgt b x z v := by
  have G0 : ∀ u v : V, 0 ≤ corr src tgt b (pt u - pt v) := fun u v => corr_nonneg hb _
  have F0 : ∀ v A, 0 ≤ firstPart src tgt b x y v A := fun v A => firstPart_nonneg hb _ _ _ _
  have g1 : ∀ u : V, corr src tgt b (pt u - pt u) = 1 := fun u => by rw [sub_self, corr_zero hb]
  refine (mul_le_mul_of_nonneg_left (meet_le (src := src) (tgt := tgt) (z := z) (t := t) hb hxy) (mul_nonneg (G0 x y) (G0 z t))).trans ?_
  rw [mul_add, ← add_sum_erase univ _ (mem_univ x), mul_sum (univ.erase x)]
  refine add_le_add ?_ (sum_le_sum fun v hv => ?_)
  · have o : onlyAt src tgt b x z x = 1 := by simp [onlyAt]
    rw [o, mul_one, g1, one_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (G0 x y)
    by_cases hzx : z = x
    · subst hzx
      rw [g1, one_mul]
      exact mul_le_of_le_one_right (G0 _ _) (rangeLaw_le_one hb _ _ _)
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ (G0 z t)) (prob_visit_le hb hzt hzx)
      have := sum_prob_le (src := src) (tgt := tgt) (b := b) hb (univ.filter fun B : Finset V => x ∈ B) ({()} : Finset Unit) (U := ∅) (s := pt z - pt t)
        (fun B _ pos π => walkRange pos π z = B) (fun _ _ pos π => Meets pos π z x) fun n f c _ => by
          by_cases h : Meets (posOf src tgt f) c.2 z x
          · simp only [h, filter_true, card_singleton]
            exact one_filter fun A _ B _ h1 h2 => h1.symm.trans h2
          · rw [no_filter fun B hB K => h (mem_walkRange.1 (by rw [K]; exact (of_filter hB).2))]; exact Nat.zero_le _
      rwa [sum_singleton] at this
  · have hvx : v ≠ x := ne_of_mem_erase hv
    by_cases hvz : v = z
    · subst hvz
      have o : onlyAt src tgt b x v v = 1 := by simp [onlyAt]
      rw [o, mul_one, g1, one_mul]
      have h1 : ∑ A, firstPart src tgt b x y v A * ∑ B with A ∩ B = {v}, rangeLaw src tgt b v t B ≤ ∑ A, firstPart src tgt b x y v A :=
        sum_le_sum fun A _ => mul_le_of_le_one_right (F0 v A) (rangeLaw_le_one hb _ _ _)
      calc _ ≤ corr src tgt b (pt x - pt y) * corr src tgt b (pt v - pt t) * prob src tgt b ∅ (pt x - pt y) (fun _ pos π => Meets pos π x v) :=
            mul_le_mul_of_nonneg_left (h1.trans (firstPart_sum hb x y v)) (mul_nonneg (G0 _ _) (G0 _ _))
        _ = corr src tgt b (pt x - pt y) * prob src tgt b ∅ (pt x - pt y) (fun _ pos π => Meets pos π x v) * corr src tgt b (pt v - pt t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (prob_visit_le hb hxy hvx.symm) (G0 _ _)
    · have o : onlyAt src tgt b x z v = ∑ A : Finset V, ∑ B : Finset V, if A ∩ B = {v} then firstLaw src tgt b x v A * firstLaw src tgt b z v B else 0 := by
        rw [onlyAt, ite_eq_right (by simp [hvx, hvz])]
      rw [o, mul_sum, mul_sum]
      refine sum_le_sum fun A _ => ?_
      have h1 := mul_le_mul_of_nonneg_left (second_first (src := src) (tgt := tgt) (t := t) hb (Ne.symm hvz) A) (F0 v A)
      refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg (G0 x y) (G0 z t))).trans ?_
      rw [sum_filter, mul_sum, mul_sum, mul_sum]
      refine sum_le_sum fun B _ => ?_
      by_cases h : A ∩ B = {v}
      swap
      · simp [h]
      simp only [h, ite_true]
      have c1 := cut_at_first (src := src) (tgt := tgt) hb hxy hvx.symm A
      have c2 := cut_at_first (src := src) (tgt := tgt) hb hzt (Ne.symm hvz) B
      calc _ = (corr src tgt b (pt x - pt y) * firstPart src tgt b x y v A) * (corr src tgt b (pt z - pt t) * firstPart src tgt b z t v B) := by ring
        _ ≤ (corr src tgt b (pt x - pt v) * firstLaw src tgt b x v A * corr src tgt b (pt v - pt y))
            * (corr src tgt b (pt z - pt v) * firstLaw src tgt b z v B * corr src tgt b (pt v - pt t)) :=
          mul_le_mul c1 c2 (mul_nonneg (G0 _ _) (firstPart_nonneg hb _ _ _ _)) (mul_nonneg (mul_nonneg (G0 _ _) (firstLaw_nonneg hb _ _ _)) (G0 _ _))
        _ = _ := by ring

end

end RotatorCurrents
