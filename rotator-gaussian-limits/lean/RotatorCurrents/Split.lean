/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Wick

/-! # A walk and the rest of the current

The strand that starts at `x` takes away a set of edges. On these edges it is a walk: a matched orientation with one strand only. The rest is a matched
orientation of the other edges, with the divergence that is left. This is a bijection. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped Classical Nat

namespace RotatorCurrents

noncomputable section

/-! ## Renaming and restricting the edges -/

section lift
variable {V ι κ : Type*} {j : ι → κ} {pos : Half κ → V} {U : Set V} {a : κ → Bool} {π : Half κ → Half κ} {π' : Half ι → Half ι} {h g : Half ι}

/-- The half-edge `h` under a map of the edges. -/
def lift (j : ι → κ) (h : Half ι) : Half κ := (j h.1, h.2)

lemma lift_inj (hj : Function.Injective j) : Function.Injective (lift j) := fun h g H => by
  have h1 : j h.1 = j g.1 := congrArg Prod.fst H
  have h2 : (lift j h).2 = (lift j g).2 := by rw [H]
  exact Prod.ext (hj h1) h2

/-- `π'` is `π` on the edges in the range of `j`. -/
def Under (j : ι → κ) (π' : Half ι → Half ι) (π : Half κ → Half κ) : Prop := ∀ h, lift j (π' h) = π (lift j h)

lemma Conn.up (S : Under j π' π) (H : Conn π' h g) : Conn π (lift j h) (lift j g) := by
  induction H with
  | refl => exact Conn.refl _
  | tail _ hs ih =>
    rcases hs with rfl | rfl
    · exact ih.trans (Conn.opp _)
    · rw [S]; exact ih.trans (Conn.pi _)

lemma Conn.down (S : Under j π' π) {k : Half κ} (H : Conn π (lift j h) k) : ∃ k', lift j k' = k ∧ Conn π' h k' := by
  induction H with
  | refl => exact ⟨h, rfl, Conn.refl h⟩
  | tail _ hs ih =>
    obtain ⟨k', rfl, hk⟩ := ih
    rcases hs with rfl | rfl
    · exact ⟨RotatorCurrents.opp k', rfl, hk.trans (Conn.opp _)⟩
    · exact ⟨π' k', S k', hk.trans (Conn.pi _)⟩

lemma Under.fix (S : Under j π' π) (hj : Function.Injective j) : π (lift j h) = lift j h ↔ π' h = h := by
  rw [← S]; exact (lift_inj hj).eq_iff

/-- The restriction of a pairing is a pairing. -/
lemma Pairing.pull (hj : Function.Injective j) (S : Under j π' π) (hπ : Pairing pos a π) : Pairing (pos ∘ lift j) (a ∘ j) π' where
  invol h := lift_inj hj (by rw [S, S, hπ.invol])
  same h := by change pos (lift j (π' h)) = pos (lift j h); rw [S, hπ.same]
  sign h hh := by
    have := hπ.sign (lift j h) (fun H => hh ((S.fix hj).1 H))
    rw [← S] at this; exact this

/-- The restriction of a matching is a matching. -/
lemma Matching.pull (hj : Function.Injective j) (S : Under j π' π) (hπ : Matching pos U a π) : Matching (pos ∘ lift j) U (a ∘ j) π' where
  invol h := lift_inj hj (by rw [S, S, hπ.invol])
  same h := by change pos (lift j (π' h)) = pos (lift j h); rw [S, hπ.same]
  sign h hh := by
    have := hπ.sign (lift j h) (fun H => hh ((S.fix hj).1 H))
    rw [← S] at this; exact this
  cut h hh := (S.fix hj).1 (hπ.cut _ hh)
  maximal h g h1 h2 h3 h4 := hπ.maximal (lift j h) (lift j g) h1 h2 ((S.fix hj).2 h3) ((S.fix hj).2 h4)

end lift

section
variable {V E : Type*} [Fintype E] {pos : Half E → V} {U : Set V} {a : E → Bool} {π : Half E → Half E} {s : V → ℤ} {x y : V}

lemma sum_halves {M : Type*} [AddCommMonoid M] (p : E → Prop) (F : Half E → M) :
    ∑ h, F h = ∑ h : Half {e // p e}, F (lift Subtype.val h) + ∑ h : Half {e // ¬p e}, F (lift Subtype.val h) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact (Fintype.sum_subtype_add_sum_subtype p fun e => ∑ b, F (e, b)).symm

lemma div_split (p : E → Prop) (a : E → Bool) : div pos a
    = div (pos ∘ lift (Subtype.val : {e // p e} → E)) (a ∘ Subtype.val) + div (pos ∘ lift (Subtype.val : {e // ¬p e} → E)) (a ∘ Subtype.val) := by
  funext v
  simp only [div, sum_filter, Pi.add_apply]
  rw [sum_halves p]; rfl

lemma deg_split (p : E → Prop) (v : V) :
    deg pos v = deg (pos ∘ lift (Subtype.val : {e // p e} → E)) v + deg (pos ∘ lift (Subtype.val : {e // ¬p e} → E)) v := by
  simp only [deg, card_filter]
  rw [sum_halves p]; rfl

/-! ## Walks -/

/-- All half-edges lie on the strand from `x`. -/
def IsWalk (pos : Half E → V) (π : Half E → Half E) (x : V) : Prop := ∃ h, pos h = x ∧ π h = h ∧ ∀ g, Conn π h g

/-- Matched orientations that consist of one walk from `x` to `y`; with the vertices of `U` left unmatched the walk visits them at its end only. -/
def walks (pos : Half E → V) (U : Set V) (x y : V) : Finset ((E → Bool) × (Half E → Half E)) := (cfg pos U (pt x - pt y)).filter fun c => IsWalk pos c.2 x

/-- The edges of the strand from `x`. -/
def trace (pos : Half E → V) (π : Half E → Half E) (x : V) : Finset E := univ.filter fun e => (e, true) ∈ strands pos π x

lemma walk_div (hπ : Pairing pos a π) {h g : Half E} (h0 : π h = h) (hg : π g = g) (n : g ≠ h) (H : ∀ k, Conn π h k) :
    div pos a = sg a h • pt (pos h) - sg a h • pt (pos g) := by
  obtain ⟨g', g1, g2, g3, g4⟩ := exists_end hπ h0
  obtain rfl : g' = g := Conn.end_unique hπ.invol h0 g1 hg g2 (H g) g3 n
  funext v
  rw [div_eq_free hπ]
  have : univ.filter (fun k => pos k = v ∧ π k = k) = ({h, g'} : Finset (Half E)).filter fun k => pos k = v := by
    ext k; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rw [← cls_free hπ.invol h0 hg (H g') n]
    exact ⟨fun ⟨k1, k2⟩ => ⟨⟨H k, k2⟩, k1⟩, fun ⟨⟨_, k2⟩, k1⟩ => ⟨k1, k2⟩⟩
  rw [this, sum_filter, sum_pair n.symm, sg_not g4]
  simp only [Pi.sub_apply, Pi.smul_apply, pt, smul_eq_mul, eq_comm (a := v)]
  split_ifs <;> ring

/-! ## The bijection -/

/-- The matching on the edges with the property `p`. -/
def res (p : E → Prop) (π : Half E → Half E) : Half {e // p e} → Half {e // p e} := fun h =>
  if H : p (π (lift Subtype.val h)).1 then (⟨(π (lift Subtype.val h)).1, H⟩, (π (lift Subtype.val h)).2) else h

/-- The matching that is `π₁` on the edges with the property `p` and `π₂` on the others. -/
def join (p : E → Prop) (π₁ : Half {e // p e} → Half {e // p e}) (π₂ : Half {e // ¬p e} → Half {e // ¬p e}) : Half E → Half E := fun h =>
  if H : p h.1 then lift Subtype.val (π₁ (⟨h.1, H⟩, h.2)) else lift Subtype.val (π₂ (⟨h.1, H⟩, h.2))

/-- The orientation that is `a₁` on the edges with the property `p` and `a₂` on the others. -/
def joinA (p : E → Prop) (a₁ : {e // p e} → Bool) (a₂ : {e // ¬p e} → Bool) : E → Bool := fun e => if H : p e then a₁ ⟨e, H⟩ else a₂ ⟨e, H⟩

lemma under_res {p : E → Prop} (K : ∀ h, p h.1 → p (π h).1) : Under Subtype.val (res p π) π := fun h => by
  have H := K (lift Subtype.val h) h.1.2
  rw [res, dite_eq_left H]; rfl

lemma under_join_left (p : E → Prop) (π₁ : Half {e // p e} → Half {e // p e}) (π₂ : Half {e // ¬p e} → Half {e // ¬p e}) :
    Under Subtype.val π₁ (join p π₁ π₂) := fun h => by
  have H : p (lift Subtype.val h).1 := h.1.2
  rw [join, dite_eq_left H]; rfl

lemma under_join_right (p : E → Prop) (π₁ : Half {e // p e} → Half {e // p e}) (π₂ : Half {e // ¬p e} → Half {e // ¬p e}) :
    Under Subtype.val π₂ (join p π₁ π₂) := fun h => by
  have H : ¬p (lift Subtype.val h).1 := h.1.2
  rw [join, dite_eq_right H]; rfl

/-- Every half-edge comes from one of the two parts. -/
lemma parts (p : E → Prop) (h : Half E) : (∃ h' : Half {e // p e}, lift Subtype.val h' = h) ∨ ∃ h' : Half {e // ¬p e}, lift Subtype.val h' = h := by
  by_cases H : p h.1
  · exact Or.inl ⟨(⟨h.1, H⟩, h.2), rfl⟩
  · exact Or.inr ⟨(⟨h.1, H⟩, h.2), rfl⟩

lemma mem_cls_edge {h k : Half E} : (k.1, true) ∈ cls π h ↔ k ∈ cls π h := by
  rcases k with ⟨e, b⟩
  cases b
  · exact ⟨fun H => by simpa [opp] using (closed_cls (π := π) h).1 _ H, fun H => by simpa [opp] using (closed_cls (π := π) h).1 _ H⟩
  · rfl

/-- The walk and the rest are matched orientations. -/
lemma split_mem (p : E → Prop) (hx : x ∉ U) (sx : s x = 1) (hy : y ∈ U ∨ s y = -1)
    (hc : (a, π) ∈ (cfg pos U s).filter fun c => EndsAt pos c.2 x y ∧ ∀ e, p e ↔ e ∈ trace pos c.2 x) :
    (a ∘ Subtype.val, res p π) ∈ walks (pos ∘ lift (Subtype.val : {e // p e} → E)) U x y ∧
      (a ∘ Subtype.val, res (fun e => ¬p e) π) ∈ cfg (pos ∘ lift (Subtype.val : {e // ¬p e} → E)) U (s - pt x + pt y) := by
  have inj : ∀ q : E → Prop, Function.Injective (Subtype.val : {e // q e} → E) := fun q => Subtype.val_injective
  obtain ⟨hc1, ⟨h, g, p1, p2, p3, p4, p5, p6⟩, hp⟩ := mem_filter.1 hc
  obtain ⟨hπ, hs⟩ := mem_cfg.1 hc1
  simp only at p1 p2 p3 p4 p5 p6 hp hπ hs
  obtain ⟨h', q1, q2, q3, q4⟩ := free_one hπ (v := x) hx (Or.inl (by rw [hs, sx]))
  obtain rfl := q4 h p1 p2
  have st : ∀ k : Half E, p k.1 ↔ Conn π h k := fun k => by
    rw [hp, trace, mem_filter, strands_eq p1 p2 q4, mem_cls_edge, mem_cls]; simp
  have k1 : ∀ k : Half E, p k.1 → p (π k).1 := fun k hk => (st _).2 (((st _).1 hk).trans (Conn.pi k))
  have k2 : ∀ k : Half E, ¬p k.1 → ¬p (π k).1 := fun k hk K => hk (by have := k1 _ K; rwa [hπ.invol] at this)
  have S1 := under_res k1
  have S2 := under_res (p := fun e => ¬p e) k2
  have M1 := hπ.pull (inj p) S1
  have M2 := hπ.pull (inj fun e => ¬p e) S2
  obtain ⟨h1, e1, -⟩ := Conn.down (h := (⟨h.1, (st h).2 (Conn.refl h)⟩, h.2)) S1 (k := h) (Conn.refl h)
  obtain ⟨g1, e2, -⟩ := Conn.down (h := (⟨g.1, (st g).2 p6⟩, g.2)) S1 (k := g) (Conn.refl g)
  have f1 : res p π h1 = h1 := (S1.fix (inj p)).1 (by rw [e1, p2])
  have f2 : res p π g1 = g1 := (S1.fix (inj p)).1 (by rw [e2, p4])
  have w : ∀ k, Conn (res p π) h1 k := fun k => by
    have := (st (lift Subtype.val k)).1 k.1.2
    rw [← e1] at this
    obtain ⟨k', e3, e4⟩ := Conn.down S1 this
    rwa [lift_inj (inj p) e3] at e4
  have d1 := walk_div M1.toPairing f1 f2 (fun K => p5 (by rw [← e1, ← e2, K])) w
  have o1 : sg (a ∘ Subtype.val) h1 = 1 := by
    have : sg (a ∘ Subtype.val) h1 = sg a (lift Subtype.val h1) := rfl
    rw [this, e1, q3, hs, sx]
  have r1 : (pos ∘ lift Subtype.val) h1 = x := by rw [Function.comp_apply, e1, p1]
  have r2 : (pos ∘ lift Subtype.val) g1 = y := by rw [Function.comp_apply, e2, p3]
  rw [o1, r1, r2, one_smul, one_smul] at d1
  refine ⟨mem_filter.2 ⟨mem_cfg.2 ⟨M1, d1⟩, h1, r1, f1, w⟩, mem_cfg.2 ⟨M2, ?_⟩⟩
  have := div_split (pos := pos) p a
  rw [d1, hs] at this
  simp only
  rw [this]; abel

/-- **One walk and the rest**, for one multigraph and one set `p` of edges. -/
theorem card_split (p : E → Prop) (hx : x ∉ U) (sx : s x = 1) (hy : y ∈ U ∨ s y = -1) :
    ((cfg pos U s).filter fun c => EndsAt pos c.2 x y ∧ ∀ e, p e ↔ e ∈ trace pos c.2 x).card
      = (walks (pos ∘ lift (Subtype.val : {e // p e} → E)) U x y).card
        * (cfg (pos ∘ lift (Subtype.val : {e // ¬p e} → E)) U (s - pt x + pt y)).card := by
  have hxy : x ≠ y := by
    rintro rfl
    rcases hy with h | h
    · exact hx h
    · rw [sx] at h; norm_num at h
  have inj : ∀ q : E → Prop, Function.Injective (Subtype.val : {e // q e} → E) := fun q => Subtype.val_injective
  have rest_x : (s - pt x + pt y) x = 0 := by simp [pt, hxy, sx]
  have rest_y : y ∉ U → (s - pt x + pt y) y = 0 := fun h => by simp [pt, hxy.symm, hy.resolve_left h]
  rw [← card_product]
  refine card_nbij' (fun c => ((c.1 ∘ Subtype.val, res p c.2), (c.1 ∘ Subtype.val, res (fun e => ¬p e) c.2)))
    (fun q => (joinA p q.1.1 q.2.1, join p q.1.2 q.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, π⟩ hc
    exact mem_coe.2 (mem_product.2 (split_mem p hx sx hy (mem_coe.1 hc)))
  · rintro ⟨⟨a₁, π₁⟩, ⟨a₂, π₂⟩⟩ hq
    obtain ⟨hq1, hq2⟩ := mem_product.1 (mem_coe.1 hq)
    obtain ⟨hq1, h1, r1, f1, w⟩ := mem_filter.1 hq1
    obtain ⟨M1, d1⟩ := mem_cfg.1 hq1
    obtain ⟨M2, d2⟩ := mem_cfg.1 hq2
    simp only at r1 f1 w M1 d1 M2 d2
    have S1 := under_join_left p π₁ π₂
    have S2 := under_join_right p π₁ π₂
    have A1 : joinA p a₁ a₂ ∘ Subtype.val = a₁ := funext fun e => by simp [joinA, e.2]
    have A2 : joinA p a₁ a₂ ∘ Subtype.val = a₂ := funext fun e => by simp [joinA, e.2]
    have O1 : ∀ k, out (joinA p a₁ a₂) (lift Subtype.val k) = out a₁ k := fun k => by
      have : out (joinA p a₁ a₂) (lift Subtype.val k) = out (joinA p a₁ a₂ ∘ Subtype.val) k := rfl
      rw [this, A1]
    have O2 : ∀ k, out (joinA p a₁ a₂) (lift Subtype.val k) = out a₂ k := fun k => by
      have : out (joinA p a₁ a₂) (lift Subtype.val k) = out (joinA p a₁ a₂ ∘ Subtype.val) k := rfl
      rw [this, A2]
    have x2 : ∀ k, (pos ∘ lift Subtype.val) k = x → π₂ k ≠ k := fun k hk => free_none M2 hx (by rw [d2, rest_x]) hk
    have xy : ∀ k k', pos (lift Subtype.val k) ∉ U → pos (lift Subtype.val k') = pos (lift Subtype.val k) → π₁ k = k → π₂ k' ≠ k' := fun k k' hU hp hk => by
      by_cases c1 : pos (lift Subtype.val k) = x
      · exact x2 k' (hp.trans c1)
      by_cases c2 : pos (lift Subtype.val k) = y
      · exact free_none M2 (c2 ▸ hU) (by rw [d2, rest_y (c2 ▸ hU)]) (hp.trans c2)
      · exact absurd hk (free_none M1 (v := pos (lift Subtype.val k)) hU (by rw [d1]; simp [pt, c1, c2]) rfl)
    have M : Matching pos U (joinA p a₁ a₂) (join p π₁ π₂) :=
      { invol := fun h => by
          rcases parts p h with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · rw [← S1, ← S1, M1.invol]
          · rw [← S2, ← S2, M2.invol]
        same := fun h => by
          rcases parts p h with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · rw [← S1]; exact M1.same k
          · rw [← S2]; exact M2.same k
        sign := fun h hh => by
          rcases parts p h with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · rw [← S1, O1, O1]; exact M1.sign k fun K => hh ((S1.fix (inj p)).2 K)
          · rw [← S2, O2, O2]; exact M2.sign k fun K => hh ((S2.fix (inj _)).2 K)
        cut := fun h hh => by
          rcases parts p h with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact (S1.fix (inj p)).2 (M1.cut k hh)
          · exact (S2.fix (inj _)).2 (M2.cut k hh)
        maximal := fun h g hU hp h0 hg => by
          rcases parts p h with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rcases parts p g with ⟨k', rfl⟩ | ⟨k', rfl⟩
          · rw [O1, O1]; exact M1.maximal k k' hU hp ((S1.fix (inj p)).1 h0) ((S1.fix (inj p)).1 hg)
          · exact absurd ((S2.fix (inj _)).1 hg) (xy k k' hU hp ((S1.fix (inj p)).1 h0))
          · exact absurd ((S2.fix (inj _)).1 h0) (xy k' k (hp ▸ hU) hp.symm ((S1.fix (inj p)).1 hg))
          · rw [O2, O2]; exact M2.maximal k k' hU hp ((S2.fix (inj _)).1 h0) ((S2.fix (inj _)).1 hg) }
    have D : div pos (joinA p a₁ a₂) = s := by
      rw [div_split p, A1, A2, d1, d2]; abel
    obtain ⟨g1, f2, -, ne, -⟩ := exists_end M1.toPairing f1
    have d3 := walk_div M1.toPairing f1 f2 ne w
    rw [d1, r1] at d3
    have py : pos (lift Subtype.val g1) = y := by
      by_contra K
      have c1 := congrFun d3 y
      have c2 := congrFun d3 x
      have K' : (pos ∘ lift Subtype.val) g1 ≠ y := K
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pt_self, pt_ne hxy.symm, pt_ne hxy, pt_ne K'.symm] at c1 c2
      simp at c1
    refine mem_coe.2 (mem_filter.2 ⟨mem_cfg.2 ⟨M, D⟩, ⟨lift Subtype.val h1, lift Subtype.val g1, r1, (S1.fix (inj p)).2 f1, py, (S1.fix (inj p)).2 f2,
      fun K => ne (lift_inj (inj p) K), (w g1).up S1⟩, fun e => ?_⟩)
    rw [trace, mem_filter, strands, mem_filter]
    constructor
    · intro he
      exact ⟨mem_univ _, mem_univ _, lift Subtype.val h1, r1, (S1.fix (inj p)).2 f1, (w (⟨e, he⟩, true)).up S1⟩
    · rintro ⟨-, -, k, k1, k2, k3⟩
      rcases parts p k with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · obtain ⟨k', e1, -⟩ := Conn.down S1 k3
        have := k'.1.2
        have e2 : k'.1.1 = e := congrArg Prod.fst e1
        rwa [e2] at this
      · exact absurd ((S2.fix (inj _)).1 k2) (x2 k k1)
  · rintro ⟨a, π⟩ hc
    obtain ⟨hc1, ⟨h, g, p1, p2, p3, p4, p5, p6⟩, hp⟩ := mem_filter.1 (mem_coe.1 hc)
    obtain ⟨hπ, hs⟩ := mem_cfg.1 hc1
    simp only at p1 p2 p3 p4 p5 p6 hp hπ hs
    obtain ⟨h', q1, q2, q3, q4⟩ := free_one hπ (v := x) hx (Or.inl (by rw [hs, sx]))
    obtain rfl := q4 h p1 p2
    have st : ∀ k : Half E, p k.1 ↔ Conn π h k := fun k => by
      rw [hp, trace, mem_filter, strands_eq p1 p2 q4, mem_cls_edge, mem_cls]; simp
    have k1 : ∀ k : Half E, p k.1 → p (π k).1 := fun k hk => (st _).2 (((st _).1 hk).trans (Conn.pi k))
    have k2 : ∀ k : Half E, ¬p k.1 → ¬p (π k).1 := fun k hk K => hk (by have := k1 _ K; rwa [hπ.invol] at this)
    refine Prod.ext (funext fun e => ?_) (funext fun k => ?_)
    · simp only [joinA]; split_ifs <;> rfl
    · simp only [join]
      split_ifs with H
      · exact under_res k1 (⟨k.1, H⟩, k.2)
      · exact under_res (p := fun e => ¬p e) k2 (⟨k.1, H⟩, k.2)
  · rintro ⟨⟨a₁, π₁⟩, ⟨a₂, π₂⟩⟩ hq
    have S1 := under_join_left p π₁ π₂
    have S2 := under_join_right p π₁ π₂
    have k1 : ∀ k : Half E, p k.1 → p (join p π₁ π₂ k).1 := fun k hk => by
      have := S1 (⟨k.1, hk⟩, k.2)
      have e : lift Subtype.val ((⟨k.1, hk⟩, k.2) : Half {e // p e}) = k := rfl
      rw [e] at this; rw [← this]; exact (π₁ _).1.2
    have k2 : ∀ k : Half E, ¬p k.1 → ¬p (join p π₁ π₂ k).1 := fun k hk => by
      have := S2 (⟨k.1, hk⟩, k.2)
      have e : lift Subtype.val ((⟨k.1, hk⟩, k.2) : Half {e // ¬p e}) = k := rfl
      rw [e] at this; rw [← this]; exact (π₂ _).1.2
    refine Prod.ext (Prod.ext (funext fun e => by simp [joinA, e.2]) (funext fun k => lift_inj (inj p) ?_))
      (Prod.ext (funext fun e => by simp [joinA, e.2]) (funext fun k => lift_inj (inj _) ?_))
    · exact (under_res k1 k).trans (S1 k).symm
    · exact (under_res (p := fun e => ¬p e) k2 k).trans (S2 k).symm

end

end

end RotatorCurrents
