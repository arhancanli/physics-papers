/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.NewSides

/-! # The right side only grows (the sentence "new plans lie on the left of the old path" of Section 7), from one statement about nodes

`NewPath.grow`: if no node of the new plan lies on the old right side, the old right side is a part of the new one.  So the field `grow` of `GeoLeft` follows from the field `new`.  `GeoCore`: what is left then; `legalisesG_core`. -/

namespace KagomeFront

open Win

variable {B t : Board} {i σ y : ℕ} {Dead : ℤ × ℤ → Prop}

/-- **field `grow`** -/
theorem NewPath.grow (h : NewPath B t (B.o + i / 3) σ Dead y) (no : ∀ j, y < j → j ≤ t.n → ¬ B.Right (t.Γ.p j)) : ∀ v, B.Right v → t.Right v := by
  rintro v ⟨y', y1, y2, m, W, F⟩
  have R := h.renew
  have ay := h.full.a_lt
  have oy := R.o_ge
  have yn := R.y_lt
  have tn := t.o_lt
  have a0 := B.a_pos
  have lt := F.lt
  have inR : ∀ i, y' < i → i ≤ m → B.Right (W.p i) := fun i i1 i2 =>
    ⟨y', y1, y2, i, W.take i i2, ⟨i1, F.same_p, F.same_D, F.right, rfl, fun k a b => F.off k a (by omega), fun k a => F.low k (by omega), fun k a => F.high k (by omega)⟩⟩
  have off : ∀ i, y' < i → i ≤ m → ∀ j, j ≤ t.n → t.Γ.p j ≠ W.p i := fun i i1 i2 j jn e => by
    rcases Nat.lt_or_ge y j with c | c
    · exact no j c jn (by rw [e]; exact inR i i1 i2)
    · exact F.off i i1 i2 j (by omega) (by rw [← R.p j c]; exact e)
  have lo : ∀ i, i ≤ m → advance t.g (t.Γ.p 0) ≤ advance t.g (W.p i) := fun i hi => by rw [h.g, R.p 0 (Nat.zero_le _)]; exact F.low i hi
  have hi : ∀ i, i ≤ m → advance t.g (W.p i) ≤ advance t.g (t.Γ.p t.n) := fun i hi => by rw [h.g, R.goal]; exact F.high i hi
  have tt : ∀ i, i ≤ t.n → advance t.g (t.Γ.p i) ≤ advance t.g (t.Γ.p t.n) := fun i hi => by
    rcases hi.lt_or_eq with c | c
    · exact (t.target i c).le
    · rw [c]
  have key : ∀ i, y' + 1 ≤ i → i ≤ m → t.Right (W.p i) := by
    intro i i1
    induction i, i1 using Nat.le_induction with
    | base =>
      intro i2
      have st := W.step y' (by omega)
      rw [F.same_p y' le_rfl] at st
      have t1 := W.turn (y' - 1) (by omega)
      rw [show y' - 1 + 1 = y' by omega, F.same_D (y' - 1) (by omega)] at t1
      have rt := F.right
      have o' := off (y' + 1) (by omega) i2
      have l' := lo (y' + 1) i2
      have h' := hi (y' + 1) i2
      rw [st] at o' l' h' ⊢
      rcases Nat.lt_or_ge y y' with c | c
      · obtain ⟨z, z1, z2, q⟩ := h.old_right (k := y') c (by omega)
        exact ⟨z, z1, z2, q.next (by omega) _ o' l' h'⟩
      · refine ⟨y', by rw [R.a]; exact y1, by omega, ?_⟩
        rw [← R.p y' c] at o' l' h' ⊢
        refine OnRight.start t.base tt (by omega) (by omega) ?_ ?_ o' l' h'
        · rw [R.D (y' - 1) (by omega)]; exact t1
        · rcases c.lt_or_eq with c | c
          · rw [R.D y' c]; exact rt
          · have l := h.full.left
            rw [← c] at l; omega
    | succ i i1 ih =>
      intro i2
      obtain ⟨z, z1, z2, q⟩ := ih (by omega)
      have st := W.step i (by omega)
      have o' := off (i + 1) (by omega) i2
      have l' := lo (i + 1) i2
      have h' := hi (i + 1) i2
      rw [st] at o' l' h' ⊢
      exact ⟨z, z1, z2, q.next (by omega) _ o' l' h'⟩
  rw [← F.ends]
  exact key m lt le_rfl

/-- **What is left of `Geo` after `grow`** -/
structure GeoCore (B t : Board) (i : ℕ) : Prop where
  front : ∀ y, RenewAt B t y → y < B.o ∨ y = B.o ∧ B.Γ.D B.o ≠ B.Γ.D (B.o - 1)
  kept : ∀ s ∈ t.chainCut, (B.bare i).Kept (B.stepAt i) s
  ends : ∀ k, B.a ≤ k → k < B.o → B.Γ.D (k + 1) ≠ B.Γ.D k → t.Right (B.Γ.p (k + 1)) → t.Right (B.Γ.p (k + 1) + u (B.Γ.D k))
  whole : t.Γ.D t.o = t.Γ.D (t.o - 1) + 2 → (∀ s ∈ fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∈ B.chainCut ∧ (B.bare i).Kept (B.stepAt i) s) ∨
    ∀ s ∈ fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∉ B.chainCut ∧ ¬ B.Given s ∧ ∀ v ∈ B.steps i, s ≠ Win.stp v.1 v.2
  /-- **the one planar statement**: no node of the new plan lies on the old right side -/
  left : ∀ j, t.o ≤ j → j ≤ t.n → ¬ B.Right (t.Γ.p j)
  /-- every edge and every overshoot of the new plan is allowed (Lemma 6.1) -/
  new : ∀ X d, t.Plans X d → ¬ B.Right (X + U d) ∧ ∀ j, j < 3 → (B.bare i).Apart (B.stepAt i) (own X d j) (org X d j, d)
  other : ∀ X d, d < 6 → ¬ t.Right X → ¬ t.Right (X + U d) → ¬ t.ChainEdge X d → ∀ j, j < 3 → (B.bare i).Apart (B.stepAt i) (own X d j) (org X d j, d)

theorem NewPath.core (h : NewPath B t (B.o + i / 3) σ Dead y) (C : GeoCore B t i) : GeoLeft B t i where
  front := C.front
  kept := C.kept
  grow := h.grow fun j j1 j2 => C.left j (by rcases h.start with ⟨o1, -⟩ | ⟨o1, -⟩ <;> omega) j2
  ends := C.ends
  whole := C.whole
  new X d p := ⟨by
    obtain ⟨k, k1, k2, -, q | ⟨k3, -, q⟩⟩ := p
    · rw [q]; exact C.left k k1 k2.le
    · rw [q]; exact C.left (k + 1) (by omega) (by omega), C.new X d p⟩
  other := C.other

/-- **`LegalisesG ℓ QGeo` from `GeoCore`**, for every line -/
theorem legalisesG_core {ℓ : Pic.Gen.Line} (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) (left : ∃ J : ℕ, ∀ (B : Board) (l : List ℕ) (r T N i x : ℕ), B.Fine → 9 ≤ B.rr → B.GoodL ℓ l r T N J → i < 6 →
    ((x + J : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) → ∀ (t : Board) (l' : List ℕ), QNew B l N i t l' → GeoCore B t i) : LegalisesG ℓ QGeo := by
  obtain ⟨J, L⟩ := left
  refine legalisesG_geo Fl Mo ⟨J, fun B l r T N i x F room h i6 ch t l' q => ?_⟩
  have G := L B l r T N i x F room h i6 ch t l' q
  obtain ⟨r', T', σ, y, -, Dead, -, n⟩ := q
  exact n.core G

end KagomeFront

#print axioms KagomeFront.NewPath.grow
#print axioms KagomeFront.legalisesG_core
