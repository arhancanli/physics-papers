/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.BackFront
import KagomeFront.BoardFrame
import KagomeFront.GeoTest

/-! # What is left of one loss: edges with a dead end

`GeoDead`: the fields `new`, `other` of `GeoFour` only for edges with a dead end (table of the class of the chain).  `Lf.NewPath.tips`: no end of an overshoot of the new plan lies on the old right side.  **`legalisesG_dead`**: `LegalisesG ℓ QGeo` from `GeoDead`, for every line.
`exDead`: the structure is not empty. -/

namespace KagomeFront

open Win

/-- **What is left of `Geo`** -/
structure GeoDead (B t : Board) (i T N : ℕ) : Prop where
  kept : ∀ s ∈ t.chainCut, (B.bare i).Kept (B.stepAt i) s
  whole : t.Γ.D t.o = t.Γ.D (t.o - 1) + 2 → (∀ s ∈ Win.fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∈ B.chainCut ∧ (B.bare i).Kept (B.stepAt i) s) ∨
    ∀ s ∈ Win.fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∉ B.chainCut ∧ ¬ B.Given s ∧ ∀ v ∈ B.steps i, s ≠ Win.stp v.1 v.2
  /-- an edge of the new plan with a dead end is shielded -/
  new : ∀ X d, t.Plans X d → B.dead T N i X ∨ B.dead T N i (X + Win.U d) → ∀ j, j < 3 → (B.bare i).Apart (B.stepAt i) (own X d j) (Win.org X d j, d)
  /-- an edge with a dead end, no end on the new right side and not on the chain is shielded -/
  other : ∀ X d, d < 6 → ¬ t.Right X → ¬ t.Right (X + Win.U d) → ¬ t.ChainEdge X d → B.dead T N i X ∨ B.dead T N i (X + Win.U d) → ∀ j, j < 3 → (B.bare i).Apart (B.stepAt i) (own X d j) (Win.org X d j, d)

/-- **the end of an overshoot of the new plan is not on the old right side** -/
theorem Lf.NewPath.tips {B t : Board} {i σ y : ℕ} {Dead : ℤ × ℤ → Prop} (h : Lf.NewPath B t (B.o + i / 3) σ Dead y) : ∀ k, t.o ≤ k → k + 1 < t.n → t.Γ.D (k + 1) ≠ t.Γ.D k → ¬ B.Right (t.Γ.fin k) := by
  rintro k k1 k2 k3 ⟨z, z1, z2, r⟩
  have oy := h.renew.o_ge
  have rt := t.right k k1 k2
  have on' : B.o + i / 3 < B.n := h.lost.o_lt
  have hc : ∀ j, j ≤ B.o + i / 3 → B.Γ.p j ≠ t.Γ.p (k + 1) + u (t.Γ.D k) := fun j j1 e => by
    obtain ⟨m, W, F⟩ := r
    exact F.off m F.lt le_rfl j (by omega) (e.trans F.ends.symm)
  exact h.full.beside_alive h.lost (j := k) (ε := t.Γ.D k) (by omega) (by omega) (fun _ => by omega) (by omega) hc (fun _ => by omega) (Lf.Reach.side z _ z1 (by omega) r)

theorem GeoDead.four {B t : Board} {l : List ℕ} {r T N i : ℕ} (R : B.Room l r T N) (i6 : i < 6) (lf : ∀ j, t.o ≤ j → j ≤ t.n → ¬ B.Right (t.Γ.p j))
    (tips : ∀ k, t.o ≤ k → k + 1 < t.n → t.Γ.D (k + 1) ≠ t.Γ.D k → ¬ B.Right (t.Γ.fin k)) (G : GeoDead B t i T N) : GeoFour B t i where
  kept := G.kept
  whole := G.whole
  new X d p := by
    refine ⟨?_, ?_⟩
    · obtain ⟨k, k1, k2, rfl, rfl | ⟨k3, k4, rfl⟩⟩ := p
      · rw [← u_dir6, ← t.Γ.step k k2]; exact lf (k + 1) (by omega) (by omega)
      · rw [← u_dir6]; exact tips k k1 k3 k4
    · have d6 : d < 6 := by obtain ⟨k, -, -, rfl, -⟩ := p; exact dir6_lt _
      by_cases c : B.dead T N i X ∨ B.dead T N i (X + Win.U d)
      · exact G.new X d p c
      · exact Board.apart_alive R i6 d6 (fun h => c (Or.inl h)) (fun h => c (Or.inr h))
  other X d d6 h1 h2 h3 := by
    by_cases c : B.dead T N i X ∨ B.dead T N i (X + Win.U d)
    · exact G.other X d d6 h1 h2 h3 c
    · exact Board.apart_alive R i6 d6 (fun h => c (Or.inl h)) (fun h => c (Or.inr h))

/-- all that is known of the new plan: `QBack` and the ends of the overshoots -/
def QTip (B : Board) (l : List ℕ) (N i : ℕ) (t : Board) (l' : List ℕ) : Prop := QBack B l N i t l' ∧ ∀ k, t.o ≤ k → k + 1 < t.n → t.Γ.D (k + 1) ≠ t.Γ.D k → ¬ B.Right (t.Γ.fin k)

theorem legalisesG_tip {ℓ : Pic.Gen.Line} (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) : LegalisesG ℓ QTip := by
  obtain ⟨J, H⟩ := Bk.legalisesG_new (ℓ := ℓ) Fl Mo
  refine ⟨J, fun B l r T N i x F room h i6 ch p => ?_⟩
  obtain ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, q⟩ := H B l r T N i x F room h i6 ch p
  obtain ⟨r', T', σ, y, K, Dead, D, n⟩ := q
  exact ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, ⟨⟨⟨r', T', σ, y, K, Dead, D, n.old.old⟩, n.old.left⟩, n.back F i6 K D⟩, n.old.tips⟩

/-- **`LegalisesG ℓ QGeo` from `GeoDead`**, for every line -/
theorem legalisesG_dead {ℓ : Pic.Gen.Line} (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) (dead : ∃ J : ℕ, ∀ (B : Board) (l : List ℕ) (r T N i x : ℕ), B.Fine → 9 ≤ B.rr → B.GoodL ℓ l r T N J → i < 6 →
    ((x + J : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) → ∀ (t : Board) (l' : List ℕ), QTip B l N i t l' → GeoDead B t i T N) : LegalisesG ℓ QGeo := by
  obtain ⟨J₁, H⟩ := legalisesG_tip (ℓ := ℓ) Fl Mo
  obtain ⟨J₂, L⟩ := dead
  refine ⟨J₁ + J₂ + 26 * ℓ.eta, fun B l r T N i x F room h i6 ch p => ?_⟩
  have c1 : ((x + J₁ : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) := le_trans (by push_cast; omega) ch
  have c2 : ((x + J₂ : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) := le_trans (by push_cast; omega) ch
  obtain ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, q⟩ := H B l r T N i x F room (h.mono (by omega)) i6 c1 p
  refine ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, ?_⟩
  have G₀ := L B l r T N i x F room (h.mono (by omega)) i6 c2 t l₁ q
  obtain ⟨⟨⟨⟨r', T', σ, y, C, Dead, hD, n⟩, lf⟩, bk⟩, tp⟩ := q
  have G := G₀.four (h.room Fl (by omega)) i6 lf tp
  exact n.geo i6 (n.core ⟨n.front F i6 C hD bk, G.kept, n.ends F, G.whole, lf, G.new, G.other⟩)

/-- **`LegalisesG ℓ QGeo` from `GeoDead`, with the flag of the start**: `Bk.QNew` carries `Bk.Full.back` (no start by 120 degrees at a dead node inside a ray of the chain when the node between the two directions is reached), for the same start
`y` and the same dead nodes.  From `QTip` alone `GeoDead` does not follow -/
theorem legalisesG_start {ℓ : Pic.Gen.Line} (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) (dead : ∃ J : ℕ, ∀ (B : Board) (l : List ℕ) (r T N i x : ℕ), B.Fine → 9 ≤ B.rr → B.GoodL ℓ l r T N J → i < 6 →
    ((x + J : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) → ∀ (t : Board) (l' : List ℕ), Bk.QNew B l N i t l' → GeoDead B t i T N) : LegalisesG ℓ QGeo := by
  obtain ⟨J₁, H⟩ := Bk.legalisesG_new (ℓ := ℓ) Fl Mo
  obtain ⟨J₂, L⟩ := dead
  refine ⟨J₁ + J₂ + 26 * ℓ.eta, fun B l r T N i x F room h i6 ch p => ?_⟩
  have c1 : ((x + J₁ : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) := le_trans (by push_cast; omega) ch
  have c2 : ((x + J₂ : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) := le_trans (by push_cast; omega) ch
  obtain ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, q⟩ := H B l r T N i x F room (h.mono (by omega)) i6 c1 p
  refine ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, ?_⟩
  have G₀ := L B l r T N i x F room (h.mono (by omega)) i6 c2 t l₁ q
  obtain ⟨r', T', σ, y, C, Dead, hD, n⟩ := q
  have G := G₀.four (h.room Fl (by omega)) i6 n.old.left n.old.tips
  have n' := n.old.old
  exact n'.geo i6 (n'.core ⟨n'.front F i6 C hD (n.back F i6 C hD), G.kept, n'.ends F, G.whole, n.old.left, G.new, G.other⟩)

theorem exDead : GeoDead exOld exNew 0 0 3 where
  kept := exGeo.kept
  whole := exGeo.whole
  new X d p _ := (exGeo.new X d p).2
  other X d d6 h1 h2 h3 _ := exGeo.other X d d6 h1 h2 h3

end KagomeFront

#print axioms KagomeFront.Lf.NewPath.tips
#print axioms KagomeFront.legalisesG_dead
#print axioms KagomeFront.legalisesG_start
#print axioms KagomeFront.exDead
