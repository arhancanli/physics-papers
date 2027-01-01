/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.BackPath

/-! # Field `front` without exception

`Bk.NewPath.back`: after the loss of the second edge of a unit no new plan starts by 120 degrees at the old front of a straight chain.  **`legalisesG_back : LegalisesG ℓ QBack`**, no hypothesis but `Full`, `Mono` of the line.
**`legalisesG_four`**: `LegalisesG ℓ QGeo` from four statements about windows. -/

namespace KagomeFront

open Cost Pic KagomeFront.Board in
/-- the old front is dead -/
theorem Board.front_self {i : ℕ} (B : Board) (i6 : i < 6) {r T N K : ℕ} (C : B.Cls r T N) {Dead : ℤ × ℤ → Prop} (hD : Dead = B.dead T N i ∨ Dead = B.deadB r K i) : Dead (B.Γ.p B.o) := by
  have f0 : turnV (B.Γ.D B.o) (B.Γ.p B.o - B.Γ.p B.o) = (0, 0) := B.turned_front
  rcases hD with rfl | rfl
  · change Pic.dead (if T = 1 then N else 3) i (turnV (B.Γ.D B.o) (B.Γ.p B.o - B.Γ.p B.o)) = true
    rw [f0]; exact dead_front _ (by have := C.kind.small; split_ifs <;> omega) i i6
  · change DeadW B.back (B.o - B.a) r K i (turnV (B.Γ.D B.o) (B.Γ.p B.o - B.Γ.p B.o))
    rw [f0]; exact deadW_zone (dead_front 3 (by omega) i i6) (by decide) (by decide) (by decide) (by dsimp only; omega)

/-- **field `back` of `GeoTables`** -/
theorem Bk.NewPath.back {B t : Board} {i σ y : ℕ} {Dead : ℤ × ℤ → Prop} (h : Bk.NewPath B t (B.o + i / 3) σ Dead y) (Fi : B.Fine) (i6 : i < 6) {r T N K : ℕ} (C : B.Cls r T N)
    (hD : Dead = B.dead T N i ∨ Dead = B.deadB r K i) : 3 ≤ i → B.Γ.D B.o = B.Γ.D (B.o - 1) → t.o = B.o → t.Γ.D t.o ≠ B.Γ.D B.o + 2 := by
  intro i3 st oo e
  have F := h.full
  have ay := F.a_lt
  have ao := Fi.a_lt
  have a0 := B.a_pos
  rcases h.start with ⟨o1, -⟩ | ⟨o1, o2, o3⟩
  · have yo : y = B.o := by omega
    subst yo
    rw [oo] at e
    refine F.back st (B.front_self i6 C hD) ?_ (Or.inl (by omega)) (by omega) e
    have f := B.front_dead ao i6 C (Or.inl i3) hD (e := 2) (by norm_num)
    have v : B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o + ((2 : ℕ) : ℤ)) = B.Γ.p B.o + u (B.Γ.D B.o + 1) := by
      rw [show B.o + i / 3 = B.o + 1 by omega, B.Γ.step B.o B.o_lt]
      exact (u_mid (B.Γ.p B.o) (B.Γ.D B.o)).1
    rw [← v]
    exact Lf.Reach.first _ f
  · have ct := h.lost.toChain.turns (y - 1) (by omega) (by omega)
    have lf := F.left
    rw [show y - 1 + 1 = y by omega] at ct
    rw [oo, show B.o = y + 1 by omega, o3, ← o2, show y + 1 = B.o by omega, st, show B.o - 1 = y by omega] at e
    omega

theorem Bk.NewPath.old {B t : Board} {o' σ y : ℕ} {Dead : ℤ × ℤ → Prop} (h : Bk.NewPath B t o' σ Dead y) : Lf.NewPath B t o' σ Dead y := ⟨h.lost, h.g, h.full.toFull, h.clean, h.renew, h.start⟩

/-- what is known of the new plan, the fields `left` and `back` -/
def QBack (B : Board) (l : List ℕ) (N i : ℕ) (t : Board) (l' : List ℕ) : Prop := QLeft B l N i t l' ∧ (3 ≤ i → B.Γ.D B.o = B.Γ.D (B.o - 1) → t.o = B.o → t.Γ.D t.o ≠ B.Γ.D B.o + 2)

/-- **Lemmas 7.3, 7.4 for every line, with `left` and `back`** -/
theorem legalisesG_back {ℓ : Pic.Gen.Line} (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) : LegalisesG ℓ QBack := by
  obtain ⟨J, H⟩ := Bk.legalisesG_new (ℓ := ℓ) Fl Mo
  refine ⟨J, fun B l r T N i x F room h i6 ch p => ?_⟩
  obtain ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, q⟩ := H B l r T N i x F room h i6 ch p
  obtain ⟨r', T', σ, y, K, Dead, D, n⟩ := q
  exact ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, ⟨⟨r', T', σ, y, K, Dead, D, n.old.old⟩, n.old.left⟩, n.back F i6 K D⟩

/-- **What is left of `Geo`**: four statements about windows -/
structure GeoFour (B t : Board) (i : ℕ) : Prop where
  kept : ∀ s ∈ t.chainCut, (B.bare i).Kept (B.stepAt i) s
  whole : t.Γ.D t.o = t.Γ.D (t.o - 1) + 2 → (∀ s ∈ Win.fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∈ B.chainCut ∧ (B.bare i).Kept (B.stepAt i) s) ∨
    ∀ s ∈ Win.fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∉ B.chainCut ∧ ¬ B.Given s ∧ ∀ v ∈ B.steps i, s ≠ Win.stp v.1 v.2
  new : ∀ X d, t.Plans X d → ¬ B.Right (X + Win.U d) ∧ ∀ j, j < 3 → (B.bare i).Apart (B.stepAt i) (own X d j) (Win.org X d j, d)
  other : ∀ X d, d < 6 → ¬ t.Right X → ¬ t.Right (X + Win.U d) → ¬ t.ChainEdge X d → ∀ j, j < 3 → (B.bare i).Apart (B.stepAt i) (own X d j) (Win.org X d j, d)

/-- **`LegalisesG ℓ QGeo` from four statements**, for every line -/
theorem legalisesG_four {ℓ : Pic.Gen.Line} (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) (four : ∃ J : ℕ, ∀ (B : Board) (l : List ℕ) (r T N i x : ℕ), B.Fine → 9 ≤ B.rr → B.GoodL ℓ l r T N J → i < 6 →
    ((x + J : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) → ∀ (t : Board) (l' : List ℕ), QBack B l N i t l' → GeoFour B t i) : LegalisesG ℓ QGeo := by
  obtain ⟨J₁, H⟩ := legalisesG_back (ℓ := ℓ) Fl Mo
  obtain ⟨J₂, L⟩ := four
  refine ⟨J₁ + J₂, fun B l r T N i x F room h i6 ch p => ?_⟩
  have c1 : ((x + J₁ : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) := le_trans (by push_cast; omega) ch
  have c2 : ((x + J₂ : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) := le_trans (by push_cast; omega) ch
  obtain ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, q⟩ := H B l r T N i x F room (h.mono (by omega)) i6 c1 p
  refine ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, ?_⟩
  have G := L B l r T N i x F room (h.mono (by omega)) i6 c2 t l₁ q
  obtain ⟨⟨⟨r', T', σ, y, C, Dead, hD, n⟩, lf⟩, bk⟩ := q
  exact n.geo i6 (n.core ⟨n.front F i6 C hD bk, G.kept, n.ends F, G.whole, lf, G.new, G.other⟩)

theorem legalisesG_back_A : LegalisesG Pic.Gen.lineA QBack := legalisesG_back Pic.Gen.fullA Cost.monoA
theorem legalisesG_back_B : LegalisesG Pic.Gen.lineB QBack := legalisesG_back Pic.Gen.fullB Cost.monoB
theorem legalisesG_back_C : LegalisesG Pic.Gen.lineC QBack := legalisesG_back Pic.Gen.fullC Cost.monoC

end KagomeFront

#print axioms KagomeFront.Bk.NewPath.back
#print axioms KagomeFront.legalisesG_four
#print axioms KagomeFront.legalisesG_back_A
#print axioms KagomeFront.legalisesG_back_B
#print axioms KagomeFront.legalisesG_back_C
