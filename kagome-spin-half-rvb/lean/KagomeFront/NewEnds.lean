/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.NewGrow

/-! # The ends of the old lines behind the new start

`NewPath.ends`: the field `ends` of `GeoCore`: an end of an old line is next to a node on the right and is not met by the new path (`Full.stub` at left corners, `Clean` at right corners, `Board.Fine.ends_` on the old piece).
`GeoRest`: **the six statements that are left of `Geo`**; `legalisesG_rest`: with them `LegalisesG ℓ QGeo`, for every line. -/

namespace KagomeFront

open Win

theorem advance_unit (g e : ℤ) : -1 ≤ advance g (u e) ∧ advance g (u e) ≤ 1 := by
  rw [u_dir6]
  have h := dir6_lt e
  generalize dir6 e = a at h ⊢
  unfold advance adv
  interval_cases a <;> split_ifs <;> decide

variable {B t : Board} {i σ y : ℕ} {Dead : ℤ × ℤ → Prop}

/-- **field `ends`** -/
theorem NewPath.ends (h : NewPath B t (B.o + i / 3) σ Dead y) (Fi : B.Fine) : ∀ k, B.a ≤ k → k < B.o → B.Γ.D (k + 1) ≠ B.Γ.D k → t.Right (B.Γ.p (k + 1)) → t.Right (B.Γ.p (k + 1) + u (B.Γ.D k)) := by
  rintro k k1 k2 c ⟨z, z1, z2, q⟩
  have R := h.renew
  have yn := R.y_lt
  have tn := t.o_lt
  have oy := R.o_ge
  have on := B.o_lt
  have ky : y < k + 1 := by
    by_contra n
    obtain ⟨m, W, F⟩ := q
    exact F.off m F.lt le_rfl (k + 1) (by omega) (by rw [F.ends, R.p (k + 1) (by omega)])
  have un := advance_unit B.g (B.Γ.D k)
  refine ⟨z, z1, z2, q.next (by omega) _ (fun j hj e => ?_) ?_ ?_⟩
  · rcases Nat.lt_or_ge y j with j1 | j1
    · rcases Fi.turns k k1 k2 with d | d | d | d
      · exact c d
      · exact (h.clean j).1 ⟨j1, hj, k, k1, by omega, d, e, fun _ e' => absurd e' (by omega)⟩
      · exact h.full.stub k k1 (by omega) (by omega) j j1 hj e
      · exact h.full.stub k k1 (by omega) (by omega) j j1 hj e
    · exact Fi.ends_ k k1 (by omega) c j (by omega) (by rw [← R.p j j1]; exact e)
  · have d := Fi.deep (k + 1) (by omega) (by omega)
    rw [h.g, R.p 0 (Nat.zero_le _), advance_add]; omega
  · have d := B.target (k + 1) (by omega)
    rw [h.g, R.goal, advance_add]; omega

/-- **What is left of `Geo`**: six statements about boards -/
structure GeoRest (B t : Board) (i : ℕ) : Prop where
  front : ∀ y, RenewAt B t y → y < B.o ∨ y = B.o ∧ B.Γ.D B.o ≠ B.Γ.D (B.o - 1)
  kept : ∀ s ∈ t.chainCut, (B.bare i).Kept (B.stepAt i) s
  whole : t.Γ.D t.o = t.Γ.D (t.o - 1) + 2 → (∀ s ∈ fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∈ B.chainCut ∧ (B.bare i).Kept (B.stepAt i) s) ∨
    ∀ s ∈ fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∉ B.chainCut ∧ ¬ B.Given s ∧ ∀ v ∈ B.steps i, s ≠ Win.stp v.1 v.2
  left : ∀ j, t.o ≤ j → j ≤ t.n → ¬ B.Right (t.Γ.p j)
  new : ∀ X d, t.Plans X d → ¬ B.Right (X + U d) ∧ ∀ j, j < 3 → (B.bare i).Apart (B.stepAt i) (own X d j) (org X d j, d)
  other : ∀ X d, d < 6 → ¬ t.Right X → ¬ t.Right (X + U d) → ¬ t.ChainEdge X d → ∀ j, j < 3 → (B.bare i).Apart (B.stepAt i) (own X d j) (org X d j, d)

/-- **`LegalisesG ℓ QGeo` from six statements about the new plan**, for every line -/
theorem legalisesG_rest {ℓ : Pic.Gen.Line} (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) (left : ∃ J : ℕ, ∀ (B : Board) (l : List ℕ) (r T N i x : ℕ), B.Fine → 9 ≤ B.rr → B.GoodL ℓ l r T N J → i < 6 →
    ((x + J : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) → ∀ (t : Board) (l' : List ℕ), QNew B l N i t l' → GeoRest B t i) : LegalisesG ℓ QGeo := by
  obtain ⟨J, L⟩ := left
  refine legalisesG_core Fl Mo ⟨J, fun B l r T N i x F room h i6 ch t l' q => ?_⟩
  have G := L B l r T N i x F room h i6 ch t l' q
  obtain ⟨r', T', σ, y, -, Dead, -, n⟩ := q
  exact ⟨G.front, G.kept, n.ends F, G.whole, G.left, G.new, G.other⟩

end KagomeFront

#print axioms KagomeFront.NewPath.ends
#print axioms KagomeFront.legalisesG_rest
