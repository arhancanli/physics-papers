/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.NewPath
import KagomeFront.FitsIn

/-! # Fields of `Geo` from what is known of the new plan

Proved here from `NewPath`: the tried steps and the old chain behind the new start lie on the right of the new path (`tried`, `given`, `old_side`), the new plan has no edge of the old chain (`not_chain`), an edge of the old chain is an edge of the
new one or has an end on the right (`other_chain`).  `GeoLeft`: **what is left of `Geo`**; `legalisesG_geo`: with it `LegalisesG ℓ QGeo`, for the lines A, B, C. -/

namespace KagomeFront

open Win

theorem U_opp : ∀ a, a < 6 → U a + U ((a + 3) % 6) = 0 := by decide
theorem dir6_opp (d : ℤ) : dir6 (d + 3) = (dir6 d + 3) % 6 := by unfold dir6; omega
theorem mem_fine {X : ℤ × ℤ} {d r : ℕ} (h : r < 3) : Win.stp (org X d r) d ∈ fine X d := by interval_cases r <;> simp [Win.fine]

/-- both ends of an edge of the chain are nodes of the chain -/
theorem Board.ChainEdge.ends {B : Board} {X : ℤ × ℤ} {d : ℕ} (h : B.ChainEdge X d) : ∃ k, B.a ≤ k ∧ k < B.o ∧ ((X = B.Γ.p k ∧ X + U d = B.Γ.p (k + 1)) ∨ (X = B.Γ.p (k + 1) ∧ X + U d = B.Γ.p k)) := by
  obtain ⟨k, k1, k2, h⟩ := h
  have st := B.Γ.step k (k2.trans B.o_lt)
  refine ⟨k, k1, k2, ?_⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, by rw [← u_dir6]; exact st.symm⟩
  · refine Or.inr ⟨rfl, ?_⟩
    have o := U_opp (dir6 (B.Γ.D k)) (dir6_lt _)
    rw [dir6_opp, st, u_dir6, add_assoc, o, add_zero]

variable {B t : Board} {i σ y : ℕ} {Dead : ℤ × ℤ → Prop}

/-- the old chain behind the new start is on the right of the new path -/
theorem NewPath.old_right (h : NewPath B t (B.o + i / 3) σ Dead y) {k : ℕ} (k1 : y < k) (k2 : k ≤ B.o + i / 3) : t.Right (B.Γ.p k) := by
  have ay := h.full.a_lt
  refine ⟨y, by rw [h.renew.a]; omega, h.renew.o_ge, ?_⟩
  rw [h.g]; exact St.young h.lost.toChain h.full.toSt k1 k2

theorem NewPath.old_side (h : NewPath B t (B.o + i / 3) σ Dead y) {k : ℕ} (k0 : B.a ≤ k) (k2 : k ≤ B.o + i / 3) : t.OnSide (B.Γ.p k) := by
  have R := h.renew
  have ay := h.full.a_lt
  have oy := R.o_ge
  rcases lt_trichotomy k y with c | c | c
  · exact Or.inr ⟨k, by rw [R.a]; exact k0, (R.p k c.le).symm, Or.inl (by omega)⟩
  · refine Or.inr ⟨k, by rw [R.a]; exact k0, (R.p k c.le).symm, ?_⟩
    rcases h.start with ⟨o1, l⟩ | ⟨o1, -⟩
    · right; refine ⟨by omega, ?_⟩; rw [o1, R.D (y - 1) (by omega)]; exact l
    · left; omega
  · exact Or.inl (h.old_right c k2)

/-- a dead neighbour of the front is on the right of the new path -/
theorem NewPath.dead_right (h : NewPath B t (B.o + i / 3) σ Dead y) {e : ℤ} (d : Dead (B.Γ.p (B.o + i / 3) + u e)) (off : ∀ j, j ≤ B.o + i / 3 → B.Γ.p j ≠ B.Γ.p (B.o + i / 3) + u e) : t.Right (B.Γ.p (B.o + i / 3) + u e) := by
  have ay := h.full.a_lt
  refine ⟨y, by rw [h.renew.a]; omega, h.renew.o_ge, ?_⟩
  rw [h.g]
  rcases Full.reach_right h.lost h.full (Reach.first e d) with ⟨j, j1, j2⟩ | c
  · exact absurd j2 (off j j1)
  · exact c

/-- so is the end of the lost edge -/
theorem NewPath.next_right (h : NewPath B t (B.o + i / 3) σ Dead y) : t.Right (B.Γ.p (B.o + i / 3) + u (B.Γ.D (B.o + i / 3))) := by
  have on : B.o + i / 3 < B.n := h.lost.o_lt
  exact h.dead_right h.lost.one fun j j1 j2 => B.Γ.simple j (B.o + i / 3 + 1) (by omega) (by omega) (j2.trans (B.Γ.step _ on).symm)

/-- **field `tried`**: the steps of the unit that were cut before the loss -/
theorem NewPath.tried (h : NewPath B t (B.o + i / 3) σ Dead y) (i6 : i < 6) (yo : y ≤ B.o) : ∀ v ∈ B.steps i, t.Given (Win.stp v.1 v.2) := by
  intro v hv
  obtain ⟨r, r1, rfl⟩ := List.mem_map.1 hv
  have r1 := List.mem_range.1 r1
  have on : B.o + i / 3 < B.n := h.lost.o_lt
  have a0 := B.a_le
  have step := B.Γ.step B.o B.o_lt
  refine ⟨B.Γ.p B.o + if r / 3 = 0 then 0 else u (B.Γ.D B.o), dir6 (B.Γ.D B.o), dir6_lt _, mem_fine (Nat.mod_lt r (by decide)), ?_, ?_⟩
  · split_ifs with c
    · rw [add_zero]; exact h.old_side a0 (by omega)
    · rw [← step]; exact h.old_side (by omega) (by omega)
  · rw [← u_dir6]
    split_ifs with c
    · rw [add_zero]
      by_cases i3 : i / 3 = 0
      · have q := h.next_right
        rwa [show B.o + i / 3 = B.o by omega] at q
      · rw [← step]; exact h.old_right (by omega) (by omega)
    · rw [← step]
      have e : B.o + i / 3 = B.o + 1 := by omega
      rcases B.right B.o le_rfl (by omega) with c | c
      · have q := h.next_right
        rwa [e, c] at q
      · have q := h.dead_right (e := B.Γ.D B.o) (by have d := h.lost.left_; rwa [show B.Γ.D (B.o + i / 3) + 1 = B.Γ.D B.o by rw [e]; omega] at d)
          fun j j1 j2 => h.lost.ends_ B.o a0 (by omega) (by omega) j j1 (by rw [j2]; unfold Walk.fin; rw [e])
        rwa [e] at q

/-- a part of the field `new`: the new plan has no edge of the old chain -/
theorem NewPath.not_chain (h : NewPath B t (B.o + i / 3) σ Dead y) {X : ℤ × ℤ} {d : ℕ} (p : t.Plans X d) : ¬ B.ChainEdge X d := by
  intro c
  obtain ⟨j, j1, j2, c⟩ := c.ends
  obtain ⟨k, k1, k2, e, q⟩ := p
  have oy := h.renew.o_ge
  have off : ∀ i' k', i' ≤ B.o → y < k' → k' ≤ t.n → B.Γ.p i' ≠ t.Γ.p k' := fun i' k' h0 h1 h2 => h.full.off i' k' (by omega) h1 h2
  rcases q with q | ⟨k3, -, q⟩
  · have s : X + U d = t.Γ.p (k + 1) := by rw [q, e, ← u_dir6]; exact (t.Γ.step k k2).symm
    rcases c with ⟨-, c⟩ | ⟨-, c⟩
    · exact off (j + 1) (k + 1) (by omega) (by omega) (by omega) (c.symm.trans s)
    · exact off j (k + 1) (by omega) (by omega) (by omega) (c.symm.trans s)
  · rcases c with ⟨c, -⟩ | ⟨c, -⟩
    · exact off j (k + 1) (by omega) (by omega) (by omega) (c.symm.trans q)
    · exact off (j + 1) (k + 1) (by omega) (by omega) (by omega) (c.symm.trans q)

/-- a part of the field `other` -/
theorem NewPath.other_chain (h : NewPath B t (B.o + i / 3) σ Dead y) {X : ℤ × ℤ} {d : ℕ} (n1 : ¬ t.Right X) (n2 : ¬ t.Right (X + U d)) (n3 : ¬ t.ChainEdge X d) : ¬ B.ChainEdge X d := by
  rintro ⟨j, j1, j2, q⟩
  have R := h.renew
  have oy := R.o_ge
  have on := B.o_lt
  rcases Nat.lt_or_ge j y with k | k
  · exact n3 ⟨j, by rw [R.a]; exact j1, by omega, by rw [R.p j k.le, R.p (j + 1) k, R.D j k]; exact q⟩
  · have r := h.old_right (k := j + 1) (by omega) (by omega)
    rcases q with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · apply n2; rw [q1, q2, ← u_dir6, ← B.Γ.step j (by omega)]; exact r
    · apply n1; rw [q1]; exact r

/-- **field `side`**, from `grow` -/
theorem NewPath.side (h : NewPath B t (B.o + i / 3) σ Dead y) (g : ∀ v, B.Right v → t.Right v) : ∀ X, B.OnSide X → t.OnSide X := by
  rintro X (c | ⟨k, k1, rfl, c⟩)
  · exact Or.inl (g X c)
  · exact h.old_side k1 (by rcases c with c | ⟨c, -⟩ <;> omega)

/-- **field `given`**: the old chain behind the new start; `en`: the ends of its lines -/
theorem NewPath.given (h : NewPath B t (B.o + i / 3) σ Dead y) (en : ∀ k, B.a ≤ k → k < B.o → B.Γ.D (k + 1) ≠ B.Γ.D k → t.Right (B.Γ.p (k + 1)) → t.Right (B.Γ.p (k + 1) + u (B.Γ.D k))) : ∀ s ∈ B.chainCut, s ∉ t.chainCut → t.Given s := by
  rintro s ⟨k, k1, k2, hs⟩ n
  have R := h.renew
  have oy := R.o_ge
  have on := B.o_lt
  rcases hs with hs | ⟨c, hs⟩
  · rcases Nat.lt_or_ge k y with q | q
    · exact absurd ⟨k, by rw [R.a]; exact k1, by omega, Or.inl (by rw [R.p k q.le, R.D k q]; exact hs)⟩ n
    · exact ⟨_, _, dir6_lt _, hs, h.old_side k1 (by omega), by rw [← u_dir6, ← B.Γ.step k (by omega)]; exact h.old_right (by omega) (by omega)⟩
  · rcases lt_trichotomy (k + 1) y with q | q | q
    · exact absurd ⟨k, by rw [R.a]; exact k1, by omega, Or.inr ⟨by rw [R.D (k + 1) q, R.D k (by omega)]; exact c, by rw [R.p (k + 1) q.le, R.D k (by omega)]; exact hs⟩⟩ n
    · obtain rfl : y = k + 1 := q.symm
      rcases h.start with ⟨o1, l⟩ | ⟨o1, e1, -⟩
      · rw [Nat.add_sub_cancel] at l
        exact absurd ⟨k, by rw [R.a]; exact k1, by omega, Or.inr ⟨by rw [R.D k (by omega)]; omega, by rw [R.p (k + 1) le_rfl, R.D k (by omega)]; exact hs⟩⟩ n
      · rw [Nat.add_sub_cancel] at e1
        exact absurd ⟨k + 1, by rw [R.a]; omega, by omega, Or.inl (by rw [R.p (k + 1) le_rfl, ← e1]; exact hs)⟩ n
    · have r := h.old_right q (by omega)
      exact ⟨_, _, dir6_lt _, hs, Or.inl r, by rw [← u_dir6]; exact en k k1 k2 c r⟩

/-- **What is left of `Geo`** -/
structure GeoLeft (B t : Board) (i : ℕ) : Prop where
  /-- the new plan leaves the chain before the front, or at the front if this is a corner (the neighbours of the front are dead) -/
  front : ∀ y, RenewAt B t y → y < B.o ∨ y = B.o ∧ B.Γ.D B.o ≠ B.Γ.D (B.o - 1)
  /-- the lost cell leaves the steps of the new chain their outer triangle (Lemma 6.1 (iii), (iv)) -/
  kept : ∀ s ∈ t.chainCut, (B.bare i).Kept (B.stepAt i) s
  /-- new plans lie on the left of the old path (Section 7) -/
  grow : ∀ v, B.Right v → t.Right v
  /-- the ends of the old lines behind the new start -/
  ends : ∀ k, B.a ≤ k → k < B.o → B.Γ.D (k + 1) ≠ B.Γ.D k → t.Right (B.Γ.p (k + 1)) → t.Right (B.Γ.p (k + 1) + u (B.Γ.D k))
  whole : t.Γ.D t.o = t.Γ.D (t.o - 1) + 2 → (∀ s ∈ fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∈ B.chainCut ∧ (B.bare i).Kept (B.stepAt i) s) ∨
    ∀ s ∈ fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∉ B.chainCut ∧ ¬ B.Given s ∧ ∀ v ∈ B.steps i, s ≠ Win.stp v.1 v.2
  /-- no node of the new plan on the old right side; every new edge is allowed (Lemma 6.1, `Allowed`, frame of the lost edge) -/
  new : ∀ X d, t.Plans X d → ¬ B.Right X ∧ ¬ B.Right (X + U d) ∧ ∀ j, j < 3 → (B.bare i).Apart (B.stepAt i) (own X d j) (org X d j, d)
  /-- an edge without an end on the new right side is allowed -/
  other : ∀ X d, d < 6 → ¬ t.Right X → ¬ t.Right (X + U d) → ¬ t.ChainEdge X d → ∀ j, j < 3 → (B.bare i).Apart (B.stepAt i) (own X d j) (org X d j, d)

theorem NewPath.geo (h : NewPath B t (B.o + i / 3) σ Dead y) (i6 : i < 6) (L : GeoLeft B t i) : Geo B t i where
  chain := h.chain (L.front y h.renew)
  kept := L.kept
  grow := L.grow
  side := h.side L.grow
  given := h.given L.ends
  tried := h.tried i6 (by rcases L.front y h.renew with c | ⟨c, -⟩ <;> omega)
  whole := L.whole
  new X d p := ⟨(L.new X d p).1, (L.new X d p).2.1, h.not_chain p, (L.new X d p).2.2⟩
  other X d d6 n1 n2 n3 := ⟨h.other_chain n1 n2 n3, L.other X d d6 n1 n2 n3⟩

/-- **`LegalisesG ℓ QGeo` from what is left**, for every line -/
theorem legalisesG_geo {ℓ : Pic.Gen.Line} (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) (left : ∃ J : ℕ, ∀ (B : Board) (l : List ℕ) (r T N i x : ℕ), B.Fine → 9 ≤ B.rr → B.GoodL ℓ l r T N J → i < 6 →
    ((x + J : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) → ∀ (t : Board) (l' : List ℕ), QNew B l N i t l' → GeoLeft B t i) : LegalisesG ℓ QGeo := by
  obtain ⟨J₁, H⟩ := legalisesG_new (ℓ := ℓ) Fl Mo
  obtain ⟨J₂, L⟩ := left
  refine ⟨J₁ + J₂, fun B l r T N i x F room h i6 ch p => ?_⟩
  have c1 : ((x + J₁ : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) := le_trans (by push_cast; omega) ch
  have c2 : ((x + J₂ : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) := le_trans (by push_cast; omega) ch
  obtain ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, q⟩ := H B l r T N i x F room (h.mono (by omega)) i6 c1 p
  refine ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, ?_⟩
  have G := L B l r T N i x F room (h.mono (by omega)) i6 c2 t l₁ q
  obtain ⟨r', T', σ, y, -, Dead, -, n⟩ := q
  exact n.geo i6 G

end KagomeFront

#print axioms KagomeFront.NewPath.tried
#print axioms KagomeFront.NewPath.given
#print axioms KagomeFront.NewPath.geo
#print axioms KagomeFront.legalisesG_geo
