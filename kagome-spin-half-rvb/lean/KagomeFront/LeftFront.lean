/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LeftPath

/-! # The new plan does not start at the front of a straight chain

`Board.front_dead`: the three nodes at 0, 60, 120 degrees in front of the lost edge are dead, by the table of dead nodes (kernel), for both tables (`Board.dead`, `Board.deadB`).  **`NewPath.front`**: field `front` of `GeoFive`, but for ONE form: step `i = 3, 4, 5`, straight chain,
start at the OLD front by 120 degrees.  `GeoTables`: what is left then: this form and the four statements about windows.  **`legalisesG_tables`**. -/

namespace KagomeFront

open Pic

/-- the frame of the front -/
theorem Board.frame (B : Board) (q : ℤ × ℤ) (e : ℤ) : turnV (B.Γ.D B.o) (q + u (B.Γ.D B.o + e) - B.Γ.p B.o) = turnV (B.Γ.D B.o) (q - B.Γ.p B.o) + u e := by
  have s : turnV (B.Γ.D B.o) (q + u (B.Γ.D B.o + e) - B.Γ.p B.o) + 0 = turnV (B.Γ.D B.o) (q - B.Γ.p B.o) + 0 + u (B.Γ.D B.o + e + -(B.Γ.D B.o)) :=
    (motion (B.Γ.D B.o) (B.Γ.p B.o) 0).step q (B.Γ.D B.o + e)
  rwa [add_zero, add_zero, show B.Γ.D B.o + e + -(B.Γ.D B.o) = e by ring] at s

theorem dead_three : ∀ c < 4, ∀ i < 6, (3 ≤ i ∨ 1 ≤ c) → ∀ e < 3, Pic.dead c i ((((i / 3 : ℕ) : ℤ), 0) + u (e : ℕ)) = true := by decide +kernel
theorem u_three : ∀ e < 3, -1 ≤ (u (e : ℕ)).1 ∧ 0 ≤ (u (e : ℕ)).1 + (u (e : ℕ)).2 ∧ (u (e : ℕ)).1 + (u (e : ℕ)).2 ≤ 1 ∧ (u (e : ℕ)).2 ≤ 1 := by decide

/-- **the nodes in front of the lost edge are dead** -/
theorem Board.front_dead {B : Board} (ao : B.a < B.o) {r T N K i : ℕ} (i6 : i < 6) (C : B.Cls r T N) (st : 3 ≤ i ∨ B.Γ.D B.o = B.Γ.D (B.o - 1)) {Dead : ℤ × ℤ → Prop}
    (hD : Dead = B.dead T N i ∨ Dead = B.deadB r K i) {e : ℕ} (e3 : e < 3) : Dead (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o + (e : ℕ))) := by
  have on := B.o_lt
  have hr : 3 ≤ i ∨ 1 ≤ r := st.imp_right fun s => by
    rcases C with ⟨-, C⟩ | ⟨C, -⟩
    · by_contra h
      have r0 : r = 0 := by omega
      have c := C.corner
      rw [r0] at c
      exact c (by change B.Γ.D (B.o - 1 - 0) - B.Γ.D B.o = 0; rw [Nat.sub_zero, s, sub_self])
    · omega
  have hN : N = min r 3 := by
    rcases C with ⟨-, C⟩ | ⟨-, -, -, C⟩
    exacts [C.N, C]
  have v0 : turnV (B.Γ.D B.o) (B.Γ.p (B.o + i / 3) - B.Γ.p B.o) = (((i / 3 : ℕ) : ℤ), 0) := by
    rcases (show i / 3 = 0 ∨ i / 3 = 1 by omega) with h | h
    · rw [h]; exact B.turned_front
    · have f := B.frame (B.Γ.p B.o) 0
      rw [add_zero, ← B.Γ.step B.o on, show turnV (B.Γ.D B.o) (B.Γ.p B.o - B.Γ.p B.o) = (0, 0) from B.turned_front] at f
      rw [h, f]; decide
  have v1 := B.frame (B.Γ.p (B.o + i / 3)) ((e : ℕ) : ℤ)
  rw [v0] at v1
  rcases hD with rfl | rfl
  · change Pic.dead (if T = 1 then N else 3) i (turnV (B.Γ.D B.o) (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o + (e : ℕ)) - B.Γ.p B.o)) = true
    rw [v1]
    exact dead_three _ (by split_ifs <;> omega) i i6 (hr.imp_right fun h => by split_ifs <;> omega) e e3
  · change DeadW B.back (B.o - B.a) r K i (turnV (B.Γ.D B.o) (B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o + (e : ℕ)) - B.Γ.p B.o))
    rw [v1]
    obtain ⟨x1, x2, x3, x4⟩ := u_three e e3
    have m1 : (1 : ℤ) ≤ (r : ℤ) + (i / 3 : ℕ) := by rcases hr with h | h <;> omega
    refine ⟨dead_three 3 (by norm_num) i i6 (Or.inr (by norm_num)) e e3, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · change Behind (B.back r) ((r : ℤ) + (i / 3 : ℕ)) (((i / 3 : ℕ) : ℤ) + (u (e : ℕ)).1 - (i / 3 : ℕ), 0 + (u (e : ℕ)).2) at h
      unfold Behind at h
      split_ifs at h <;> (dsimp only at h; omega)
    · have h : (2 : ℤ) ≤ 0 + (u (e : ℕ)).2 := h.1
      omega
    · have h : (3 : ℤ) ≤ ((i / 3 : ℕ) : ℤ) + (u (e : ℕ)).1 - (i / 3 : ℕ) + (0 + (u (e : ℕ)).2) := h.2.1
      omega

variable {B t : Board} {i σ y : ℕ} {Dead : ℤ × ℤ → Prop}

/-- **field `front`**, but for a start by 120 degrees at the old front of a straight chain after a loss of the second edge -/
theorem NewPath.front (h : NewPath B t (B.o + i / 3) σ Dead y) (Fi : B.Fine) (i6 : i < 6) {r T N K : ℕ} (C : B.Cls r T N) (hD : Dead = B.dead T N i ∨ Dead = B.deadB r K i)
    (no : 3 ≤ i → B.Γ.D B.o = B.Γ.D (B.o - 1) → t.o = B.o → t.Γ.D t.o ≠ B.Γ.D B.o + 2) : ∀ y', RenewAt B t y' → y' < B.o ∨ y' = B.o ∧ B.Γ.D B.o ≠ B.Γ.D (B.o - 1) := by
  have F := h.full
  have ay := F.a_lt; have yo := F.y_le; have R := h.renew; have ym := F.lt; have lf := F.left
  have on' : B.o + i / 3 < B.n := h.lost.o_lt
  have ao := Fi.a_lt
  have hit : ∀ e : ℕ, e < 3 → (3 ≤ i ∨ B.Γ.D B.o = B.Γ.D (B.o - 1)) → t.Γ.p (y + 1) ≠ B.Γ.p (B.o + i / 3) + u (B.Γ.D B.o + (e : ℕ)) := fun e e3 s q =>
    F.alive (y + 1) (by omega) (by omega) (by rw [q]; exact Reach.first _ (B.front_dead ao i6 C s hD e3))
  have st := t.Γ.step y ym
  rw [R.p y le_rfl] at st
  have tn := t.Γ.turn (y - 1) (by omega)
  rw [show y - 1 + 1 = y by omega, R.D (y - 1) (by omega)] at tn
  have main : y < B.o ∨ y = B.o ∧ B.Γ.D B.o ≠ B.Γ.D (B.o - 1) := by
    by_contra c
    push_neg at c
    obtain ⟨c1, c2⟩ := c
    by_cases top : y = B.o + i / 3
    · have s : 3 ≤ i ∨ B.Γ.D B.o = B.Γ.D (B.o - 1) := by
        rcases Nat.lt_or_ge i 3 with k | k
        · exact Or.inr (c2 (by omega))
        · exact Or.inl k
      have d1 : B.Γ.D (y - 1) = B.Γ.D B.o ∧ B.Γ.D B.o ≤ B.Γ.D y + 1 := by
        rcases Nat.lt_or_ge i 3 with k | k
        · have e : y = B.o := by omega
          rw [e, ← c2 e]; exact ⟨rfl, by omega⟩
        · have e : y = B.o + 1 := by omega
          rw [e, Nat.add_sub_cancel]
          refine ⟨rfl, ?_⟩
          rcases B.right B.o le_rfl (by omega) with q | q <;> omega
      rw [d1.1] at tn
      obtain ⟨e, e3, he⟩ : ∃ e : ℕ, e < 3 ∧ t.Γ.D y = B.Γ.D B.o + (e : ℕ) := ⟨(t.Γ.D y - B.Γ.D B.o).toNat, by omega, by omega⟩
      exact hit e e3 s (by rw [st, he, ← top])
    · have e : y = B.o := by omega
      have i3 : 3 ≤ i := by omega
      have s := c2 e
      rw [e, ← s] at tn
      rw [e] at lf st
      rcases (show t.Γ.D B.o = B.Γ.D B.o + 1 ∨ t.Γ.D B.o = B.Γ.D B.o + 2 by omega) with q | q
      · refine hit 2 (by norm_num) (Or.inl i3) ?_
        rw [e, st, q, show B.o + i / 3 = B.o + 1 by omega, B.Γ.step B.o B.o_lt]
        exact (u_mid (B.Γ.p B.o) (B.Γ.D B.o)).1.symm
      · rcases h.start with ⟨o1, -⟩ | ⟨-, o2, -⟩
        · have oo : t.o = B.o := by omega
          exact no i3 s oo (by rw [oo]; exact q)
        · rw [e, q, ← s] at o2; omega
  intro y' R'
  have le : y' ≤ y := by
    by_contra c
    have := R'.D y (by omega)
    omega
  rcases le.lt_or_eq with c | rfl
  · left; rcases main with k | ⟨k, -⟩ <;> omega
  · exact main

/-- **What is left of `Geo`**: one form of a start and four statements about windows -/
structure GeoTables (B t : Board) (i : ℕ) : Prop where
  /-- after a loss of the second edge no start by 120 degrees at the old front of a straight chain (the front itself is dead) -/
  back : 3 ≤ i → B.Γ.D B.o = B.Γ.D (B.o - 1) → t.o = B.o → t.Γ.D t.o ≠ B.Γ.D B.o + 2
  kept : ∀ s ∈ t.chainCut, (B.bare i).Kept (B.stepAt i) s
  whole : t.Γ.D t.o = t.Γ.D (t.o - 1) + 2 → (∀ s ∈ Win.fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∈ B.chainCut ∧ (B.bare i).Kept (B.stepAt i) s) ∨
    ∀ s ∈ Win.fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∉ B.chainCut ∧ ¬ B.Given s ∧ ∀ v ∈ B.steps i, s ≠ Win.stp v.1 v.2
  new : ∀ X d, t.Plans X d → ¬ B.Right (X + Win.U d) ∧ ∀ j, j < 3 → (B.bare i).Apart (B.stepAt i) (own X d j) (Win.org X d j, d)
  other : ∀ X d, d < 6 → ¬ t.Right X → ¬ t.Right (X + Win.U d) → ¬ t.ChainEdge X d → ∀ j, j < 3 → (B.bare i).Apart (B.stepAt i) (own X d j) (Win.org X d j, d)

/-- **`LegalisesG ℓ QGeo` from `GeoTables`**, for every line -/
theorem legalisesG_tables {ℓ : Pic.Gen.Line} (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) (tables : ∃ J : ℕ, ∀ (B : Board) (l : List ℕ) (r T N i x : ℕ), B.Fine → 9 ≤ B.rr → B.GoodL ℓ l r T N J → i < 6 →
    ((x + J : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) → ∀ (t : Board) (l' : List ℕ), QLeft B l N i t l' → GeoTables B t i) : LegalisesG ℓ QGeo := by
  obtain ⟨J, L⟩ := tables
  refine legalisesG_five Fl Mo ⟨J, fun B l r T N i x F room h i6 ch t l' q => ?_⟩
  have G := L B l r T N i x F room h i6 ch t l' q
  obtain ⟨⟨r', T', σ, y, C, Dead, hD, n⟩, -⟩ := q
  exact ⟨n.front F i6 C hD G.back, G.kept, G.whole, G.new, G.other⟩

end KagomeFront

#print axioms KagomeFront.Board.front_dead
#print axioms KagomeFront.NewPath.front
#print axioms KagomeFront.legalisesG_tables
