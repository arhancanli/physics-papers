/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LegalStuck
import KagomeFront.Remaining

/-! # The new board

`Board.Fine`: what is true of the whole path of a board, chain and plan (Lemma 7.1): the invariant of the rule.  `Full.board`: a plan without contacts (Lemma 7.4) gives a new board with the same invariant, and
the old and the new board are in the relation `Renew`.  `Board.Fine.done`: with its cost in the form of the pictures.  `Walk.fin_ne`: the overshoots of a plan have different ends.
`Legalise`: the statement of Lemmas 7.3 and 7.4 between boards, with the bound on the cost that is needed. -/

namespace KagomeFront

open Cost Pic

/-- a walk that goes over the end of its overshoot at a right corner -/
def Walk.over {m : ℕ} (w : Walk m) (k : ℕ) (hk : k + 1 < m) (cr : w.D (k + 1) = w.D k - 1) (t2 : k + 2 < m → w.D (k + 2) = w.D (k + 1) ∨ w.D (k + 2) = w.D (k + 1) - 1)
    (free : ∀ i, i ≤ m → w.p i ≠ w.fin k) : Walk (m + 1) where
  p i := if i ≤ k + 1 then w.p i else if i = k + 2 then w.fin k else w.p (i - 1)
  D i := if i ≤ k then w.D i else if i = k + 1 then w.D k else if i = k + 2 then w.D k - 2 else w.D (i - 1)
  step i hi := by
    rcases (show i ≤ k ∨ i = k + 1 ∨ i = k + 2 ∨ k + 2 < i by omega) with h | rfl | rfl | h
    · rw [if_pos (by omega), if_pos (by omega), if_pos h]; exact w.step i (by omega)
    · rw [if_neg (by omega), if_pos rfl, if_pos le_rfl, if_neg (by omega), if_pos rfl]; rfl
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega), if_pos rfl, show k + 2 + 1 - 1 = k + 1 + 1 by omega, w.step (k + 1) hk, cr]
      have v := (u_mid (w.p (k + 1)) (w.D k - 2)).2
      rw [show w.D k - 2 + 2 = w.D k by ring, show w.D k - 2 + 1 = w.D k - 1 by ring] at v
      exact v.symm
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have := w.step (i - 1) (by omega)
      rwa [show i - 1 + 1 = i + 1 - 1 by omega] at this
  simple i j hij hj := by
    rcases (show i ≤ k + 1 ∨ i = k + 2 ∨ k + 2 < i by omega) with h | h | h
    · rw [if_pos h]
      rcases (show j ≤ k + 1 ∨ j = k + 2 ∨ k + 2 < j by omega) with h' | h' | h'
      · rw [if_pos h']; exact w.simple i j hij (by omega)
      · rw [if_neg (by omega), if_pos h']; exact free i (by omega)
      · rw [if_neg (by omega), if_neg (by omega)]; exact w.simple i (j - 1) (by omega) (by omega)
    · rw [if_neg (by omega), if_pos h, if_neg (by omega), if_neg (by omega)]; exact (free (j - 1) (by omega)).symm
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact w.simple (i - 1) (j - 1) (by omega) (by omega)
  turn i hi := by
    rcases (show i < k ∨ i = k ∨ i = k + 1 ∨ i = k + 2 ∨ k + 2 < i by omega) with h | rfl | rfl | rfl | h
    · rw [if_pos (by omega), if_pos (by omega)]; exact w.turn i (by omega)
    · rw [if_neg (by omega), if_pos rfl, if_pos le_rfl]; omega
    · rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl]; omega
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, show k + 2 + 1 - 1 = k + 2 by omega]
      rcases t2 (by omega) with h | h <;> omega
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have := w.turn (i - 1) (by omega)
      rwa [show i - 1 + 1 = i + 1 - 1 by omega] at this

/-- **The overshoots of a path with right corners only have different ends.** -/
theorem Walk.fin_ne {m : ℕ} (w : Walk m) (g : ℤ) {y : ℕ} (right : ∀ k, y ≤ k → k + 1 < m → w.D (k + 1) = w.D k ∨ w.D (k + 1) = w.D k - 1)
    (low : ∀ i, i ≤ m → advance g (w.p 0) ≤ advance g (w.p i)) (high : ∀ i, i ≤ m → advance g (w.p i) ≤ advance g (w.p m)) {k k' : ℕ} (h1 : y ≤ k) (h2 : k < k') (h3 : k' + 1 < m)
    (c1 : w.D (k + 1) = w.D k - 1) (c2 : w.D (k' + 1) = w.D k' - 1) (free : ∀ i, i ≤ m → w.p i ≠ w.fin k) (lx : advance g (w.p 0) ≤ advance g (w.fin k)) (hx : advance g (w.fin k) ≤ advance g (w.p m)) :
    w.fin k ≠ w.fin k' := by
  intro e
  have anti : ∀ j, k + 1 ≤ j → j < m → w.D j ≤ w.D k - 1 := fun j hj => by
    induction j, hj using Nat.le_induction with
    | base => intro _; exact c1.le
    | succ j hj ih => intro h; have := ih (by omega); rcases right j (by omega) h with r | r <;> omega
  have t2 : k + 2 < m → w.D (k + 2) = w.D (k + 1) ∨ w.D (k + 2) = w.D (k + 1) - 1 := fun h => right (k + 1) (by omega) h
  let v := w.over k (by omega) c1 t2 free
  have vp : ∀ i, v.p i = if i ≤ k + 1 then w.p i else if i = k + 2 then w.fin k else w.p (i - 1) := fun _ => rfl
  have vD : ∀ i, v.D i = if i ≤ k then w.D i else if i = k + 1 then w.D k else if i = k + 2 then w.D k - 2 else w.D (i - 1) := fun _ => rfl
  have pm : v.p (m + 1) = w.p m := by rw [vp, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
  have p0 : v.p 0 = w.p 0 := by rw [vp, if_pos (by omega)]
  have D1 : v.D (k + 1) = w.D k := by rw [vD, if_neg (by omega), if_pos rfl]
  have D2 : v.D (k' + 1 + 1) = w.D k' - 1 := by rw [vD, if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel, c2]
  have D3 : -2 ≤ w.D k' - v.D (k' + 1) ∧ w.D k' - v.D (k' + 1) ≤ 2 := by
    rw [vD, if_neg (by omega), if_neg (by omega)]
    split_ifs with h
    · have : w.D k' = w.D k - 1 := by rw [← c1]; congr 1; omega
      omega
    · rw [Nat.add_sub_cancel]; omega
  have key := return_single v g (fun i hi => by
      rw [p0, vp]; split_ifs
      · exact low i (by omega)
      · exact lx
      · exact low _ (by omega)) (fun i hi => by
      rw [pm, vp]; split_ifs
      · exact high i (by omega)
      · exact hx
      · exact high _ (by omega)) (A := k + 1) (Y := k' + 1) (by omega) (by omega) (e := w.D k') (by
      rw [vp, if_neg (by omega), if_pos rfl, vp, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel, e]; rfl) D3 (s := 6) (Or.inl ⟨rfl, by rw [D2]; omega⟩)
  rw [D1] at key
  have := anti k' (by omega) (by omega)
  omega

/-- a ray between two corners of a plan has at least two edges -/
theorem Strokes.two {m : ℕ} {w : Walk m} {l : List ℕ} : ∀ {s : ℕ} {d : ℤ}, Strokes w s d l → (∀ q ∈ l.tail, 2 ≤ q) → ∀ k, s ≤ k → k + 2 < m → w.D (k + 1) = w.D k - 1 → w.D (k + 2) ≠ w.D (k + 1) - 1 := by
  induction l with
  | nil => intro s d h _ k h1 h2; have : s = m := h; omega
  | cons q l ih =>
    intro s d A big k h1 h2 c1 c2
    obtain ⟨q1, A1, A2⟩ := A
    rcases Nat.lt_trichotomy (k + 1) (s + q) with h | h | h
    · rw [A1 (k + 1) (by omega) h, A1 k h1 (by omega)] at c1; omega
    · cases l with
      | nil => have : s + q = m := A2; omega
      | cons q' l =>
        have b := big q' (by simp)
        obtain ⟨-, B1, -⟩ := A2
        rw [B1 (k + 2) (by omega) (by omega), B1 (k + 1) (by omega) (by omega)] at c2; omega
    · exact ih A2 (fun x hx => big x (List.mem_of_mem_tail hx)) k (by omega) h2 c1 c2

/-- **The invariant**: the whole path of a board, chain and plan. -/
structure Board.Fine (B : Board) : Prop where
  a_lt : B.a < B.o
  /-- the base path begins behind all later nodes -/
  deep : ∀ i, B.a ≤ i → i ≤ B.n → advance B.g (B.Γ.p 0) + 1 ≤ advance B.g (B.Γ.p i)
  far : ∀ i, i < B.o → advance B.g (B.Γ.p i) + 8 ≤ advance B.g (B.Γ.p B.n)
  /-- right corners of 60 degrees, left corners of 60 or 120 degrees; in the plan right corners only (`Board.right`) -/
  turns : ∀ k, B.a ≤ k → k + 1 ≤ B.o → B.Γ.D (k + 1) = B.Γ.D k ∨ B.Γ.D (k + 1) = B.Γ.D k - 1 ∨ B.Γ.D (k + 1) = B.Γ.D k + 1 ∨ B.Γ.D (k + 1) = B.Γ.D k + 2
  /-- rays between two right corners have at least two edges -/
  two : ∀ k, B.a ≤ k → k + 2 < B.n → B.Γ.D (k + 1) = B.Γ.D k - 1 → B.Γ.D (k + 2) ≠ B.Γ.D (k + 1) - 1
  /-- the end of the older line at a corner is not on the path -/
  ends_ : ∀ k, B.a ≤ k → k + 1 < B.n → B.Γ.D (k + 1) ≠ B.Γ.D k → ∀ i, i ≤ B.n → B.Γ.p i ≠ B.Γ.fin k
  /-- and these ends are different -/
  ends_ne : ∀ k k', B.a ≤ k → k < k' → k' + 1 < B.n → B.Γ.D (k + 1) ≠ B.Γ.D k → B.Γ.D (k' + 1) ≠ B.Γ.D k' → B.Γ.fin k ≠ B.Γ.fin k'

theorem Board.Fine.tips {B : Board} (h : B.Fine) : B.TipsFree := fun k h1 h2 h3 => h.ends_ k (by have := h.a_lt; omega) h2 (by omega)

/-- **The new board.** -/
theorem Full.board {B : Board} (hB : B.Fine) {o' σ m y : ℕ} {w : Walk m} {Dead : ℤ × ℤ → Prop} (L : Lost B.Γ B.g B.a o' Dead) (o2 : o' ≤ B.o + 1) (F : Full B.Γ B.g B.a o' Dead σ w y)
    (cl : Clean B.Γ B.a o' w y) {l : List ℕ} (A : Strokes w y (w.D y) l) (big : ∀ q ∈ l.tail, 2 ≤ q) {ex : ℕ}
    (hz : (ex = 0 ∧ B.Γ.D (y - 1) < w.D y) ∨ (ex = 1 ∧ B.Γ.D (y - 1) = w.D y ∧ y + 1 < m ∧ w.D (y + 1) = w.D y)) :
    ∃ t : Board, t.g = B.g ∧ t.n = m ∧ t.a = B.a ∧ t.o = y + ex ∧ (∀ i, t.Γ.p i = w.p i) ∧ (∀ i, t.Γ.D i = w.D i) ∧ RenewAt B t y ∧ t.Fine := by
  have C := L.toChain; have S := F.toSt
  have ay := S.a_lt; have yo := S.y_le; have ym := S.lt; have on := C.o_lt; have a0 := B.a_pos
  have Dy : w.D (y - 1) = B.Γ.D (y - 1) := S.same_D _ (by omega)
  have ey : y - 1 + 1 = y := by omega
  have fold : ∀ k, k + 1 < y → w.fin k = B.Γ.fin k := fun k hk => by unfold Walk.fin; rw [S.same_p _ hk.le, S.same_D _ (by omega)]
  have fy : w.fin (y - 1) = B.Γ.fin (y - 1) := by unfold Walk.fin; rw [ey, S.same_p _ le_rfl, Dy]
  -- the old path goes straight on at `y`: the end of the line is its next node
  have fs : B.Γ.D y = B.Γ.D (y - 1) → B.Γ.fin (y - 1) = B.Γ.p (y + 1) := fun h => by unfold Walk.fin; rw [ey, B.Γ.step y (by omega), h]
  have fo : ∀ j, y < j → j ≤ m → B.Γ.p (y + 1) ≠ w.p j := fun j j1 j2 h => by
    rcases Nat.lt_or_ge y o' with h' | h'
    · exact S.off (y + 1) j h' j1 j2 h
    · obtain rfl : y = o' := by omega
      have d : Dead (B.Γ.p y + u (B.Γ.D y)) := L.one
      refine F.alive j j1 j2 ?_
      rw [← h, B.Γ.step y on]; exact Reach.first _ d
  have cP : ∀ k, B.a ≤ k → k + 1 ≤ o' → B.Γ.D (k + 1) ≠ B.Γ.D k → B.Γ.D k < B.Γ.D (k + 1) ∨ B.Γ.D (k + 1) = B.Γ.D k - 1 := fun k k1 k2 k3 => by
    rcases C.turns k k1 k2 with h | h | h | h <;> omega
  have x0 : ex = 1 → w.D (y + 1) = w.D y ∧ B.Γ.D (y - 1) = w.D y := fun h => by rcases hz with ⟨h', -⟩ | ⟨-, h1, -, h2⟩ <;> [omega; exact ⟨h2, h1⟩]
  have x1 : w.D (y - 1 + 1) ≠ w.D (y - 1) → ex = 0 ∧ B.Γ.D (y - 1) < w.D y := fun h => by
    rw [ey, Dy] at h
    rcases hz with h' | ⟨-, h1, -⟩
    · exact h'
    · exact absurd h1.symm h
  have ti := w.turn (y - 1) (by omega)
  rw [ey, Dy] at ti
  have rt : ∀ k, y ≤ k → k + 1 < m → w.D (k + 1) ≠ w.D k → w.D (k + 1) = w.D k - 1 := fun k k1 k2 k3 => by rcases S.right k k1 k2 with h | h <;> [exact absurd h k3; exact h]
  have base := S.base C
  let t : Board :=
    { g := B.g, n := m, a := B.a, o := y + ex, Γ := w, a_pos := a0, a_le := by omega
      o_lt := by rcases hz with ⟨rfl, -⟩ | ⟨rfl, -, h, -⟩ <;> omega
      right := fun k k1 k2 => S.right k (by omega) k2, last := S.last, target := S.high, base := base
      slit := fun i hi => by rw [S.same_p i (by omega), S.same_p B.a (by omega)]; exact B.slit i hi }
  have ex1 : ex ≤ 1 := by rcases hz with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  refine ⟨t, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, ⟨by omega, by omega, ay.le, rfl, by change y ≤ y + ex; omega, by change y + ex ≤ y + 1; omega, S.same_p, S.same_D, S.right, S.goal, S.side⟩, ?_⟩
  refine ⟨by change B.a < y + ex; omega, fun i i1 i2 => ?_, fun i i1 => ?_, fun k k1 k2 => ?_, fun k k1 k2 c1 c2 => ?_, fun k k1 k2 k3 i i1 => ?_, fun k k' k1 k2 k3 c1 c2 => ?_⟩
  · change advance B.g (w.p 0) + 1 ≤ advance B.g (w.p i)
    change B.a ≤ i at i1; change i ≤ m at i2
    rw [S.p0 C]
    rcases Nat.lt_or_ge y i with h | h
    · have h1 := S.ahead C h.le i2
      have h2 := L.deep B.a le_rfl (by omega)
      have h3 : (y : ℤ) < i := by exact_mod_cast h
      omega
    · rw [S.same_p i h]; exact L.deep i i1 (by omega)
  · change i < y + ex at i1
    change advance B.g (w.p i) + 8 ≤ advance B.g (w.p m)
    rw [S.goal, S.same_p i (by omega)]; exact C.far i (by omega)
  · change B.a ≤ k at k1; change k + 1 ≤ y + ex at k2
    change w.D (k + 1) = w.D k ∨ w.D (k + 1) = w.D k - 1 ∨ w.D (k + 1) = w.D k + 1 ∨ w.D (k + 1) = w.D k + 2
    rcases (show k + 1 < y ∨ k = y - 1 ∨ k = y by omega) with h | rfl | rfl
    · rw [S.same_D _ h, S.same_D _ (by omega)]; exact C.turns k k1 (by omega)
    · rw [ey, Dy]; rcases hz with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega
    · exact Or.inl (x0 (by omega)).1
  · change B.a ≤ k at k1; change k + 2 < m at k2
    change w.D (k + 1) = w.D k - 1 at c1; change w.D (k + 2) = w.D (k + 1) - 1 at c2
    rcases (show k + 2 < y ∨ k + 2 = y ∨ k = y - 1 ∨ y ≤ k by omega) with h | h | rfl | h
    · rw [S.same_D _ (by omega), S.same_D _ (by omega)] at c1
      rw [S.same_D _ h, S.same_D _ (by omega)] at c2
      exact L.two k k1 (by omega) c1 c2
    · rw [show k + 1 = y - 1 by omega, Dy, h] at c2
      rcases hz with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega
    · rw [ey, Dy] at c1; rcases hz with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega
    · exact A.two big k h k2 c1 c2
  · change B.a ≤ k at k1; change k + 1 < m at k2; change i ≤ m at i1
    change w.D (k + 1) ≠ w.D k at k3
    change w.p i ≠ w.fin k
    rcases (show k + 1 < y ∨ k = y - 1 ∨ y ≤ k by omega) with h | rfl | h
    · rw [S.same_D _ h, S.same_D _ (by omega)] at k3
      rw [fold k h]
      rcases Nat.lt_or_ge y i with h' | h'
      · rcases cP k k1 (by omega) k3 with c | c
        · exact F.stub k k1 (by omega) c i h' i1
        · exact fun e => (cl i).1 ⟨h', i1, k, k1, by omega, c, e, fun _ h => by omega⟩
      · rw [S.same_p i h']; exact L.ends_ k k1 (by omega) k3 i (by omega)
    · obtain ⟨-, lf⟩ := x1 k3
      rw [fy]
      by_cases s : B.Γ.D y = B.Γ.D (y - 1)
      · rw [fs s]
        rcases Nat.lt_or_ge y i with h' | h'
        · exact (fo i h' i1).symm
        · rw [S.same_p i h']; exact B.Γ.simple _ _ (by omega) (by omega)
      · have s' : B.Γ.D (y - 1 + 1) ≠ B.Γ.D (y - 1) := by rwa [ey]
        rcases Nat.lt_or_ge y i with h' | h'
        · rcases cP _ k1 (by omega) s' with c | c
          · exact F.stub _ k1 (by omega) c i h' i1
          · exact F.own lf (by rwa [ey] at c) i h' i1
        · rw [S.same_p i h']; exact L.ends_ _ k1 (by omega) s' i (by omega)
    · exact F.tips_free L cl h k2 (rt k h k2 k3) i i1
  · change B.a ≤ k at k1; change k' + 1 < m at k3
    change w.D (k + 1) ≠ w.D k at c1; change w.D (k' + 1) ≠ w.D k' at c2
    change w.fin k ≠ w.fin k'
    rcases (show k' + 1 < y ∨ k' = y - 1 ∨ y ≤ k' by omega) with h | rfl | h
    · rw [S.same_D _ h, S.same_D _ (by omega)] at c2
      rw [S.same_D _ (by omega), S.same_D _ (by omega)] at c1
      rw [fold k (by omega), fold k' h]; exact L.ends_ne k k' k1 k2 (by omega) c1 c2
    · rw [S.same_D _ (by omega), S.same_D _ (by omega)] at c1
      rw [fold k (by omega), fy]
      by_cases s : B.Γ.D y = B.Γ.D (y - 1)
      · rw [fs s]; exact (hB.ends_ k k1 (by omega) c1 _ (by omega)).symm
      · exact L.ends_ne k _ k1 k2 (by omega) c1 (by rwa [ey])
    · have r' := rt k' h k3 c2
      obtain ⟨o3, o4⟩ := F.over_alive L cl h k3 r'
      rcases (show k + 1 < y ∨ k = y - 1 ∨ y ≤ k by omega) with h' | rfl | h'
      · rw [S.same_D _ h', S.same_D _ (by omega)] at c1
        rw [fold k h']; exact (o4 k k1 (by omega) (cP k k1 (by omega) c1)).symm
      · rw [fy]
        by_cases s : B.Γ.D y = B.Γ.D (y - 1)
        · rw [fs s]
          rcases Nat.lt_or_ge y o' with q | q
          · exact fun e => (cl (k' + 1)).2 ⟨by omega, k3, by rw [Nat.add_sub_cancel]; exact r', Or.inl ⟨y + 1, q, by rw [Nat.add_sub_cancel]; exact e⟩⟩
          · obtain rfl : y = o' := by omega
            have d : Dead (B.Γ.p y + u (B.Γ.D y)) := L.one
            intro e
            refine o3 ?_
            change Reach B.Γ y Dead (w.fin k')
            rw [← e, B.Γ.step y on]; exact Reach.first _ d
        · exact (o4 _ k1 (by omega) (cP _ k1 (by omega) (by rwa [ey]))).symm
      · have b1 := S.ahead C (show y ≤ k + 1 by omega) (by omega)
        have b2 := L.deep B.a le_rfl (by omega)
        have b3 : (y : ℤ) ≤ (k + 1 : ℕ) := by exact_mod_cast (show y ≤ k + 1 by omega)
        have r := rt k h' (by omega) c1
        have b4 := S.behind C h' (by omega) (fun h => by have := S.ge_g C (show y ≤ k + 1 by omega) (by omega); omega)
        have b5 := advance_u B.g (w.D k) (w.p (k + 1))
        have b6 := adv_ge B.g (w.D k)
        have b7 := adv_le_one B.g (w.D k)
        exact w.fin_ne B.g S.right base (S.target C) h' k2 k3 r r' (F.tips_free L cl h' (by omega) r) (by rw [S.p0 C]; unfold Walk.fin; omega) (by unfold Walk.fin; omega)

end KagomeFront
