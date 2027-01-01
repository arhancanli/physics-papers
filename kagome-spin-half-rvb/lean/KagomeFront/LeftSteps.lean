/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LeftOver

/-! # The procedure with the old right side, part 3: `Done1`, along the overshoot, motions.  Split of LeftSteps:  -/

namespace KagomeFront.Lf

open Cost

variable {n a o σ m y : ℕ} {P : Walk n} {g : ℤ} {w : Walk m} {Dead : ℤ × ℤ → Prop}

/-- a legal plan of cost at most `c`; like `Done`, but the run straight on at a tip may have one edge -/
def Done1 {n : ℕ} (P : Walk n) (g : ℤ) (a o : ℕ) (Dead : ℤ × ℤ → Prop) (σ : ℕ) (wt : List ℕ) (c : ℕ) : Prop :=
  ∃ m', ∃ w' : Walk m', ∃ y', Full P g a o Dead σ w' y' ∧ Clean P a o w' y' ∧
    ((P.D (y' - 1) < w'.D y' ∧ ∃ b t, Strokes w' y' (w'.D y') (b :: t) ∧ (∀ q ∈ t, 2 ≤ q) ∧ plan wt 0 b t ≤ c) ∨
      (P.D (y' - 1) = w'.D y' ∧ ∃ q t, Strokes w' y' (w'.D y') ((q + 1) :: t) ∧ 1 ≤ q ∧ (∀ p ∈ t, 2 ≤ p) ∧ ∀ z : Fin 6, 2 ≤ z.val → plan wt z q t ≤ c))

theorem Done.one {n a o σ c : ℕ} {g : ℤ} {P : Walk n} {Dead : ℤ × ℤ → Prop} {wt : List ℕ} (h : Done P g a o Dead σ wt c) : Done1 P g a o Dead σ wt c := by
  obtain ⟨m, w, y, F, C, h | ⟨e, q, t, A, q2, r⟩⟩ := h
  · exact ⟨m, w, y, F, C, Or.inl h⟩
  · exact ⟨m, w, y, F, C, Or.inr ⟨e, q, t, A, by omega, r⟩⟩

/-- **Along the overshoot**: the plan from the next node of the chain. -/
theorem Full.along (L : Lost P g a o Dead) (F : Full P g a o Dead σ w y) (cl : Clean P a o w y) {c : ℤ} (hc : P.D (y - 1) = c) (hw : w.D y = c) {q : ℕ} {t : List ℕ}
    (A : Strokes w y c (1 :: q :: t)) : 3 ≤ q ∧ ∃ w' : Walk m, Full P g a o Dead σ w' (y + 1) ∧ P.D y < w'.D (y + 1) ∧ Strokes w' (y + 1) (w'.D (y + 1)) (1 :: (q - 1) :: t) := by
  have C := L.toChain; have S := F.toSt
  have on := C.o_lt; have ay := S.a_lt; have yo := S.y_le; have ym := S.lt
  have goal := S.goal
  -- the corner of the chain
  have cy : P.D y = c - 1 := by
    have h := C.turns (y - 1) (by omega) (by omega)
    have := S.left
    rw [show y - 1 + 1 = y by omega] at h; omega
  have co : P.D (y - 1 + 1) = P.D (y - 1) - 1 := by rw [show y - 1 + 1 = y by omega, cy, hc]
  -- no node of the chain, and no dead node next to the front, on the plan
  have off : ∀ i, i ≤ o + 1 → ∀ j, y < j → j ≤ m → P.p i ≠ w.p j := fun i hi j j1 j2 h => by
    rcases Nat.lt_or_ge o i with h' | h'
    · obtain rfl : i = o + 1 := by omega
      have e := P.step o on
      rw [h] at e
      have d : Dead (w.p j) := by rw [e]; exact L.one
      exact F.alive j j1 j2 (by rw [e] at d ⊢; exact Reach.first _ d)
    · exact S.off i j h' j1 j2 h
  have offl : ∀ j, y < j → j ≤ m → P.p o + u (P.D o + 1) ≠ w.p j := fun j j1 j2 h => F.alive j j1 j2 (by rw [← h]; exact Reach.first _ L.left_)
  obtain ⟨-, -, q1, A1, A2⟩ := A
  have m2 : y + 1 + q ≤ m := by have := A2.sum; omega
  have w1 : w.p (y + 1) = P.p y + u c := by rw [w.step y ym, S.same_p y le_rfl, hw]
  have w2 : w.p (y + 2) = w.p (y + 1) + u (c - 1) := by rw [w.step (y + 1) (by omega), A1 (y + 1) le_rfl (by omega)]
  have p1 : P.p (y + 1) = P.p y + u (c - 1) := by rw [P.step y (by omega), cy]
  have w2' : w.p (y + 2) = P.p (y + 1) + u c := by rw [w2, w1, p1]; exact add_right_comm _ _ _
  have yo1 : y + 1 ≤ o := by
    by_contra h
    obtain rfl : y = o := by omega
    exact offl (y + 1) (by omega) (by omega) (by rw [w1, cy, sub_add_cancel])
  -- it goes straight on behind the corner
  have cy1 : P.D (y + 1) = c - 1 := by
    have h := C.turns y (by omega) (by omega)
    have h2 := L.two (y - 1) (by omega) (by omega) co
    rw [show y - 1 + 2 = y + 1 by omega, show y - 1 + 1 = y by omega] at h2
    have p2 := P.step (y + 1) (by omega)
    rcases h with h | h | h | h
    · omega
    · exact absurd h h2
    · exact absurd (by rw [p2, h, cy, w2', sub_add_cancel]) (off (y + 2) (by omega) (y + 2) (by omega) (by omega))
    · refine absurd ?_ (off (y + 2) (by omega) (y + 1) (by omega) (by omega))
      have v := (u_mid (P.p y) (c - 1)).1
      rw [show c - 1 + 2 = c + 1 by ring, sub_add_cancel] at v
      rw [p2, h, cy, w1, p1, show c - 1 + 2 = c + 1 by ring]; exact v
  have yo2 : y + 2 ≤ o := by
    by_contra h
    obtain rfl : o = y + 1 := by omega
    exact offl (y + 2) (by omega) (by omega) (by rw [w2', cy1, sub_add_cancel])
  have p2 : P.p (y + 2) = P.p (y + 1) + u (c - 1) := by rw [P.step (y + 1) (by omega), cy1]
  -- the target line is far
  have fa : ∀ i j, i ≤ o → j ≤ m → ∀ s : ℕ, w.p j = P.p i + u c → s ≤ 7 → j + s ≤ m := fun i j hi hj s h hs => by
    have f1 := C.far i hi
    have f2 := advance_u g c (P.p i)
    have f3 := adv_le_one g c
    have f4 := (w.lip g j (m - j) (by omega)).2
    rw [show j + (m - j) = m by omega, goal, h, f2] at f4
    omega
  have m7 := fa (y + 1) (y + 2) yo1 (by omega) 7 w2' le_rfl
  have q3 : 3 ≤ q := by
    by_contra h
    have nx : w.D (y + 1 + q) = c - 2 := by
      cases t with
      | nil => have : y + 1 + q = m := A2; exfalso; omega
      | cons q' t => have h1 := A2.1; rw [A2.2.1 _ le_rfl (by omega)]; ring
    rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl
    · refine off (y + 2) (by omega) (y + 3) (by omega) (by omega) ?_
      have v := (u_mid (P.p (y + 1)) (c - 2)).2
      rw [show c - 2 + 2 = c by ring, show c - 2 + 1 = c - 1 by ring] at v
      rw [w.step (y + 2) (by omega), show y + 2 = y + 1 + 1 by omega, nx, show y + 1 + 1 = y + 2 by omega, w2', p2]; exact v.symm
    · have w3 : w.p (y + 3) = P.p (y + 2) + u c := by
        rw [w.step (y + 2) (by omega), A1 (y + 2) (by omega) (by omega), w2', p2]; exact add_right_comm _ _ _
      have w4 : w.p (y + 4) = P.p (y + 2) + u (c - 1) := by
        have v := (u_mid (P.p (y + 2)) (c - 2)).2
        rw [show c - 2 + 2 = c by ring, show c - 2 + 1 = c - 1 by ring] at v
        rw [w.step (y + 3) (by omega), show y + 3 = y + 1 + 2 by omega, nx, show y + 1 + 2 = y + 3 by omega, w3]; exact v
      have h := C.turns (y + 1) (by omega) (by omega)
      have p3 := P.step (y + 2) (by omega)
      rw [show y + 1 + 1 = y + 2 by omega, cy1] at h
      rcases h with h | h | h | h
      · exact off (y + 3) (by omega) (y + 4) (by omega) (by omega) (by rw [p3, h, w4])
      · refine (cl (y + 4)).1 ⟨by omega, by omega, y + 1, by omega, by omega, by rw [show y + 1 + 1 = y + 2 by omega, h, cy1], ?_, fun h => by omega⟩
        rw [w4]; unfold Walk.fin; rw [cy1]
      · exact off (y + 3) (by omega) (y + 3) (by omega) (by omega) (by rw [p3, h, sub_add_cancel, w3])
      · refine off (y + 3) (by omega) (y + 2) (by omega) (by omega) ?_
        have v := (u_mid (P.p (y + 1)) (c - 1)).1
        rw [show c - 1 + 2 = c + 1 by ring, sub_add_cancel] at v
        rw [p3, h, w2', p2, show c - 1 + 2 = c + 1 by ring]; exact v
  refine ⟨q3, ?_⟩
  -- the new plan: only the node `y + 1` is another one
  let w' : Walk m :=
    { p := fun i => if i = y + 1 then P.p (y + 1) else w.p i
      D := fun i => if i = y then c - 1 else if i = y + 1 then c else w.D i
      step := fun i hi => by
        rcases Nat.lt_trichotomy i y with h | rfl | h
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact w.step i hi
        · rw [if_pos rfl, if_neg (by omega), if_pos rfl, S.same_p i le_rfl]; exact p1
        · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h'
          · rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl]; exact w2'
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact w.step i hi
      simple := fun i j hij hj => by
        by_cases h1 : i = y + 1
        · rw [if_pos h1, if_neg (by omega)]; exact S.off (y + 1) j yo1 (by omega) hj
        · rw [if_neg h1]
          by_cases h2 : j = y + 1
          · rw [if_pos h2, S.same_p i (by omega)]; exact P.simple i (y + 1) (by omega) (by omega)
          · rw [if_neg h2]; exact w.simple i j hij hj
      turn := fun i hi => by
        have t0 := w.turn i hi
        have t1 := A1 (y + 1 + 1) (by omega) (by omega)
        by_cases h1 : i + 1 = y
        · have e : w.D i = c := by rw [S.same_D i (by omega), ← hc]; congr 1; omega
          rw [if_pos h1, if_neg (by omega), if_neg (by omega), e]; omega
        · by_cases h2 : i = y
          · rw [if_neg h1, if_pos (by omega), if_pos h2]; omega
          · by_cases h3 : i = y + 1
            · rw [if_neg h1, if_neg (by omega), if_neg h2, if_pos h3, h3, t1]; omega
            · rw [if_neg h1, if_neg (by omega), if_neg h2, if_neg h3]; exact t0 }
  have ep : ∀ i, i ≠ y + 1 → w'.p i = w.p i := fun i h => if_neg h
  have ep1 : w'.p (y + 1) = P.p (y + 1) := if_pos rfl
  have eD : ∀ i, i ≠ y → i ≠ y + 1 → w'.D i = w.D i := fun i h h' => (if_neg h).trans (if_neg h')
  have eD0 : w'.D y = c - 1 := if_pos rfl
  have eD1 : w'.D (y + 1) = c := (if_neg (by omega)).trans (if_pos rfl)
  have St' : St P g a o σ w' (y + 1) :=
    { a_lt := by omega
      y_le := yo1
      lt := by omega
      same_p := fun i hi => by
        by_cases h : i = y + 1
        · rw [h, ep1]
        · rw [ep i h]; exact S.same_p i (by omega)
      same_D := fun i hi => by
        by_cases h : i = y
        · rw [h, eD0, cy]
        · rw [eD i h (by omega)]; exact S.same_D i (by omega)
      left := by rw [eD1, cy1]; omega
      off := fun i j h1 h2 h3 => by rw [ep j (by omega)]; exact S.off i j h1 (by omega) h3
      right := fun k k1 k2 => by
        by_cases h : k = y + 1
        · right; rw [h, eD1, eD _ (by omega) (by omega)]; exact A1 _ (by omega) (by omega)
        · rw [eD k (by omega) h, eD (k + 1) (by omega) (by omega)]; exact S.right k (by omega) k2
      last := fun k hk => by rw [eD k (by omega) (by omega)]; exact S.last k hk
      high := fun i hi => by
        rw [ep m (by omega)]
        by_cases h : i = y + 1
        · rw [h, ep1, goal]; have := C.far (y + 1) yo1; omega
        · rw [ep i h]; exact S.high i hi
      goal := by rw [ep m (by omega)]; exact goal
      short := by have := S.short; push_cast; omega
      side := by rw [ep m (by omega)]; exact S.side }
  refine ⟨w', { toSt := St', alive := fun j j1 j2 => ?_, rim := fun h => by omega, stub := fun k k1 k2 k3 j j1 j2 => ?_, own := fun _ h => ?_ }, by rw [eD1, cy]; omega, ?_⟩
  · rw [ep j (by omega)]; exact F.alive j (by omega) j2
  · rw [ep j (by omega)]; exact F.stub k k1 k2 k3 j (by omega) j2
  · exfalso; rw [Nat.add_sub_cancel, cy1, cy] at h; omega
  · rw [eD1]
    refine ⟨le_rfl, fun r r1 r2 => by rw [show r = y + 1 by omega]; exact eD1, by omega, fun r r1 r2 => ?_, ?_⟩
    · rw [eD r (by omega) (by omega)]; exact A1 r (by omega) (by omega)
    · rw [show y + 1 + 1 + (q - 1) = y + 1 + q by omega]
      exact A2.move rfl (fun κ hκ => eD _ (by omega) (by omega))

section
variable {φ : ℤ × ℤ → ℤ × ℤ} {δ : ℤ} {c : ℕ} {P' : Walk n} {w' : Walk m} {Dead' : ℤ × ℤ → Prop} {wt : List ℕ}

theorem Reach.uncarry (M : Motion φ δ) (H : Carried φ δ P P') (hD : ∀ q, Dead' (φ q) ↔ Dead q) {q' : ℤ × ℤ} (h : Reach P' (g + δ) a o Dead' q') : ∃ q, φ q = q' ∧ Reach P g a o Dead q := by
  induction h with
  | first e h =>
    have e1 : P'.p o + u e = φ (P.p o + u (e - δ)) := by rw [M.step, H.p, sub_add_cancel]
    exact ⟨_, e1.symm, Reach.first _ ((hD _).1 (by rw [← e1]; exact h))⟩
  | next q e h1 h2 h3 ih =>
    obtain ⟨r, rfl, hr⟩ := ih
    have e1 : φ r + u e = φ (r + u (e - δ)) := by rw [M.step, sub_add_cancel]
    exact ⟨_, e1.symm, Reach.next r _ hr (fun i hi h => h2 i hi (by rw [H.p, h])) ((hD _).1 (by rw [← e1]; exact h3))⟩
  | side z q h1 h2 h =>
    obtain ⟨r, r1, r2⟩ := h.uncarry M H
    exact ⟨r, r1, Reach.side z r h1 h2 r2⟩

theorem Full.carry (F : Full P g a o Dead σ w y) (M : Motion φ δ) (H : Carried φ δ P P') (K : Carried φ δ w w') (hD : ∀ q, Dead' (φ q) ↔ Dead q) : Full P' (g + δ) a o Dead' σ w' y where
  a_lt := F.a_lt
  y_le := F.y_le
  lt := F.lt
  same_p i hi := by rw [H.p, K.p, F.same_p i hi]
  same_D i hi := by rw [H.D, K.D, F.same_D i hi]
  left := by have := F.left; rw [H.D, K.D]; omega
  off i j h1 h2 h3 h := F.off i j h1 h2 h3 (M.inj _ _ ((H.p i).symm.trans (h.trans (K.p j))))
  right k h1 h2 := by have := F.right k h1 h2; rw [K.D (k + 1), K.D k]; omega
  last k hk := by rw [K.D, F.last k hk]
  high i hi := by have h1 := F.high i hi; have h2 := M.adv g (w.p i) (w.p m); rw [K.p i, K.p m]; omega
  goal := by have h1 := F.goal; have h2 := M.adv g (w.p m) (P.p n); rw [K.p m, H.p n]; omega
  short := by have h1 := F.short; have h2 := M.adv g (P.p a) (P.p n); rw [H.p a, H.p n]; omega
  side := by have h1 := F.side; have h2 := M.adv (g + 2) (P.p n) (w.p m); rw [K.p m, H.p n, show g + δ + 2 = g + 2 + δ by ring]; omega
  alive j h1 h2 h := by
    obtain ⟨q, h3, h4⟩ := h.uncarry M H hD
    rw [K.p] at h3
    rw [M.inj _ _ h3] at h4
    exact F.alive j h1 h2 h4
  rim h1 e h2 := by
    have e1 : P'.p o + u e = φ (P.p o + u (e - δ)) := by rw [M.step, H.p, sub_add_cancel]
    rw [e1] at h2 ⊢
    rcases F.rim h1 (e - δ) ((hD _).1 h2) with ⟨i, i1, i2⟩ | ⟨e', e2, e3, e4, e5⟩
    · exact Or.inl ⟨i, i1, by rw [H.p, i2]⟩
    · refine Or.inr ⟨e' + δ, ?_, by rw [H.D]; omega, by rw [H.D]; omega, by rw [K.D]; omega⟩
      have h3 := M.step 0 e'
      have h4 := M.step 0 (e - δ)
      rw [e2, h4, sub_add_cancel] at h3
      exact (add_left_cancel h3).symm
  stub k h1 h2 h3 j h4 h5 h := F.stub k h1 h2 (by rw [H.D k, H.D (k + 1)] at h3; omega) j h4 h5 (M.inj _ _ ((K.p j).symm.trans (h.trans (H.fin M k))))
  own h1 h2 j h3 h4 h := F.own (by rw [H.D, K.D] at h1; omega) (by rw [H.D y, H.D (y - 1)] at h2; omega) j h3 h4 (M.inj _ _ ((K.p j).symm.trans (h.trans (H.fin M _))))

/-- **The result of the procedure under a motion.** -/
theorem Done1.carry (h : Done1 P g a o Dead σ wt c) (M : Motion φ δ) (H : Carried φ δ P P') (hD : ∀ q, Dead' (φ q) ↔ Dead q) : Done1 P' (g + δ) a o Dead' σ wt c := by
  obtain ⟨m, w, y, F, C, h⟩ := h
  have K : Carried φ δ w (w.carry M) := ⟨fun _ => rfl, fun _ => rfl⟩
  refine ⟨m, w.carry M, y, F.carry M H K hD, C.carry M H K, ?_⟩
  rcases h with ⟨h1, b, t, A, h2⟩ | ⟨h1, q, t, A, h2⟩
  · exact Or.inl ⟨by rw [H.D, K.D]; omega, b, t, by rw [K.D]; exact A.carry K, h2⟩
  · exact Or.inr ⟨by rw [H.D, K.D, h1], q, t, by rw [K.D]; exact A.carry K, h2⟩

end

end KagomeFront.Lf
