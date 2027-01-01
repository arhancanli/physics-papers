/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Raise4Up
import KagomeFront.RaiseOne
import KagomeFront.LeftSide

/-! # The raise 3 to 4: passage of the right side over the column `x = 0`

`p_(q₀) = (0, y₀)` is the LAST node of the old path on the column `x = 0`; base path of the new board: this column from above.  The old proof used "the chain enters `x < 0` only once"; that is FALSE (S-curves).  What replaces it:
* **`below`: no node of the old path lies on the column below `p_(q₀)`.**  Proof.  Let `p_i`, `i < q₀`, be the highest one.  Follow the path up to `p_i`, then go straight up the free column: this hits `p_(q₀)` from below.  `hit_numbers` (winding number of a simple path): the direction `e` of this run is within 2 of `D(q₀)`, which is 2 or 3, so `e = 1`; `D(i) ≥ 2` (tag 2 at `x ≤ 0`), so the run leaves the path to the right and `e > D(q₀ - 1) ≥ 2`.  Contradiction.
* `not_below`: no node of the column below `p_(q₀)` is right of the old board: go up to `p_(q₀) + u(4)`, which lies in the left fan of `p_(q₀)`.
* `col`, `side`: a node of the column `x = -1` above `y₀`, off the new path, is right of the new board: go up beside the base path; where the new path touches it, `pairW` gives the directions there, and the next node lies in the right fan.
* `erased`: every erased node with `x ≤ -1` is right of the new board: each arc of the erased chain begins beside the base path.
* `grow`: `Board.carry` with `L = {x ≥ 0}`. `tip`: no end of the new chain on the column is right of the old board: above `y₀` it would lie on the new base path, against `Fine.ends_`.
Tested before. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

theorem u4xy : u 4 = ((0 : ℤ), (-1 : ℤ)) := by rw [u_dir6]; decide
theorem u3xy : u 3 = ((-1 : ℤ), (0 : ℤ)) := by rw [u_dir6]; decide
theorem u_up {e : ℤ} (h : (e - 1) % 6 = 0) : u e = ((0 : ℤ), (1 : ℤ)) := (u_congr h).trans uOne

theorem ku_up {e : ℤ} (h : (e - 1) % 6 = 0) (P : ℤ × ℤ) : ∀ j : ℕ, P + ku j e = (P.1, P.2 + (j : ℤ))
  | 0 => by rw [ku_zero]; exact Prod.ext rfl (by change P.2 = P.2 + ((0 : ℕ) : ℤ); simp)
  | j + 1 => by
    rw [← ku_succ, ku_up h P j, u_up h]
    exact Prod.ext (by change P.1 + 0 = P.1; omega) (by change P.2 + (j : ℤ) + 1 = P.2 + ((j + 1 : ℕ) : ℤ); push_cast; ring)

/-- a walk with a straight run at its end -/
theorem Walk.run {m : ℕ} (W : Walk m) (m1 : 1 ≤ m) (e : ℤ) (t1 : -2 ≤ e - W.D (m - 1) ∧ e - W.D (m - 1) ≤ 2) (s : ℕ) (new : ∀ j, 1 ≤ j → j ≤ s → ∀ i, i ≤ m → W.p i ≠ W.p m + ku j e) :
    ∃ V : Walk (m + s), (∀ i, i ≤ m → V.p i = W.p i) ∧ (∀ i, i < m → V.D i = W.D i) ∧ (∀ j, V.p (m + j) = W.p m + ku j e) ∧ ∀ j, V.D (m + j) = e := by
  obtain ⟨P, P1, P2⟩ : ∃ P : ℕ → ℤ × ℤ, (∀ i, i ≤ m → P i = W.p i) ∧ ∀ j, P (m + j) = W.p m + ku j e :=
    ⟨fun i => if i ≤ m then W.p i else W.p m + ku (i - m) e, fun i hi => if_pos hi, fun j => by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · rw [ku_zero, Nat.add_zero]; exact if_pos le_rfl
      · change (if m + j ≤ m then W.p (m + j) else W.p m + ku (m + j - m) e) = _
        rw [if_neg (by omega), Nat.add_sub_cancel_left]⟩
  obtain ⟨D, D1, D2⟩ : ∃ D : ℕ → ℤ, (∀ i, i < m → D i = W.D i) ∧ ∀ i, m ≤ i → D i = e := ⟨fun i => if i < m then W.D i else e, fun i hi => if_pos hi, fun i hi => if_neg (by omega)⟩
  refine ⟨⟨P, D, fun i hi => ?_, fun i j hij hj => ?_, fun i hi => ?_⟩, P1, D1, P2, fun j => D2 _ (by omega)⟩
  · rcases Nat.lt_or_ge i m with h | h
    · rw [P1 _ h, P1 _ h.le, D1 _ h]; exact W.step i h
    · obtain ⟨j, rfl⟩ : ∃ j, i = m + j := ⟨i - m, by omega⟩
      rw [show m + j + 1 = m + (j + 1) by omega, P2, P2, D2 _ (by omega), ku_succ]
  · rcases Nat.lt_or_ge m j with h | h
    · obtain ⟨j', rfl⟩ : ∃ j', j = m + j' := ⟨j - m, by omega⟩
      rw [P2]
      rcases Nat.lt_or_ge m i with h' | h'
      · obtain ⟨i', rfl⟩ : ∃ i', i = m + i' := ⟨i - m, by omega⟩
        rw [P2]; intro q; have := ku_inj q; omega
      · rw [P1 _ h']; exact new j' (by omega) (by omega) i h'
    · rw [P1 _ h, P1 _ (by omega)]; exact W.simple i j hij h
  · rcases Nat.lt_or_ge (i + 1) m with h | h
    · rw [D1 _ h, D1 _ (by omega)]; exact W.turn i h
    · rw [D2 _ h]
      rcases Nat.lt_or_ge i m with h' | h'
      · rw [D1 _ h', show i = m - 1 by omega]; exact t1
      · rw [D2 _ h']; omega

/-- **the two boards of the raise 3 to 4, near the column** -/
structure Col4 (N : ℤ) (B t : Board) (q₀ f z c Z : ℕ) : Prop where
  up4 : Up4 B t q₀ f z c Z
  g3 : B.g = 3
  F : B.Fine
  Ft : t.Fine
  x0 : (B.Γ.p q₀).1 = 0
  y1 : 1 ≤ (B.Γ.p q₀).2
  /-- `q₀` is the last node on the column -/
  west : ∀ i, q₀ < i → i ≤ B.n → (B.Γ.p i).1 ≤ -1
  foot : ∀ i, i ≤ B.a → 2 ≤ (B.Γ.p i).1
  /-- a chain edge with an end at `x ≤ 0` was cut in the phases 2 or 3 -/
  up : ∀ i, B.a ≤ i → i < B.o → (B.Γ.p i).1 ≤ 0 ∨ (B.Γ.p (i + 1)).1 ≤ 0 → 2 ≤ B.Γ.D i
  dir : B.Γ.D q₀ ≤ 3
  q : ∀ i, i ≤ t.a → t.Γ.p i = ((0 : ℤ), (B.Γ.p q₀).2 + ((t.a : ℤ) - i))
  Dt : ∀ i, i < t.a → t.Γ.D i = 4
  strip : ∀ v, Bd N v → advance t.g (t.Γ.p 0) ≤ advance t.g v ∧ advance t.g v ≤ advance t.g (t.Γ.p t.n)
  tall : N + 2 ≤ t.a
  size : ∀ i, B.a ≤ i → i ≤ B.o → Bd (N - 1) (B.Γ.p i)

namespace Col4
variable {N : ℤ} {B t : Board} {q₀ f z c Z : ℕ}

theorem A3 (v : ℤ × ℤ) : advance 3 v = -v.1 := (adv_xy v).2.2.2.1
theorem A4 (v : ℤ × ℤ) : advance 4 v = -v.1 - v.2 := (adv_xy v).2.2.2.2.1

theorem last (H : Col4 N B t q₀ f z c Z) : 2 ≤ B.Γ.D (q₀ - 1) := by
  have ab := H.up4.ab; have af := H.up4.af; have fo := H.up4.fo
  exact H.up (q₀ - 1) (by omega) (by omega) (Or.inr (by rw [show q₀ - 1 + 1 = q₀ by omega]; exact H.x0.le))

/-- **no node of the old path lies on the column below its last node there** -/
theorem below (H : Col4 N B t q₀ f z c Z) {i₁ : ℕ} (hi₁ : i₁ ≤ B.n) (x₁ : (B.Γ.p i₁).1 = 0) (y₁ : (B.Γ.p i₁).2 < (B.Γ.p q₀).2) : False := by
  classical
  have ab := H.up4.ab; have af := H.up4.af; have fo := H.up4.fo; have on := B.o_lt; have a0 := B.a_pos; have hx0 := H.x0
  have iq : ∀ i, i ≤ B.n → (B.Γ.p i).1 = 0 → (B.Γ.p i).2 < (B.Γ.p q₀).2 → B.a < i ∧ i < q₀ := fun i hi x y => by
    refine ⟨?_, ?_⟩
    · by_contra h; have := H.foot i (by omega); omega
    · by_contra h
      rcases Nat.eq_or_lt_of_le (not_lt.1 h) with e | e
      · rw [← e] at y; exact lt_irrefl _ y
      · have := H.west i e hi; omega
  obtain ⟨i, hi, top⟩ := ((Finset.range q₀).filter fun i => (B.Γ.p i).1 = 0 ∧ (B.Γ.p i).2 < (B.Γ.p q₀).2).exists_max_image (fun i => (B.Γ.p i).2) ⟨i₁, Finset.mem_filter.2 ⟨Finset.mem_range.2 (iq i₁ hi₁ x₁ y₁).2, x₁, y₁⟩⟩
  obtain ⟨hi, x, y⟩ := Finset.mem_filter.1 hi
  have hi := Finset.mem_range.1 hi
  have free : ∀ l, l ≤ B.n → ∀ Y, (B.Γ.p i).2 < Y → Y < (B.Γ.p q₀).2 → B.Γ.p l ≠ ((0 : ℤ), Y) := fun l hl Y h1 h2 e => by
    have e1 : (B.Γ.p l).1 = 0 := congrArg Prod.fst e
    have e2 : (B.Γ.p l).2 = Y := congrArg Prod.snd e
    have m : (B.Γ.p l).2 ≤ (B.Γ.p i).2 := top l (Finset.mem_filter.2 ⟨Finset.mem_range.2 (iq l hl e1 (by omega)).2, e1, by omega⟩)
    omega
  have ai := (iq i (by omega) x y).1
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = (B.Γ.p q₀).2 - 1 - (B.Γ.p i).2 := ⟨((B.Γ.p q₀).2 - 1 - (B.Γ.p i).2).toNat, Int.toNat_of_nonneg (by omega)⟩
  have nx : ∀ v : ℤ × ℤ, v.1 = 0 → v + ((0 : ℤ), (1 : ℤ)) = ((0 : ℤ), v.2 + 1) := fun v hv => Prod.ext (by change v.1 + 0 = 0; omega) rfl
  have tt : s = 0 → ((0 : ℤ), (B.Γ.p i).2 + 1) = B.Γ.p q₀ := fun s0 => Prod.ext hx0.symm (by change (B.Γ.p i).2 + 1 = (B.Γ.p q₀).2; omega)
  have new0 : B.Γ.p (i - 1) ≠ B.Γ.p i + u 1 := fun e => by
    rw [uOne, nx _ x] at e
    rcases Nat.eq_zero_or_pos s with s0 | s0
    · rw [tt s0] at e; exact B.Γ.simple (i - 1) q₀ (by omega) (by omega) e
    · exact free (i - 1) (by omega) _ (by omega) (by omega) e
  obtain ⟨κ, k0, k1, k2⟩ := exists_count 1 (B.Γ.D (i - 1)) (fun h => by
    have r := u_opp (P := B.Γ.p (i - 1)) (d := 1) (d' := B.Γ.D (i - 1)) h
    rw [← B.Γ.step (i - 1) (by omega), show i - 1 + 1 = i by omega] at r
    exact new0 r.symm)
  have e6 : (1 + κ - 1) % 6 = 0 := by omega
  have RN : ∀ j, 1 ≤ j → j ≤ s → ∀ l, l ≤ B.n → B.Γ.p l ≠ B.Γ.p i + ku j (1 + κ) := fun j j1 j2 l hl => by rw [ku_up e6, x]; exact free l hl _ (by omega) (by omega)
  obtain ⟨V, V1, V2, V3, V4⟩ := (B.Γ.take i (by omega)).run (by omega) (1 + κ) ⟨k1, k2⟩ s (fun j j1 j2 l hl => RN j j1 j2 l (by omega))
  have V1 : ∀ l, l ≤ i → V.p l = B.Γ.p l := V1
  have V2 : ∀ l, l < i → V.D l = B.Γ.D l := V2
  have V3 : ∀ j, V.p (i + j) = B.Γ.p i + ku j (1 + κ) := V3
  have q1 : q₀ - 1 + 1 = q₀ := by omega
  have he : B.Γ.p (q₀ - 1 + 1) = V.p (i + s) + u (1 + κ) := by
    rw [q1, V3, ku_up e6, u_up e6]; exact Prod.ext (by change (B.Γ.p q₀).1 = (B.Γ.p i).1 + 0; omega) (by change (B.Γ.p q₀).2 = (B.Γ.p i).2 + (s : ℤ) + 1; omega)
  have flat : ∀ j : ℕ, advance B.g (B.Γ.p i + ku j (1 + κ)) = advance B.g (B.Γ.p i) := fun j => by rw [ku_up e6, H.g3, A3, A3]
  obtain ⟨κ', c0, ⟨c1, c2⟩, c3⟩ := hit_numbers (P := B.Γ) (g := B.g) V (i := i) (j := q₀ - 1) (by omega) (by omega) (by omega) (by omega) B.base B.target' V1 V2 (fun k h1 h2 l hl => by
      obtain ⟨j, rfl⟩ : ∃ j, k = i + j := ⟨k - i, by omega⟩
      rw [V3]; exact RN j (by omega) (by omega) l hl) (fun k hk => by
      rcases Nat.lt_or_ge i k with h | h
      · obtain ⟨j, rfl⟩ : ∃ j, k = i + j := ⟨k - i, by omega⟩
        rw [V3, flat]; exact B.base i (by omega)
      · rw [V1 k h]; exact B.base k (by omega)) (fun k hk => by
      rcases Nat.lt_or_ge i k with h | h
      · obtain ⟨j, rfl⟩ : ∃ j, k = i + j := ⟨k - i, by omega⟩
        rw [V3, flat]; exact B.target' i (by omega)
      · rw [V1 k h]; exact B.target' k (by omega)) he
  have near : -2 ≤ 1 + κ - V.D (i + s - 1) ∧ 1 + κ - V.D (i + s - 1) ≤ 2 := by
    rcases Nat.eq_zero_or_pos s with s0 | s0
    · have iz : i + s - 1 = i - 1 := by omega
      rw [iz, V2 _ (by omega)]; exact ⟨k1, k2⟩
    · rw [show i + s - 1 = i + (s - 1) by omega, V4]; omega
  have kk : κ' = 0 := by omega
  have X : (if i < i + s then V.D i else 1 + κ + κ') = 1 + κ := by
    split_ifs with h
    · have := V4 0; rwa [Nat.add_zero] at this
    · omega
  rw [X] at c3
  have dq := H.dir
  have dq2 : 2 ≤ B.Γ.D q₀ := H.up q₀ (by omega) (by omega) (Or.inl hx0.le)
  have dl := H.last
  have di : 2 ≤ B.Γ.D i := H.up i (by omega) (by omega) (Or.inl x.le)
  have tq := B.Γ.turn (q₀ - 1) (by omega)
  rw [q1] at tq
  have ne : B.Γ.D i ≠ 1 + κ := fun e => by
    have st := B.Γ.step i (by omega)
    rw [e, u_up e6, nx _ x] at st
    rcases Nat.eq_zero_or_pos s with s0 | s0
    · rw [tt s0] at st
      have iq' : i = q₀ - 1 := by
        by_contra hh
        exact B.Γ.simple (i + 1) q₀ (by omega) (by omega) st
      rw [iq'] at e; omega
    · exact free (i + 1) (by omega) _ (by omega) (by omega) st
  obtain ⟨-, c5, c6⟩ := c3 ne
  have c6 := c6 (by omega)
  rw [q1] at c6
  have c5 := c5 (by omega)
  omega

/-- an erased node on the column lies above its last node -/
theorem above (H : Col4 N B t q₀ f z c Z) {i : ℕ} (hi : i < q₀) (x : (B.Γ.p i).1 = 0) : (B.Γ.p q₀).2 < (B.Γ.p i).2 := by
  have af := H.up4.af; have fo := H.up4.fo; have on := B.o_lt
  rcases lt_trichotomy (B.Γ.p i).2 (B.Γ.p q₀).2 with h | h | h
  · exact (H.below (by omega) x h).elim
  · exact (B.Γ.simple i q₀ hi (by omega) (Prod.ext (x.trans H.x0.symm) h)).elim
  · exact h

/-- **no node of the column below `p_(q₀)` is right of the old board** -/
theorem not_below (H : Col4 N B t q₀ f z c Z) : ∀ s : ℕ, ¬ B.Right ((0 : ℤ), (B.Γ.p q₀).2 - 1 - (s : ℤ))
  | 0 => fun r => by
    have ab := H.up4.ab; have af := H.up4.af; have fz := H.up4.fz; have zn := H.up4.zn; have hx0 := H.x0; have dq := H.dir; have dl := H.last
    have e : ((0 : ℤ), (B.Γ.p q₀).2 - 1 - ((0 : ℕ) : ℤ)) = B.Γ.p q₀ + u 4 := by
      rw [u4xy]; exact Prod.ext (by change (0 : ℤ) = (B.Γ.p q₀).1 + 0; omega) (by change (B.Γ.p q₀).2 - 1 - ((0 : ℕ) : ℤ) = (B.Γ.p q₀).2 + -1; push_cast; ring)
    rw [e] at r
    refine B.left_out (m := q₀) (e := 4) (by omega) (by omega) ?_ ?_ (by omega) (by omega) r
    · rw [H.g3, A3, A3]; have := H.foot 0 (Nat.zero_le _); omega
    · have a := B.target (B.n - 1) (by omega)
      have b := H.west (B.n - 1) (by omega) (by omega)
      rw [H.g3, A3, A3] at a ⊢; omega
  | s + 1 => fun r => by
    have e : ((0 : ℤ), (B.Γ.p q₀).2 - 1 - ((s + 1 : ℕ) : ℤ)) + u 1 = ((0 : ℤ), (B.Γ.p q₀).2 - 1 - (s : ℤ)) := by
      rw [uOne]; exact Prod.ext (by change (0 : ℤ) + 0 = 0; rfl) (by change (B.Γ.p q₀).2 - 1 - ((s + 1 : ℕ) : ℤ) + 1 = (B.Γ.p q₀).2 - 1 - (s : ℤ); push_cast; ring)
    have q := r.step 1
    rw [e] at q
    refine not_below H s (q (fun j hj h => H.below hj (by rw [h]) (by rw [h]; change (B.Γ.p q₀).2 - 1 - (s : ℤ) < (B.Γ.p q₀).2; omega)) ?_ ?_)
    · have af := H.up4.af; have fo := H.up4.fo; have on := B.o_lt
      have := H.west B.n (by omega) le_rfl
      rw [H.g3, A3, A3]; change -(0 : ℤ) ≤ -(B.Γ.p B.n).1; omega
    · have := H.foot 0 (Nat.zero_le _)
      rw [H.g3, A3, A3]; change -(B.Γ.p 0).1 ≤ -(0 : ℤ); omega

theorem tg (H : Col4 N B t q₀ f z c Z) : t.g = 4 := by rw [H.up4.g, H.g3]; norm_num
theorem pa (H : Col4 N B t q₀ f z c Z) : t.Γ.p t.a = ((0 : ℤ), (B.Γ.p q₀).2) := by rw [H.q _ le_rfl]; exact Prod.ext rfl (by change (B.Γ.p q₀).2 + ((t.a : ℤ) - t.a) = (B.Γ.p q₀).2; ring)

/-- **the column `x = -1` above `p_(q₀)` is right of the new board**, where it is off the new path -/
theorem col (H : Col4 N B t q₀ f z c Z) : ∀ s : ℕ, s + 2 ≤ t.a → (∀ j, j ≤ t.n → t.Γ.p j ≠ ((-1 : ℤ), (B.Γ.p q₀).2 + 1 + (s : ℤ))) → t.Right ((-1 : ℤ), (B.Γ.p q₀).2 + 1 + (s : ℤ)) := by
  have af := H.up4.af; have fz := H.up4.fz; have zn := H.up4.zn; have a1 := t.a_pos; have al := t.a_le; have on := t.o_lt; have tg := H.tg; have pa := H.pa
  have An : ∀ s : ℕ, s + 2 ≤ t.a → advance t.g (t.Γ.p 0) ≤ advance t.g ((-1 : ℤ), (B.Γ.p q₀).2 + 1 + (s : ℤ)) ∧ advance t.g ((-1 : ℤ), (B.Γ.p q₀).2 + 1 + (s : ℤ)) ≤ advance t.g (t.Γ.p t.a) := fun s hs => by
    rw [tg, pa, H.q 0 (Nat.zero_le _), A4, A4, A4]
    have : (s : ℤ) + 2 ≤ t.a := by exact_mod_cast hs
    dsimp only
    constructor <;> push_cast <;> omega
  have top := t.target t.a (by omega)
  intro s
  induction s with
  | zero =>
    intro hs off
    have e : t.Γ.p t.a + u 2 = ((-1 : ℤ), (B.Γ.p q₀).2 + 1 + ((0 : ℕ) : ℤ)) := by
      rw [pa, uTwo]; exact Prod.ext (by change (0 : ℤ) + -1 = -1; rfl) (by change (B.Γ.p q₀).2 + 1 = (B.Γ.p q₀).2 + 1 + ((0 : ℕ) : ℤ); push_cast; ring)
    have Da : t.Γ.D t.a = B.Γ.D q₀ := by have := H.up4.D 0 (by omega); rwa [Nat.add_zero, Nat.add_zero] at this
    have ab := H.up4.ab; have fo := H.up4.fo
    have d2 : 2 ≤ B.Γ.D q₀ := H.up q₀ (by omega) (by omega) (Or.inl H.x0.le)
    have n2 : t.Γ.D t.a ≠ 2 := fun h => by
      have st := t.Γ.step t.a (by omega)
      rw [h, e] at st; exact off (t.a + 1) (by omega) st
    obtain ⟨b1, b2⟩ := An 0 hs
    refine ⟨t.a, le_rfl, al, ?_⟩
    rw [← e] at off b1 b2 ⊢
    exact OnRight.start t.base t.target' a1 (by omega) (by rw [H.Dt _ (by omega)]; norm_num) (by omega) off b1 (b2.trans top.le)
  | succ s ih =>
    intro hs off
    obtain ⟨b1, b2⟩ := An (s + 1) hs
    have e : ((-1 : ℤ), (B.Γ.p q₀).2 + 1 + (s : ℤ)) + u 1 = ((-1 : ℤ), (B.Γ.p q₀).2 + 1 + ((s + 1 : ℕ) : ℤ)) := by
      rw [uOne]; exact Prod.ext (by change (-1 : ℤ) + 0 = -1; rfl) (by change (B.Γ.p q₀).2 + 1 + (s : ℤ) + 1 = (B.Γ.p q₀).2 + 1 + ((s + 1 : ℕ) : ℤ); push_cast; ring)
    by_cases on' : ∀ j, j ≤ t.n → t.Γ.p j ≠ ((-1 : ℤ), (B.Γ.p q₀).2 + 1 + (s : ℤ))
    · have r := (ih (by omega) on').step 1
      rw [e] at r
      exact r off (b2.trans top.le) b1
    push_neg at on'
    obtain ⟨k, kn, hk⟩ := on'
    have ka : t.a < k := by
      by_contra h
      rw [H.q k (by omega)] at hk
      have := congrArg Prod.fst hk; dsimp only at this; omega
    have kn' : k < t.n := by
      rcases Nat.eq_or_lt_of_le kn with h | h
      · exfalso
        have b := (An s (by omega)).2
        rw [← hk, h] at b; omega
      · exact h
    obtain ⟨i, hi⟩ : ∃ i : ℕ, i + (s + 1) = t.a := ⟨t.a - (s + 1), by omega⟩
    have pi : t.Γ.p i = ((0 : ℤ), (B.Γ.p q₀).2 + 1 + (s : ℤ)) := by
      rw [H.q i (by omega)]; exact Prod.ext rfl (by change (B.Γ.p q₀).2 + ((t.a : ℤ) - i) = (B.Γ.p q₀).2 + 1 + (s : ℤ); omega)
    obtain ⟨f', f1, f2, f3, f4, f5, -, f7, f8⟩ := pairW (P := t.Γ) (g := t.g) t.base t.target' (j := i) (l := k) (f := 3) (by omega) (by omega) kn' (by
      rw [hk, pi, u3xy]; exact Prod.ext (by change (-1 : ℤ) = 0 + -1; rfl) (by change (B.Γ.p q₀).2 + 1 + (s : ℤ) = (B.Γ.p q₀).2 + 1 + (s : ℤ) + 0; ring))
    rw [H.Dt _ (by omega)] at f3 f4
    rw [H.Dt _ (by omega)] at f5
    obtain rfl : f' = 3 := by omega
    have f5 := f5 (by norm_num)
    have d1 : t.Γ.D k ≠ 1 := fun h => by
      have st := t.Γ.step k kn'
      rw [h, hk, e] at st; exact off (k + 1) (by omega) st
    have d2 : t.Γ.D (k - 1) ≠ -2 := fun h => by
      have st := t.Γ.step (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega, hk, h, uN2] at st
      refine off (k - 1) (by omega) (Prod.ext ?_ ?_)
      · have := congrArg Prod.fst st
        change (-1 : ℤ) = (t.Γ.p (k - 1)).1 + 0 at this; change (t.Γ.p (k - 1)).1 = -1; omega
      · have := congrArg Prod.snd st
        change (B.Γ.p q₀).2 + 1 + (s : ℤ) = (t.Γ.p (k - 1)).2 + -1 at this; change (t.Γ.p (k - 1)).2 = (B.Γ.p q₀).2 + 1 + ((s + 1 : ℕ) : ℤ); push_cast; omega
    have ko : k ≤ t.o := by
      by_contra h
      have := t.plan_ge (t.n - (k - 1) - 1) (k - 1) (by omega) (by omega)
      omega
    refine ⟨k, ka.le, ko, ?_⟩
    rw [← e, ← hk] at off b1 b2 ⊢
    exact OnRight.start t.base t.target' (by omega) kn (by omega) (by omega) off b1 (b2.trans top.le)

theorem side (H : Col4 N B t q₀ f z c Z) {v : ℤ × ℤ} (v1 : v.1 = -1) (v2 : (B.Γ.p q₀).2 < v.2) (b : Bd N v) (off : ∀ j, j ≤ t.n → t.Γ.p j ≠ v) : t.Right v := by
  have b2 := b 2
  rw [(adv_xy v).2.2.1] at b2
  have y1 := H.y1; have tall := H.tall
  have s0 : ((v.2 - (B.Γ.p q₀).2 - 1).toNat : ℤ) = v.2 - (B.Γ.p q₀).2 - 1 := Int.toNat_of_nonneg (by omega)
  have e : ((-1 : ℤ), (B.Γ.p q₀).2 + 1 + ((v.2 - (B.Γ.p q₀).2 - 1).toNat : ℤ)) = v := Prod.ext v1.symm (by change (B.Γ.p q₀).2 + 1 + ((v.2 - (B.Γ.p q₀).2 - 1).toNat : ℤ) = v.2; omega)
  have r := H.col (v.2 - (B.Γ.p q₀).2 - 1).toNat (by omega)
  rw [e] at r; exact r off

/-- an erased node with `x ≤ -1` is off the new path -/
theorem off_erased (H : Col4 N B t q₀ f z c Z) {i : ℕ} (hi : i < q₀) (x : (B.Γ.p i).1 ≤ -1) : ∀ j, j ≤ t.n → t.Γ.p j ≠ B.Γ.p i := fun j hj => by
  have af := H.up4.af; have fz := H.up4.fz; have zn := H.up4.zn; have hZ := H.up4.hZ
  rcases Nat.lt_or_ge j t.a with h | h
  · intro e; rw [H.q j h.le] at e
    have a : (0 : ℤ) = (B.Γ.p i).1 := congrArg Prod.fst e
    omega
  rcases Nat.lt_or_ge Z j with h' | h'
  · have := H.up4.new (j - Z) (by omega) (by omega) i (by omega)
    rw [show Z + (j - Z) = j by omega] at this; exact this.symm
  · have := H.up4.p (j - t.a) (by omega)
    rw [show t.a + (j - t.a) = j by omega] at this
    rw [this]; exact (B.Γ.simple _ _ (by omega) (by omega)).symm

theorem bd (H : Col4 N B t q₀ f z c Z) {i : ℕ} (h1 : B.a ≤ i) (h2 : i ≤ B.o) : Bd N (B.Γ.p i) := (H.size i h1 h2).mono (by omega)

/-- a step into `x ≤ -1` -/
theorem into (v : ℤ × ℤ) (e : ℤ) (v0 : 0 ≤ v.1) (h : ¬ 0 ≤ (v + u e).1) : v.1 = 0 ∧ (v + u e).1 = -1 ∧ v.2 ≤ (v + u e).2 := by
  have h1 : (v + u e).1 = v.1 + (u e).1 := rfl
  have h2 : (v + u e).2 = v.2 + (u e).2 := rfl
  rw [h1] at h ⊢; rw [h2]
  rcases uBox e with q | q | q | q | q | q <;> rw [q] at h ⊢ <;> dsimp only at h ⊢ <;> omega

/-- **every erased node with `x ≤ -1` is right of the new board** -/
theorem erased (H : Col4 N B t q₀ f z c Z) : ∀ i, B.a ≤ i → i < q₀ → (B.Γ.p i).1 ≤ -1 → t.Right (B.Γ.p i) := by
  have af := H.up4.af; have fo := H.up4.fo; have on := B.o_lt
  intro i
  induction i with
  | zero => intro h; have := B.a_pos; omega
  | succ i ih =>
    intro h1 h2 h3
    have ia : B.a ≤ i := by
      by_contra h
      have := H.foot (i + 1) (by omega); omega
    have st := B.Γ.step i (by omega)
    have off := H.off_erased h2 h3
    have b := H.bd h1 (by omega)
    rcases lt_or_ge (B.Γ.p i).1 0 with q | q
    · have r := (ih ia (by omega) (by omega)).step (B.Γ.D i)
      rw [← st] at r
      exact r off (H.strip _ b).2 (H.strip _ b).1
    · obtain ⟨a1, a2, a3⟩ := into (B.Γ.p i) (B.Γ.D i) q (by rw [← st]; omega)
      rw [← st] at a2 a3
      exact H.side a2 (lt_of_lt_of_le (H.above (by omega) a1) a3) b off

theorem fr (H : Col4 N B t q₀ f z c Z) : B.o = f + 1 → t.Right (B.Γ.p B.o) := fun o1 => by
  have ab := H.up4.ab; have af := H.up4.af; have on := B.o_lt
  refine H.up4.front_right o1 (fun j hj e => ?_) (H.strip _ (H.bd (by omega) le_rfl))
  rw [H.q j hj.le] at e
  have a : (0 : ℤ) = (B.Γ.p B.o).1 := congrArg Prod.fst e
  have := H.west B.o (by omega) on.le; omega

/-- **the right side grows on `x ≤ -1`** -/
theorem grow (H : Col4 N B t q₀ f z c Z) {v : ℤ × ℤ} (h : B.RightN N v) : 0 ≤ v.1 ∨ t.Right v := by
  have ab := H.up4.ab; have af := H.up4.af; have fo := H.up4.fo; have on := B.o_lt; have a1 := t.a_pos
  have off : ∀ v, B.Right v → ¬ 0 ≤ v.1 → ∀ j, j ≤ t.n → t.Γ.p j ≠ v := fun v r nl j hj => by
    rcases Nat.lt_or_ge j t.a with q | q
    · intro e; rw [H.q j q.le] at e
      have a : (0 : ℤ) = v.1 := congrArg Prod.fst e
      omega
    · exact H.up4.off_late r q hj
  refine Board.carry (B := B) (t := t) (N := N) {v : ℤ × ℤ | 0 ≤ v.1} (fun y e y1 y2 t1 t2 ri bd r => ?_) (fun v e hv r r' bd => ?_) (fun v r nl => off v r nl) (fun v _ _ b => H.strip v b) h
  · by_cases w : 0 ≤ (B.Γ.p y + u e).1
    · exact Or.inl w
    have o := off _ r w
    obtain ⟨s1, s2⟩ := H.strip _ bd
    refine Or.inr ?_
    rcases Nat.lt_or_ge y q₀ with yq | yq
    · rcases lt_or_ge (B.Γ.p y).1 0 with hx | hx
      · exact (H.erased y y1 yq (by omega)).step e o s2 s1
      · obtain ⟨c1, c2, c3⟩ := into _ e hx w
        exact H.side c2 (lt_of_lt_of_le (H.above yq c1) c3) bd o
    · refine H.up4.start yq y2 t1 t2 (fun h => ?_) ri o ⟨s1, s2⟩ H.fr
      subst h
      rw [H.Dt _ (by omega)]
      have dl := H.last; have dq := H.dir; have x0 := H.x0
      have e0 : e ≠ 0 := by rintro rfl; exact w (by change 0 ≤ (B.Γ.p y).1 + (u 0).1; rw [x0]; decide)
      have e1 : e ≠ 1 := by rintro rfl; exact w (by change 0 ≤ (B.Γ.p y).1 + (u 1).1; rw [x0]; decide)
      omega
  · by_cases w : 0 ≤ (v + u e).1
    · exact Or.inl w
    refine Or.inr ?_
    obtain ⟨c1, c2, c3⟩ := into v e hv w
    rcases lt_trichotomy v.2 (B.Γ.p q₀).2 with q | q | q
    · exfalso
      have s0 : (((B.Γ.p q₀).2 - 1 - v.2).toNat : ℤ) = (B.Γ.p q₀).2 - 1 - v.2 := Int.toNat_of_nonneg (by omega)
      have n := H.not_below ((B.Γ.p q₀).2 - 1 - v.2).toNat
      rw [show ((0 : ℤ), (B.Γ.p q₀).2 - 1 - (((B.Γ.p q₀).2 - 1 - v.2).toNat : ℤ)) = v from Prod.ext c1.symm (by change (B.Γ.p q₀).2 - 1 - (((B.Γ.p q₀).2 - 1 - v.2).toNat : ℤ) = v.2; omega)] at n
      exact n r
    · exact (r.off (show q₀ ≤ B.n by omega) (Prod.ext (H.x0.trans c1.symm) q.symm)).elim
    · exact H.side c2 (lt_of_lt_of_le q c3) bd (off _ r' w)

/-- **an end of the new chain on the column is not right of the old board** -/
theorem tip (H : Col4 N B t q₀ f z c Z) {k : ℕ} (k1 : t.a ≤ k) (k2 : k < t.o) (ne : t.Γ.D (k + 1) ≠ t.Γ.D k) (x : (t.Γ.fin k).1 = 0) (b : (t.Γ.fin k).2 ≤ N) : ¬ B.Right (t.Γ.fin k) := fun r => by
  have af := H.up4.af; have fo := H.up4.fo; have on := B.o_lt; have tn := t.o_lt; have y1 := H.y1; have tall := H.tall
  rcases lt_trichotomy (t.Γ.fin k).2 (B.Γ.p q₀).2 with q | q | q
  · have s0 : (((B.Γ.p q₀).2 - 1 - (t.Γ.fin k).2).toNat : ℤ) = (B.Γ.p q₀).2 - 1 - (t.Γ.fin k).2 := Int.toNat_of_nonneg (by omega)
    have n := H.not_below ((B.Γ.p q₀).2 - 1 - (t.Γ.fin k).2).toNat
    rw [show ((0 : ℤ), (B.Γ.p q₀).2 - 1 - (((B.Γ.p q₀).2 - 1 - (t.Γ.fin k).2).toNat : ℤ)) = t.Γ.fin k from Prod.ext x.symm (by change (B.Γ.p q₀).2 - 1 - (((B.Γ.p q₀).2 - 1 - (t.Γ.fin k).2).toNat : ℤ) = (t.Γ.fin k).2; omega)] at n
    exact n r
  · exact r.off (show q₀ ≤ B.n by omega) (Prod.ext (H.x0.trans x.symm) q.symm)
  · obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = t.a - ((t.Γ.fin k).2 - (B.Γ.p q₀).2) := ⟨(t.a - ((t.Γ.fin k).2 - (B.Γ.p q₀).2)).toNat, Int.toNat_of_nonneg (by omega)⟩
    refine H.Ft.ends_ k k1 (by omega) ne i (by omega) ?_
    rw [H.q i (by omega)]; exact Prod.ext x.symm (by change (B.Γ.p q₀).2 + ((t.a : ℤ) - i) = (t.Γ.fin k).2; omega)

/-- **`GeoQ` for the raise 3 to 4** on a region with `x ≤ -1`; `tips`: the ends of the erased older lines are off the new plan -/
theorem geo (H : Col4 N B t q₀ f z c Z) {Ω : Set (ℤ × ℤ)} (west : ∀ v ∈ Ω, v.1 ≤ -1) (near : ∀ v ∈ Ω, B.Right v → B.RightN N v) (tips : ∀ k, B.a ≤ k → k + 1 < q₀ → B.Γ.D (k + 1) ≠ B.Γ.D k → ∀ i, 1 ≤ i → Z + i ≤ t.n → t.Γ.p (Z + i) ≠ B.Γ.fin k) : GeoQ Ω B t := by
  have af := H.up4.af; have fz := H.up4.fz; have zn := H.up4.zn; have hZ := H.up4.hZ; have fo := H.up4.fo; have on := B.o_lt
  refine H.up4.geo (fun X hX r => (H.grow (near X hX r)).resolve_left (by have := west X hX; omega)) H.fr (fun h => by have := west _ h; have := H.x0; omega) (fun k k1 k2 h => H.erased k k1 k2 (west _ h)) fun k k1 k2 ne h h' => ?_
  have r := (H.erased (k + 1) (by omega) k2 (west _ h)).step (B.Γ.D k)
  have b : Bd N (B.Γ.fin k) := fun j => by
    have a := H.size (k + 1) (by omega) (by omega) j
    have a' := (Board.adv_nb j (B.Γ.p (k + 1)) (B.Γ.D k))
    change advance j (B.Γ.p (k + 1) + u (B.Γ.D k)) ≤ N
    omega
  refine r (fun j hj => ?_) (H.strip _ b).2 (H.strip _ b).1
  change t.Γ.p j ≠ B.Γ.fin k
  rcases Nat.lt_or_ge j t.a with q | q
  · intro e; rw [H.q j q.le] at e
    have a : (0 : ℤ) = (B.Γ.fin k).1 := congrArg Prod.fst e
    have := west _ h'; omega
  rcases Nat.lt_or_ge Z j with q' | q'
  · have := tips k k1 k2 ne (j - Z) (by omega) (by omega)
    rwa [show Z + (j - Z) = j by omega] at this
  · have := H.up4.p (j - t.a) (by omega)
    rw [show t.a + (j - t.a) = j by omega] at this
    rw [this]; exact H.F.ends_ k k1 (by omega) ne _ (by omega)

end Col4

end KagomeFront

#print axioms KagomeFront.Col4.below
#print axioms KagomeFront.Col4.grow
#print axioms KagomeFront.Col4.tip
#print axioms KagomeFront.Col4.geo
