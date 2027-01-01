/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Sheets

/-! # Lemma R of the repaired Lemma 8.2: the rest of the old plan needs no dead node

Frame of the pictures: the front is `(0, 0)`, the present ray has the direction `0`, begins at the corner `S₀ = (-(o - s), 0)` (node `s`) and has `K` more edges ahead.
`Around.rest_point`: a point of a later ray (or of its overshoot) that is dead for `c = 3` lies behind the older line at `S₀` (`Behind`), or it lies on `y ≥ 2` and the edges on the line `y = 1` between are
edges of the chain, or of the older line at a corner of the chain (`Arch`).  If the lost edge is an overshoot (`i / 3 = K = 1`), there is a third possibility (`Fen`): the
point lies on `x + y ≥ 4` and the three edges from `(4, -1)` to `(1, 2)` are cut. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Pic

theorem adv_at0 {g : ℤ} (h : g % 6 = 0) (v : ℤ × ℤ) : advance g v = v.1 := by unfold advance adv; simp [h]
theorem adv_at1 {g : ℤ} (h : g % 6 = 1) (v : ℤ × ℤ) : advance g v = v.1 + v.2 := by unfold advance adv; simp [h]
theorem adv_at2 {g : ℤ} (h : g % 6 = 2) (v : ℤ × ℤ) : advance g v = v.2 := by unfold advance adv; simp [h]
theorem adv_at3 {g : ℤ} (h : g % 6 = 3) (v : ℤ × ℤ) : advance g v = -v.1 := by unfold advance adv; simp [h]
theorem adv_at4 {g : ℤ} (h : g % 6 = 4) (v : ℤ × ℤ) : advance g v = -v.1 - v.2 := by unfold advance adv; simp [h]
theorem adv_at5 {g : ℤ} (h : g % 6 = 5) (v : ℤ × ℤ) : advance g v = -v.2 := by unfold advance adv; simp [h]

theorem pt {v : ℤ × ℤ} {x y : ℤ} : v = (x, y) ↔ v.1 = x ∧ v.2 = y := Prod.ext_iff

/-- behind the older line at the corner `(-m, 0)` where the present ray begins; `a`: the turn at this corner (`1` right, `-1`, `-2` left) -/
def Behind (a m : ℤ) (q : ℤ × ℤ) : Prop := if a = -1 then q.1 + q.2 ≤ -1 - m ∨ q.1 ≤ -2 - m else q.1 ≤ -1 - m ∨ q.1 + q.2 ≤ -2 - m

/-- a node that is dead for `c = 3` is near the lost edge -/
theorem dead_near {i : ℕ} (hi : i < 6) {q : ℤ × ℤ} (h : dead 3 i q = true) : i / 3 ≤ 1 ∧ -3 < q.1 - (i / 3 : ℕ) ∧ q.1 - (i / 3 : ℕ) < 4 ∧
    -3 < q.1 - (i / 3 : ℕ) + q.2 ∧ q.1 - (i / 3 : ℕ) + q.2 < 4 ∧ -3 < q.2 ∧ q.2 < 3 := by
  interval_cases i <;> simp [dead] at h <;> refine ⟨by norm_num, ?_⟩ <;> norm_num <;> omega

namespace Walk

variable {n : ℕ} {w : Walk n} {g : ℤ} {a s o K : ℕ}

/-- `(x, 1)` and `(x - 1, 1)` are joined by an edge of the chain, or by the older line at a corner of the chain -/
def Arch (w : Walk n) (a s : ℕ) (x : ℤ) : Prop := ∃ m, a ≤ m ∧ m < s ∧ ((w.p m = (x, 1) ∧ w.p (m + 1) = (x - 1, 1)) ∨ (w.p m = (x - 1, 1) ∧ w.p (m + 1) = (x, 1)) ∨
  (a < m ∧ w.p m = (x, 1) ∧ w.D (m - 1) ≠ w.D m ∧ w.p m + u (w.D (m - 1)) = (x - 1, 1)))

/-- the board in the frame of the pictures, as far as Lemma R needs it -/
structure Around (w : Walk n) (g : ℤ) (a s o K : ℕ) : Prop where
  tail : w.Tail g s
  a_lt : a < s
  so : s ≤ o
  front : w.p o = (0, 0)
  flat : ∀ j, s ≤ j → j < o + K → w.D j = 0
  K1 : 1 ≤ K
  long : o + K + 2 ≤ n
  turn1 : w.D (o + K) = -1
  two : w.D (o + K + 1) = -1
  /-- the last case: the chain has no corner, and `s` is any node of it that is out of sight -/
  typ : w.D (s - 1) = 1 ∨ w.D (s - 1) = -1 ∨ w.D (s - 1) = -2 ∨ (w.D (s - 1) = 0 ∧ s + 4 ≤ o)
  tips : ∀ k, o ≤ k → k + 1 < n → w.D (k + 1) = w.D k - 1 → ∀ i, i ≤ n → w.p i ≠ w.p (k + 1) + u (w.D k)
  older : w.D (s - 1) = -2 → ∀ j, s ≤ j → j ≤ n → w.p j ≠ ((s : ℤ) - o, -1)
  olders : ∀ k, a < k → k < s → w.D (k - 1) ≠ w.D k → ∀ j, o < j → j ≤ n → w.p j ≠ w.p k + u (w.D (k - 1))
  away : ∀ i, i ≤ a → advance g (w.p i) ≤ -12

namespace Around

theorem pos (A : w.Around g a s o K) {j : ℕ} (h1 : s ≤ j) (h2 : j ≤ o + K) : w.p j = ((j : ℤ) - o, 0) := by
  have hl := A.long
  have hs := A.so
  have st := w.straight (i := s) (q := o + K - s) (e := 0) (by omega) (fun j hj => A.flat _ (by omega) (by omega))
  have ke : ∀ t : ℕ, ku t 0 = ((t : ℤ), 0) := fun t => by unfold ku; norm_num [ux, uy]
  have a1 := st (o - s) (by omega)
  have a2 := st (j - s) (by omega)
  rw [show s + (o - s) = o by omega, A.front, ke] at a1
  rw [show s + (j - s) = j by omega, ke] at a2
  have b1 := congrArg Prod.fst a1
  have b2 := congrArg Prod.snd a1
  have c1 := congrArg Prod.fst a2
  have c2 := congrArg Prod.snd a2
  simp only [Prod.fst_add, Prod.snd_add] at b1 b2 c1 c2
  exact pt.2 ⟨by omega, by omega⟩

theorem tip (A : w.Around g a s o K) (i : ℕ) (hi : i ≤ n) : w.p i ≠ ((K : ℤ) + 1, 0) := by
  have hl := A.long
  have hs := A.so
  have hK := A.K1
  have d := A.flat (o + K - 1) (by omega) (by omega)
  have t := A.tips (o + K - 1) (by omega) (by omega) (by rw [show o + K - 1 + 1 = o + K by omega, A.turn1, d]; rfl) i hi
  rw [show o + K - 1 + 1 = o + K by omega, A.pos (by omega) le_rfl, d, show u 0 = (1, 0) by decide] at t
  intro c
  exact t (by rw [c]; exact Prod.ext (by simp) (by simp))

theorem dir0 (A : w.Around g a s o K) : w.D s = 0 := A.flat s le_rfl (by have := A.so; have := A.K1; omega)

/-- the nodes behind the first corner, as long as the plan goes down -/
theorem down (A : w.Around g a s o K) : ∀ m, o + K + m < n → -2 ≤ w.D (o + K + m) → (w.p (o + K + m)).2 = -(m : ℤ)
  | 0, _, _ => by rw [Nat.add_zero, A.pos (by have := A.so; omega) le_rfl]; rfl
  | m + 1, h, hd => by
    have hs := A.so
    have mo := A.tail.mono (i := o + K + m) (j := o + K + (m + 1)) (by omega) (by omega) h
    have mo' := A.tail.mono (i := o + K) (j := o + K + m) (by omega) (by omega) (by omega)
    rw [A.turn1] at mo'
    have ih := A.down m (by omega) (by omega)
    have st := w.step_snd (i := o + K + m) (by omega)
    rw [show o + K + (m + 1) = o + K + m + 1 by omega, st, ih]
    rcases u_cases (w.D (o + K + m)) with k | k | k | k | k | k <;> push_cast <;> omega

theorem next1 (A : w.Around g a s o K) : w.p (o + K + 1) = ((K : ℤ) + 1, -1) := by
  have hl := A.long
  have p1 := pt.1 (A.pos (j := o + K) (by have := A.so; omega) le_rfl)
  have a1 := w.step_fst (i := o + K) (by omega)
  have a2 := w.step_snd (i := o + K) (by omega)
  rw [A.turn1, show ux (-1) = 1 by decide] at a1
  rw [A.turn1, show uy (-1) = -1 by decide] at a2
  exact pt.2 ⟨by push_cast at p1; omega, by omega⟩

theorem next2 (A : w.Around g a s o K) : w.p (o + K + 2) = ((K : ℤ) + 2, -2) := by
  have hl := A.long
  have p1 := pt.1 A.next1
  have a1 := w.step_fst (i := o + K + 1) (by omega)
  have a2 := w.step_snd (i := o + K + 1) (by omega)
  rw [A.two, show ux (-1) = 1 by decide, show o + K + 1 + 1 = o + K + 2 by omega] at a1
  rw [A.two, show uy (-1) = -1 by decide, show o + K + 1 + 1 = o + K + 2 by omega] at a2
  exact pt.2 ⟨by omega, by omega⟩

theorem second (A : w.Around g a s o K) {h : ℕ} (h1 : o + K ≤ h) (hn : h < n) (hd : w.D h ≤ -2) : o + K + 2 ≤ h ∧ -2 ≤ w.D (o + K + 2) := by
  have e0 : h ≠ o + K := fun c => by rw [c, A.turn1] at hd; omega
  have e1 : h ≠ o + K + 1 := fun c => by rw [c, A.two] at hd; omega
  have r := A.tail.right (o + K + 1) (by have := A.so; omega) (by omega)
  rw [A.two] at r
  exact ⟨by omega, by rw [show o + K + 2 = o + K + 1 + 1 by omega]; omega⟩

/-- the rays of the directions `-7, -13, ...`: at least three lines beyond the first corner -/
theorem seven (A : w.Around g a s o K) {h : ℕ} (h1 : o + K ≤ h) (hn : h < n) (hd : w.D h ≤ -7) (h6 : w.D h % 6 = 5) : (K : ℤ) + 3 ≤ (w.p h).1 + (w.p h).2 := by
  have T := A.tail
  have hs := A.so
  have hK := A.K1
  have d0 := A.dir0
  obtain ⟨s1, s2⟩ := A.second h1 hn (by omega)
  have s3 : o + K + 2 ≠ h := fun c => by rw [c] at s2; omega
  have p0 := pt.1 (A.pos (j := s) le_rfl (by omega))
  have pK := pt.1 (A.pos (j := o + K) (by omega) le_rfl)
  have p2 := pt.1 A.next2
  have o1 := T.out (i := o + K) (k := h) (by omega) (by omega) hn (by rw [A.turn1]; omega)
  obtain ⟨f, e, f1, f2, e1, e2, f3, e3, e4, ca, cb, cc⟩ := T.ray (k := h) (by omega) hn (by omega)
  have ca := ca s le_rfl f1 (by omega)
  have cb := cb (o + K + 2) (by omega) (by omega) (by omega)
  rw [adv_at1 (by omega), adv_at1 (by omega)] at o1
  rw [adv_at2 (by omega), adv_at2 (by omega)] at ca
  rw [adv_at0 (by omega), adv_at0 (by omega)] at cb
  push_cast at pK
  by_contra hc
  obtain ⟨j, j1, j2, j3⟩ := cc ((w.p h).1 + (w.p h).2, 0) (by rw [adv_at1 (by omega), adv_at1 (by omega)]; dsimp only; omega)
    (by rw [adv_at2 (by omega), adv_at2 (by omega)]; dsimp only; omega) (by rw [adv_at0 (by omega), adv_at0 (by omega)]; dsimp only; omega)
  have fK : o + K + 1 < f := by
    by_contra c
    have := T.mono (i := f - 1) (j := o + K) (by omega) (by omega) (by omega)
    rw [A.turn1] at this; omega
  have j4 := pt.1 j3
  by_cases c1 : (w.p h).1 + (w.p h).2 = K + 1
  · exact A.tip j (by omega) (pt.2 ⟨by omega, by omega⟩)
  · obtain ⟨Θ, L⟩ := w.exists_lift
    obtain ⟨c, hc'⟩ : ∃ c, c + 1 = o + K := ⟨o + K - 1, by omega⟩
    have pc : w.p (c + 1) = ((K : ℤ), 0) := by rw [hc']; exact pt.2 ⟨by omega, by omega⟩
    have z := w.close_two L g T.low (A := c) (b := j) (by omega) (by omega) (e := 0) (by
      rw [pc, show u 0 = (1, 0) by decide, j3]; exact Prod.ext (by dsimp only [Prod.fst_add]; omega) (by simp)) (fun k hk c => by
      rw [pc, show u 0 = (1, 0) by decide] at c
      exact A.tip k (by omega) (by rw [c]; simp))
    have m1 := lift_le L T.right (j := j) (by omega) (j - (o + K) - 1) (o + K) (by omega) (by omega)
    have m2 := L.2.2.2 c j (by omega) (by omega)
    have m3 := L.2.1 (o + K) j (by omega) (by omega)
    obtain ⟨ρ, r1, r2⟩ := dc_side (w.simple (o + K) j (by omega) (by omega)) 0
    rw [adv_at2 (by norm_num), adv_at2 (by norm_num), adv_at0 (by norm_num), adv_at0 (by norm_num)] at r2
    rw [A.turn1] at m1
    rw [hc'] at m2
    have m4 := A.flat c (by omega) (by omega)
    omega

/-- part (4) of Lemma R: below a ray on the line `y = 2` the edges on `y = 1` belong to the chain -/
theorem arch (A : w.Around g a s o K) (cover : ∀ x : ℤ, (s : ℤ) - o - 1 ≤ x → x ≤ K + 1 → ∃ j, s < j ∧ j ≤ n ∧ w.p j = (x, 2)) :
    ∀ x : ℤ, (s : ℤ) - o ≤ x → x ≤ K + 1 → -3 ≤ x → x ≤ 3 → w.Arch a s x := by
  have T := A.tail
  have hs := A.so
  have hK := A.K1
  have hl := A.long
  have ha := A.a_lt
  have at' : ∀ x : ℤ, (s : ℤ) - o ≤ x → x ≤ K → ∃ i, s ≤ i ∧ i ≤ o + K ∧ (i : ℤ) = o + x ∧ w.p i = (x, 0) := by
    intro x x1 x2
    refine ⟨((o : ℤ) + x).toNat, by omega, by omega, by omega, ?_⟩
    rw [A.pos (by omega) (by omega)]; exact pt.2 ⟨by dsimp only; omega, rfl⟩
  have node : ∀ x : ℤ, (s : ℤ) - o ≤ x → x ≤ K → ∃ k, k < s ∧ w.p k = (x, 1) := by
    intro x x1 x2
    by_contra H
    have H : ∀ k, k < s → w.p k ≠ (x, 1) := fun k h1 h2 => H ⟨k, h1, h2⟩
    obtain ⟨j, j1, j2, j3⟩ := cover x (by omega) (by omega)
    obtain ⟨i, i1, i2, i3, i4⟩ := at' x x1 x2
    have ij : i < j := by
      by_contra c
      have := pt.1 (A.pos (j := j) (by omega) (by omega))
      rw [j3] at this; exact absurd this.2 (by norm_num)
    obtain ⟨c, hc⟩ : ∃ c, c + 1 = i := ⟨i - 1, by omega⟩
    obtain ⟨Θ, L⟩ := w.exists_lift
    have z := w.close_two L g T.low (A := c) (b := j) (by omega) j2 (e := 1) (by
      rw [hc, i4, j3, show u 1 = (0, 1) by decide]; exact Prod.ext (by simp) (by simp)) (fun k hk q => by
      rw [hc, i4, show u 1 = (0, 1) by decide] at q
      by_cases ks : k < s
      · exact H k ks (by rw [q]; simp)
      · rw [A.pos (by omega) (by omega)] at q
        have := congrArg Prod.snd q
        simp at this)
    have m1 := lift_le L T.right (j := j) j2 (j - i - 1) i (by omega) i1
    have m2 := L.2.2.2 c j (by omega) j2
    have m3 := L.2.1 i j ij j2
    obtain ⟨ρ, r1, r2⟩ := dc_side (w.simple i j ij j2) 1
    rw [adv_at3 (by norm_num), adv_at3 (by norm_num), adv_at1 (by norm_num), adv_at1 (by norm_num), i4, j3] at r2
    dsimp only at r2
    have di := T.mono (i := s) (j := i) le_rfl i1 (by omega)
    rw [A.dir0] at di
    rw [hc] at m2
    by_cases si : s = i
    · have cs : c = s - 1 := by omega
      rcases A.typ with t | t | t | ⟨t, far⟩
      · rw [← cs] at t; omega
      · rw [← cs] at t; omega
      · rw [← cs] at t
        have e1 := w.step_fst (i := c) (by omega)
        have e2 := w.step_snd (i := c) (by omega)
        rw [hc, i4, t, show ux (-2) = 0 by decide] at e1
        rw [hc, i4, t, show uy (-2) = -1 by decide] at e2
        dsimp only at e1 e2
        exact H c (by omega) (pt.2 ⟨by omega, by omega⟩)
      · rw [← cs] at t; omega
    · have := A.flat c (by omega) (by omega)
      omega
  have no2 : ∀ m, m ≤ s → ∀ x : ℤ, (s : ℤ) - o - 1 ≤ x → x ≤ K + 1 → w.p m ≠ (x, 2) := by
    intro m hm x x1 x2 c
    obtain ⟨j, j1, j2, j3⟩ := cover x x1 x2
    exact w.simple m j (by omega) j2 (c.trans j3.symm)
  have no0 : ∀ m, m < s → ∀ x : ℤ, (s : ℤ) - o ≤ x → x ≤ K + 1 → w.p m ≠ (x, 0) := by
    intro m hm x x1 x2 c
    by_cases h : x ≤ K
    · obtain ⟨i, i1, i2, i3, i4⟩ := at' x x1 h
      exact w.simple m i (by omega) (by omega) (c.trans i4.symm)
    · exact A.tip m (by omega) (by rw [c]; exact pt.2 ⟨by dsimp only; omega, rfl⟩)
  have nb : ∀ x : ℤ, (s : ℤ) - o ≤ x → x ≤ K → -4 ≤ x → x ≤ 3 → ∀ k, k < s → w.p k = (x, 1) → a < k ∧ (w.p (k - 1) = (x - 1, 1) ∨ w.p (k - 1) = (x + 1, 1)) ∧
      (w.p (k + 1) = (x - 1, 1) ∨ w.p (k + 1) = (x + 1, 1) ∨ (k + 1 = s ∧ x = (s : ℤ) - o)) := by
    intro x x1 x2 x3 x4 k ks pk
    have ak : a < k := by
      by_contra c
      have := A.away k (by omega)
      rw [pk] at this
      unfold advance adv at this
      dsimp only at this
      split_ifs at this <;> omega
    have pk' := pt.1 pk
    refine ⟨ak, ?_, ?_⟩
    · have e1 := w.step_fst (i := k - 1) (by omega)
      have e2 := w.step_snd (i := k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega] at e1 e2
      have n2 := no2 (k - 1) (by omega)
      have n0 := no0 (k - 1) (by omega)
      rcases u_cases (w.D (k - 1)) with h | h | h | h | h | h
      · exact Or.inl (pt.2 ⟨by omega, by omega⟩)
      · exact absurd (pt.2 ⟨by omega, by omega⟩) (n0 x x1 (by omega))
      · exact absurd (pt.2 ⟨by omega, by omega⟩) (n0 (x + 1) (by omega) (by omega))
      · exact Or.inr (pt.2 ⟨by omega, by omega⟩)
      · exact absurd (pt.2 ⟨by omega, by omega⟩) (n2 x (by omega) (by omega))
      · exact absurd (pt.2 ⟨by omega, by omega⟩) (n2 (x - 1) (by omega) (by omega))
    · have e1 := w.step_fst (i := k) (by omega)
      have e2 := w.step_snd (i := k) (by omega)
      have n2 := no2 (k + 1) (by omega)
      have ps := pt.1 (A.pos (j := s) le_rfl (by omega))
      have n0 : ∀ x' : ℤ, (s : ℤ) - o ≤ x' → x' ≤ K + 1 → w.p (k + 1) = (x', 0) → k + 1 = s ∧ x' = (s : ℤ) - o := by
        intro x' y1 y2 y3
        by_cases h : k + 1 < s
        · exact absurd y3 (no0 (k + 1) h x' y1 y2)
        · have h' : k + 1 = s := by omega
          rw [h'] at y3
          have := pt.1 y3
          exact ⟨h', by omega⟩
      rcases u_cases (w.D k) with h | h | h | h | h | h
      · exact Or.inr (Or.inl (pt.2 ⟨by omega, by omega⟩))
      · exact absurd (pt.2 ⟨by omega, by omega⟩) (n2 x (by omega) (by omega))
      · exact absurd (pt.2 ⟨by omega, by omega⟩) (n2 (x - 1) (by omega) (by omega))
      · exact Or.inl (pt.2 ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr (n0 x x1 (by omega) (pt.2 ⟨by omega, by omega⟩)))
      · have := n0 (x + 1) (by omega) (by omega) (pt.2 ⟨by omega, by omega⟩)
        omega
  intro x x1 x2 x3 x4
  by_cases xK : x ≤ K
  · obtain ⟨k, ks, pk⟩ := node x x1 xK
    obtain ⟨ak, n1, n2⟩ := nb x x1 xK (by omega) x4 k ks pk
    rcases n1 with n1 | n1
    · exact ⟨k - 1, by omega, by omega, Or.inr (Or.inl ⟨n1, by rw [show k - 1 + 1 = k by omega]; exact pk⟩)⟩
    · rcases n2 with n2 | n2 | ⟨n2, n3⟩
      · exact ⟨k, by omega, ks, Or.inl ⟨pk, n2⟩⟩
      · exact absurd (n1.trans n2.symm) (w.simple (k - 1) (k + 1) (by omega) (by omega))
      · have e1 := w.step_fst (i := k - 1) (by omega)
        have e2 := w.step_snd (i := k - 1) (by omega)
        have e3 := w.step_fst (i := k) (by omega)
        have e4 := w.step_snd (i := k) (by omega)
        have ps := pt.1 (A.pos (j := s) le_rfl (by omega))
        rw [show k - 1 + 1 = k by omega, n1, pk] at e1 e2
        rw [n2, pk] at e3 e4
        dsimp only at e1 e2 e3 e4
        refine ⟨k, by omega, ks, Or.inr (Or.inr ⟨ak, pk, ?_, ?_⟩)⟩
        · intro c
          rw [c] at e1
          rcases u_cases (w.D k) with h | h | h | h | h | h <;> omega
        · rw [pk]; exact pt.2 ⟨by change x + ux (w.D (k - 1)) = _; omega, by change 1 + uy (w.D (k - 1)) = _; omega⟩
  · obtain ⟨k, ks, pk⟩ := node K (by omega) le_rfl
    obtain ⟨ak, n1, n2⟩ := nb K (by omega) le_rfl (by omega) (by omega) k ks pk
    have ex : x = K + 1 := by omega
    subst ex
    rcases n1 with n1 | n1
    · rcases n2 with n2 | n2 | n2
      · exact absurd (n1.trans n2.symm) (w.simple (k - 1) (k + 1) (by omega) (by omega))
      · exact ⟨k, by omega, ks, Or.inr (Or.inl ⟨by rw [pk]; exact pt.2 ⟨by dsimp only; omega, rfl⟩, n2⟩)⟩
      · omega
    · exact ⟨k - 1, by omega, by omega, Or.inl ⟨n1, by rw [show k - 1 + 1 = k by omega, pk]; exact pt.2 ⟨by dsimp only; omega, rfl⟩⟩⟩

/-- the rays of the directions `-6, -12, ...`: at least two lines above the present ray -/
theorem six (A : w.Around g a s o K) {h : ℕ} (h1 : o + K ≤ h) (hn : h < n) (hd : w.D h ≤ -6) (c : w.D h % 6 = 0) : 2 ≤ (w.p h).2 := by
  have T := A.tail
  have hs := A.so
  have hK1 := A.K1
  have ha := A.a_lt
  have d0 := A.dir0
  have p0 := pt.1 (A.pos (j := s) le_rfl (by omega))
  have pK := pt.1 (A.pos (j := o + K) (by omega) le_rfl)
  push_cast at pK
  have hh : o + K < h := by
    rcases Nat.eq_or_lt_of_le h1 with c' | c'
    · rw [← c', A.turn1] at hd; omega
    · exact c'
  obtain ⟨f, e, f1, f2, e1, e2, f3, e3, e4, ca, cb, cc⟩ := T.ray (k := h) (by omega) hn (by omega)
  have os := T.out (i := s) (k := h) le_rfl (by omega) hn (by omega)
  have ca := ca s le_rfl f1 (by omega)
  have cb := cb (o + K) (by omega) hh (by rw [A.turn1]; omega)
  rw [adv_at2 (by omega), adv_at2 (by omega)] at os e4
  rw [adv_at3 (by omega), adv_at3 (by omega)] at ca
  rw [adv_at1 (by omega), adv_at1 (by omega)] at cb
  by_contra H
  obtain ⟨j, j1, j2, j3⟩ := cc ((s : ℤ) - o, 1) (by rw [adv_at2 (by omega), adv_at2 (by omega)]; dsimp only; omega)
    (by rw [adv_at3 (by omega), adv_at3 (by omega)]; dsimp only; omega) (by rw [adv_at1 (by omega), adv_at1 (by omega)]; dsimp only; omega)
  obtain ⟨Θ, L⟩ := w.exists_lift
  obtain ⟨b, hb⟩ : ∃ b, b + 1 = s := ⟨s - 1, by omega⟩
  have z := close_from_base w L g T.low (A := b) (b := j) (by omega) (by omega) (e := 4) (by
    rw [hb, j3, show u 4 = (0, -1) by decide]; exact pt.2 ⟨by change _ = (s : ℤ) - o + 0; omega, by change _ = (1 : ℤ) + -1; omega⟩)
  have m1 := lift_le L T.right (j := j) (by omega) (j - s - 1) s (by omega) le_rfl
  have m2 := L.2.2.2 b j (by omega) (by omega)
  have m3 := L.2.1 s j (by omega) (by omega)
  obtain ⟨ρ, r1, r2⟩ := dc_side (w.simple s j (by omega) (by omega)) 1
  rw [adv_at3 (by norm_num), adv_at3 (by norm_num), adv_at1 (by norm_num), adv_at1 (by norm_num), j3] at r2
  dsimp only at r2
  rw [hb] at m2
  have ty := A.typ
  rw [show s - 1 = b by omega] at ty
  omega

/-- the rays of the directions `-8, -14, ...`: at least four lines beyond the first corner (the end of the overshoot at the second corner is free) -/
theorem eight (A : w.Around g a s o K) {h : ℕ} (h1 : o + K ≤ h) (hn : h < n) (hd : w.D h ≤ -8) (c : w.D h % 6 = 4) : (K : ℤ) + 4 ≤ (w.p h).1 := by
  have T := A.tail
  have hs := A.so
  have hK1 := A.K1
  have d0 := A.dir0
  obtain ⟨s1, s2⟩ := A.second h1 hn (by omega)
  have s3 : o + K + 2 ≠ h := fun c => by rw [c] at s2; omega
  have p2 := pt.1 A.next2
  have o2 := T.out (i := o + K + 2) (k := h) (by omega) (by omega) hn (by omega)
  rw [adv_at0 (by omega), adv_at0 (by omega)] at o2
  by_contra H
  obtain ⟨f, e, f1, f2, e1, e2, f3, e3, e4, ca, cb, cc⟩ := T.ray (k := h) (by omega) hn (by omega)
  have f5 : o + K + 2 < f := by
    by_contra c'
    have := T.mono (i := f - 1) (j := o + K + 2) (by omega) (by omega) (by omega)
    omega
  have ca := ca (o + K + 2) (by omega) f5 (by omega)
  have cb := cb (o + K + 2) (by omega) (by omega) (by omega)
  rw [adv_at1 (by omega), adv_at1 (by omega)] at ca
  rw [adv_at5 (by omega), adv_at5 (by omega)] at cb
  obtain ⟨j, j1, j2, j3⟩ := cc ((K : ℤ) + 3, -3) (by rw [adv_at0 (by omega), adv_at0 (by omega)]; dsimp only; omega)
    (by rw [adv_at1 (by omega), adv_at1 (by omega)]; dsimp only; omega) (by rw [adv_at5 (by omega), adv_at5 (by omega)]; dsimp only; omega)
  have r := T.right (o + K + 1) (by omega) (by omega)
  rw [A.two, show o + K + 1 + 1 = o + K + 2 by omega] at r
  rcases r with r | r
  · have e1 := w.step_fst (i := o + K + 2) (by omega)
    have e2 := w.step_snd (i := o + K + 2) (by omega)
    rw [r, show ux (-1) = 1 by decide] at e1
    rw [r, show uy (-1) = -1 by decide] at e2
    exact w.simple (o + K + 2 + 1) j (by
      rcases Nat.lt_or_ge (o + K + 2 + 1) j with q | q
      · exact q
      · exfalso
        have q' : f = o + K + 2 + 1 := by omega
        rw [q', show o + K + 2 + 1 - 1 = o + K + 2 by omega, r] at f3; omega) (by omega) (by rw [j3]; exact pt.2 ⟨by omega, by omega⟩)
  · have t := A.tips (o + K + 1) (by omega) (by omega) (by rw [show o + K + 1 + 1 = o + K + 2 by omega, r, A.two]) j (by omega)
    rw [show o + K + 1 + 1 = o + K + 2 by omega, A.next2, A.two, show u (-1) = (1, -1) by decide, j3] at t
    exact t (Prod.ext (by dsimp only [Prod.fst_add]; omega) (by simp))

/-- the fence for a lost overshoot: the line `x + y = 3` is cut from `(4, -1)` to `(1, 2)` -/
def _root_.KagomeFront.Walk.Fen (w : Walk n) (a s : ℕ) : Prop := ∃ k, a < k ∧ k + 2 ≤ s ∧ w.p (k - 1) = (4, -1) ∧ w.p k = (3, 0) ∧ w.p (k + 1) = (2, 1) ∧
  (w.p (k + 2) = (1, 2) ∨ (w.D k ≠ w.D (k + 1) ∧ w.p (k + 1) + u (w.D k) = (1, 2)))

/-- a lost overshoot (`K = 1`) and a ray on `x + y = 4`: the chain passes `(4, -1), (3, 0), (2, 1)` -/
theorem fence (A : w.Around g a s o K) (hK1 : K = 1) {h : ℕ} (h1 : o + K ≤ h) (hn : h < n) (hd : w.D h ≤ -7) (h6 : w.D h % 6 = 5) (hσ : (w.p h).1 + (w.p h).2 = 4) : w.Fen a s := by
  have T := A.tail
  have hs := A.so
  have ha := A.a_lt
  have hl := A.long
  have d0 := A.dir0
  obtain ⟨s1, s2⟩ := A.second h1 hn (by omega)
  have s3 : o + K + 2 ≠ h := fun c => by rw [c] at s2; omega
  have p2 := pt.1 A.next2
  obtain ⟨f, e, f1, f2, e1, e2, f3, e3, e4, ca, cb, cc⟩ := T.ray (k := h) (by omega) hn (by omega)
  have f5 : o + K + 2 < f := by
    by_contra c'
    have := T.mono (i := f - 1) (j := o + K + 2) (by omega) (by omega) (by omega)
    omega
  have cb := cb (o + K + 2) (by omega) (by omega) (by omega)
  rw [adv_at0 (by omega), adv_at0 (by omega)] at cb
  have yf : 2 ≤ (w.p f).2 := by
    have y := A.six (h := f - 1) (by omega) (by omega) (by omega) (by omega)
    have st := w.step_snd (i := f - 1) (by omega)
    rw [show f - 1 + 1 = f by omega] at st
    rcases u_cases (w.D (f - 1)) with k | k | k | k | k | k <;> omega
  have on : ∀ x y : ℤ, x + y = 4 → y ≤ 2 → x ≤ 4 → ∃ j, o + K + 2 < j ∧ j ≤ n ∧ w.p j = (x, y) := by
    intro x y x1 x2 x3
    obtain ⟨j, j1, j2, j3⟩ := cc (x, y) (by rw [adv_at1 (by omega), adv_at1 (by omega)]; dsimp only; omega)
      (by rw [adv_at2 (by omega), adv_at2 (by omega)]; dsimp only; omega) (by rw [adv_at0 (by omega), adv_at0 (by omega)]; dsimp only; omega)
    exact ⟨j, by omega, by omega, j3⟩
  obtain ⟨j, j1, j2, j3⟩ := on 4 0 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨j', j1', j2', j3'⟩ := on 3 1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨j'', j1'', j2'', j3''⟩ := on 2 2 (by norm_num) (by norm_num) (by norm_num)
  have tip := A.tip
  rw [hK1] at tip
  have po : w.p (o + 1) = (1, 0) := by rw [A.pos (by omega) (by omega)]; exact pt.2 ⟨by push_cast; ring, rfl⟩
  have pc : w.p j = w.p (o + 1) + ku 3 0 := by rw [po, j3]; decide
  have k1 : ((1 : ℤ), (0 : ℤ)) + ku 1 0 = (2, 0) := by decide
  have k2 : ((1 : ℤ), (0 : ℤ)) + ku 2 0 = (3, 0) := by decide
  obtain ⟨Θ, L⟩ := w.exists_lift
  have m1 := lift_le L T.right (j := j) j2 (j - (o + 1) - 1) (o + 1) (by omega) (by omega)
  have m2 := L.2.2.2 o j (by omega) j2
  have m3 := L.2.1 (o + 1) j (by omega) j2
  obtain ⟨ρ, r1, r2⟩ := dc_side (w.simple (o + 1) j (by omega) j2) 0
  rw [adv_at2 (by norm_num), adv_at2 (by norm_num), adv_at0 (by norm_num), adv_at0 (by norm_num), po, j3] at r2
  dsimp only at r2
  have t1 := A.turn1
  rw [hK1] at t1
  rw [t1] at m1
  have fo : Θ o (o + 1) = 0 := by rw [L.1 o (by omega), A.flat o hs (by omega)]; rfl
  have free : ∀ i, i ≤ n → w.p i ≠ (3, 0) → ∀ t' : ℕ, 1 ≤ t' → t' < 3 → w.p i ≠ w.p (o + 1) + ku t' 0 := by
    intro i hi ne t' h1 h2
    rw [po]
    interval_cases t'
    · rw [k1]; exact fun c => tip i hi (by rw [c]; norm_num)
    · rw [k2]; exact ne
  -- the chain passes (3, 0)
  have ex : ∃ k, k ≤ o ∧ w.p k = (3, 0) := by
    by_contra H
    have H : ∀ k, k ≤ o → w.p k ≠ (3, 0) := fun k h1 h2 => H ⟨k, h1, h2⟩
    obtain ⟨m, hm⟩ := w.sheet_ex L (show o + 1 < j by omega) j2 pc (k := 0) (by omega) (free 0 (by omega) (H 0 (by omega)))
    have := w.sheet_base L g T.low (show o + 1 < j by omega) j2 hm
    subst this
    have := w.sheet_run L (show o + 1 < j by omega) j2 pc hm o (by omega) (fun i i1 i2 => free i (by omega) (H i (by omega)))
    rw [Nat.zero_add] at this
    unfold Sheet at this
    omega
  obtain ⟨k, ko, pk⟩ := ex
  have ks : k < s := by
    by_contra c
    have := pt.1 (A.pos (j := k) (by omega) (by omega))
    rw [pk] at this
    have := this.1
    dsimp only at this
    omega
  have ak : a < k := by
    by_contra c
    have := A.away k (by omega)
    rw [pk] at this
    unfold advance adv at this
    dsimp only at this
    split_ifs at this <;> omega
  have other : ∀ i, i ≤ n → i ≠ k → w.p i ≠ (3, 0) := by
    intro i hi ne c
    rcases Nat.lt_or_gt_of_ne ne with q | q
    · exact w.simple i k q (by omega) (c.trans pk.symm)
    · exact w.simple k i q hi (pk.trans c.symm)
  -- the sheet before and behind
  have b0 : Sheet w Θ o j 0 0 (k - 1) := by
    obtain ⟨m, hm⟩ := w.sheet_ex L (show o + 1 < j by omega) j2 pc (k := 0) (by omega) (free 0 (by omega) (other 0 (by omega) (by omega)))
    have := w.sheet_base L g T.low (show o + 1 < j by omega) j2 hm
    subst this
    have := w.sheet_run L (show o + 1 < j by omega) j2 pc hm (k - 1) (by omega) (fun i i1 i2 => free i (by omega) (other i (by omega) (by omega)))
    rwa [Nat.zero_add] at this
  obtain ⟨m, hm⟩ := w.sheet_ex L (show o + 1 < j by omega) j2 pc (k := k + 1) (by omega) (free (k + 1) (by omega) (other (k + 1) (by omega) (by omega)))
  have b1 := w.sheet_run L (show o + 1 < j by omega) j2 pc hm (o - (k + 1)) (by omega) (fun i i1 i2 => free i (by omega) (other i (by omega) (by omega)))
  rw [show k + 1 + (o - (k + 1)) = o by omega] at b1
  have c1 := L.2.2.2 (k - 1) j (by omega) j2
  have c2 := L.2.2.2 (k - 1) (o + 1) (by omega) (by omega)
  have c3 := L.2.2.2 k j (by omega) j2
  have c4 := L.2.2.2 k (o + 1) (by omega) (by omega)
  rw [show k - 1 + 1 = k by omega] at c1 c2
  have c5 := L.2.1 k j (by omega) j2
  have c6 := L.2.1 k (o + 1) (by omega) (by omega)
  obtain ⟨ρ1, x1, x2⟩ := dc_side (w.simple k j (by omega) j2) 0
  obtain ⟨ρ2, y1, y2⟩ := dc_side (w.simple k (o + 1) (by omega) (by omega)) 0
  rw [adv_at2 (by norm_num), adv_at2 (by norm_num), adv_at0 (by norm_num), adv_at0 (by norm_num), pk, j3] at x2
  rw [adv_at2 (by norm_num), adv_at2 (by norm_num), adv_at0 (by norm_num), adv_at0 (by norm_num), pk, po] at y2
  dsimp only at x2 y2
  unfold Sheet at b0 b1 hm
  rw [adv_at2 (by norm_num), adv_at2 (by norm_num), po] at b0 b1 hm
  dsimp only at b0 b1 hm
  have m0 : m ≤ -1 := by omega
  have below : (w.p (k - 1)).2 < 0 := by omega
  have above : 0 < (w.p (k + 1)).2 := by omega
  clear b0 b1 hm c1 c2 c3 c4 c5 c6 x1 x2 y1 y2 m1 m2 m3 r1 r2
  have u1 := w.step_fst (i := k - 1) (by omega)
  have u2 := w.step_snd (i := k - 1) (by omega)
  have u3 := w.step_fst (i := k) (by omega)
  have u4 := w.step_snd (i := k) (by omega)
  rw [show k - 1 + 1 = k by omega, pk] at u1 u2
  rw [pk] at u3 u4
  dsimp only at u1 u2 u3 u4
  have n1 : w.p (k + 1) = (2, 1) ∧ w.D k % 6 = 2 := by
    rcases u_cases (w.D k) with q | q | q | q | q | q
    · omega
    · exact absurd ((pt.2 ⟨by omega, by omega⟩ : w.p (k + 1) = (3, 1)).trans j3'.symm) (w.simple (k + 1) j' (by omega) j2')
    · exact ⟨pt.2 ⟨by omega, by omega⟩, q.1⟩
    · omega
    · omega
    · omega
  have n0 : w.p (k - 1) = (4, -1) := by
    rcases u_cases (w.D (k - 1)) with q | q | q | q | q | q
    · omega
    · exfalso
      have := A.olders k ak ks (fun c => by rw [c] at q; omega) j' (by omega) j2'
      rw [pk, j3'] at this
      exact this (Prod.ext (by change (3 : ℤ) = 3 + ux _; omega) (by change (1 : ℤ) = 0 + uy _; omega))
    · exact pt.2 ⟨by omega, by omega⟩
    · omega
    · omega
    · omega
  have ks2 : k + 1 < s := by
    by_contra c
    have q := pt.1 (A.pos (j := k + 1) (by omega) (by omega))
    omega
  have v1 := w.step_fst (i := k + 1) (by omega)
  have v2 := w.step_snd (i := k + 1) (by omega)
  rw [n1.1, show k + 1 + 1 = k + 2 by omega] at v1 v2
  dsimp only at v1 v2
  refine ⟨k, ak, by omega, n0, pk, n1.1, ?_⟩
  rcases u_cases (w.D (k + 1)) with q | q | q | q | q | q
  · exact absurd ((pt.2 ⟨by omega, by omega⟩ : w.p (k + 2) = (3, 1)).trans j3'.symm) (w.simple (k + 2) j' (by omega) j2')
  · exact absurd ((pt.2 ⟨by omega, by omega⟩ : w.p (k + 2) = (2, 2)).trans j3''.symm) (w.simple (k + 2) j'' (by omega) j2'')
  · exact Or.inl (pt.2 ⟨by omega, by omega⟩)
  · refine Or.inr ⟨fun c => by rw [c] at n1; omega, ?_⟩
    rw [n1.1]
    have := u_cases (w.D k)
    exact Prod.ext (by change (2 : ℤ) + ux _ = 1; omega) (by change (1 : ℤ) + uy _ = 2; omega)
  · exact absurd (pt.2 ⟨by push_cast; omega, by omega⟩) (tip (k + 2) (by omega))
  · exact absurd (pk.trans (pt.2 ⟨by omega, by omega⟩ : w.p (k + 2) = (3, 0)).symm) (w.simple k (k + 2) (by omega) (by omega))

/-- **Lemma R**, one point -/
theorem rest_point (A : w.Around g a s o K) {h : ℕ} (h1 : o + K ≤ h) (hn : h < n) (hk : w.D h ≤ -2 ∨ 6 ≤ K) {t : ℕ} (t1 : 1 ≤ t) {i : ℕ} (hi : i < 6) (hK : i / 3 ≤ K)
    {q : ℤ × ℤ} (hq : q = w.p h + ku t (w.D h)) (dq : dead 3 i q = true) :
    Behind (w.D (s - 1)) ((o : ℤ) - s + (i / 3 : ℕ)) (q.1 - (i / 3 : ℕ), q.2) ∨
      (2 ≤ q.2 ∧ ∀ x : ℤ, (s : ℤ) - o ≤ x → x ≤ K + 1 → -3 ≤ x → x ≤ 3 → w.Arch a s x) ∨ (i / 3 = K ∧ q.1 + q.2 = 4 ∧ w.Fen a s) := by
  have T := A.tail
  have hs := A.so
  have hK1 := A.K1
  have ha := A.a_lt
  have d0 := A.dir0
  have p0 := pt.1 (A.pos (j := s) le_rfl (by omega))
  have pK := pt.1 (A.pos (j := o + K) (by omega) le_rfl)
  push_cast at pK
  have p2 := pt.1 A.next2
  have ql := (adv_ku_self (w.D h) (w.p h) t).2
  rw [← hq] at ql
  obtain ⟨i1, q1, q2, q3, q4, q5, q6⟩ := dead_near hi dq
  generalize hE : i / 3 = E at *
  have dl := T.mono (i := o + K) (j := h) (by omega) h1 hn
  rw [A.turn1] at dl
  by_cases dh : w.D h = -1
  · exfalso
    have o1 := T.right_side (i := o + K) (k := h) (by omega) h1 hn
    rw [adv_at1 (by omega), adv_at1 (by omega)] at o1
    rw [adv_at1 (by omega), adv_at1 (by omega)] at ql
    omega
  obtain ⟨s1, s2⟩ := A.second h1 hn (by omega)
  have six : w.D h % 6 = 0 ∨ w.D h % 6 = 1 ∨ w.D h % 6 = 2 ∨ w.D h % 6 = 3 ∨ w.D h % 6 = 4 ∨ w.D h % 6 = 5 := by omega
  obtain ⟨f, e, f1, f2, e1, e2, f3, e3, e4, ca, cb, cc⟩ := T.ray (k := h) (by omega) hn (by omega)
  have os := T.out (i := s) (k := h) le_rfl (by omega) hn (by omega)
  have es1 := w.step_fst (i := s - 1) (by omega)
  have es2 := w.step_snd (i := s - 1) (by omega)
  rw [show s - 1 + 1 = s by omega] at es1 es2
  rcases six with c | c | c | c | c | c
  · -- directions -6, -12, ...
    have ca := ca s le_rfl f1 (by omega)
    have cb := cb (o + K) (by omega) (by omega) (by rw [A.turn1]; omega)
    rw [adv_at2 (by omega), adv_at2 (by omega)] at os ql e4
    rw [adv_at3 (by omega), adv_at3 (by omega)] at ca
    rw [adv_at1 (by omega), adv_at1 (by omega)] at cb
    have y1 := A.six h1 hn (by omega) c
    right; left
    refine ⟨by omega, A.arch fun x x1 x2 => ?_⟩
    have far : (K : ℤ) + 3 ≤ (w.p e).1 + (w.p e).2 := by
      rcases e3 with ⟨n1, n2⟩ | ⟨n1, n2⟩
      · have : advance g (w.p (o + K + 2)) < advance g (w.p e) := by rw [n1]; exact T.high (o + K + 2) (by omega)
        rw [← n2, adv_at0 c, adv_at0 c] at this
        omega
      · exact A.seven (by omega) n1 (by omega) (by omega)
    obtain ⟨j, j1, j2, j3⟩ := cc (x, 2) (by rw [adv_at2 (by omega), adv_at2 (by omega)]; dsimp only; omega)
      (by rw [adv_at3 (by omega), adv_at3 (by omega)]; dsimp only; omega) (by rw [adv_at1 (by omega), adv_at1 (by omega)]; dsimp only; omega)
    exact ⟨j, by omega, by omega, j3⟩
  · -- directions -5, -11, ...
    left
    rw [adv_at3 (by omega), adv_at3 (by omega)] at os ql
    unfold Behind
    by_cases ty : w.D (s - 1) = -1
    · rw [if_pos ty]
      dsimp only
      by_contra H
      have ca := ca s le_rfl f1 (by omega)
      have cb := cb s le_rfl (by omega) (by omega)
      rw [adv_at4 (by omega), adv_at4 (by omega)] at ca
      rw [adv_at2 (by omega), adv_at2 (by omega)] at cb
      obtain ⟨j, j1, j2, j3⟩ := cc ((s : ℤ) - o - 1, 1) (by rw [adv_at3 (by omega), adv_at3 (by omega)]; dsimp only; omega)
        (by rw [adv_at4 (by omega), adv_at4 (by omega)]; dsimp only; omega) (by rw [adv_at2 (by omega), adv_at2 (by omega)]; dsimp only; omega)
      rw [ty, show ux (-1) = 1 by decide] at es1
      rw [ty, show uy (-1) = -1 by decide] at es2
      exact w.simple (s - 1) j (by omega) (by omega) (by rw [j3]; exact pt.2 ⟨by omega, by omega⟩)
    · rw [if_neg ty]; left; dsimp only; omega
  · -- directions -4, -10, ...
    left
    rw [adv_at4 (by omega), adv_at4 (by omega)] at os ql
    unfold Behind
    by_cases ty : w.D (s - 1) = -1
    · rw [if_pos ty]; left; dsimp only; omega
    · rw [if_neg ty]
      dsimp only
      by_contra H
      have f5 : o + K + 2 < f := by
        by_contra c'
        have := T.mono (i := f - 1) (j := o + K + 2) (by omega) (by omega) (by omega)
        omega
      have ca := ca (o + K + 2) (by omega) f5 (by omega)
      have cb := cb s le_rfl (by omega) (by omega)
      rw [adv_at5 (by omega), adv_at5 (by omega)] at ca
      rw [adv_at3 (by omega), adv_at3 (by omega)] at cb
      obtain ⟨j, j1, j2, j3⟩ := cc ((s : ℤ) - o, -1) (by rw [adv_at4 (by omega), adv_at4 (by omega)]; dsimp only; omega)
        (by rw [adv_at5 (by omega), adv_at5 (by omega)]; dsimp only; omega) (by rw [adv_at3 (by omega), adv_at3 (by omega)]; dsimp only; omega)
      rcases A.typ with t | t | t | ⟨t, far⟩
      · rw [t, show ux 1 = 0 by decide] at es1
        rw [t, show uy 1 = 1 by decide] at es2
        exact w.simple (s - 1) j (by omega) (by omega) (by rw [j3]; exact pt.2 ⟨by omega, by omega⟩)
      · exact ty t
      · exact A.older t j (by omega) (by omega) j3
      · omega
  · -- directions -3, -9, ...
    exfalso
    have o2 := T.out (i := o + K + 2) (k := h) (by omega) (by
      rcases Nat.eq_or_lt_of_le s1 with c' | c'
      · rw [c'] at s2; omega
      · exact c') hn (by omega)
    rw [adv_at5 (by omega), adv_at5 (by omega)] at o2 ql
    omega
  · -- directions -2, -8, ...
    exfalso
    by_cases d2 : w.D h = -2
    · have dn := A.down (h - (o + K)) (by omega) (by rw [show o + K + (h - (o + K)) = h by omega]; omega)
      rw [show o + K + (h - (o + K)) = h by omega] at dn
      have y2 := adv_ku 2 (w.D h) (w.p h) t
      rw [← hq, d2, show advance 2 (u (-2)) = -1 by decide, adv_at2 (by norm_num), adv_at2 (by norm_num)] at y2
      omega
    · have o2 := A.eight h1 hn (by omega) c
      rw [adv_at0 (by omega), adv_at0 (by omega)] at ql
      omega
  · -- directions -7, -13, ...
    have o2 := A.seven h1 hn (by omega) c
    rw [adv_at1 (by omega), adv_at1 (by omega)] at ql
    have eK : E = K := by omega
    exact Or.inr (Or.inr ⟨eK, by omega, A.fence (by omega) h1 hn (by omega) c (by omega)⟩)

end Around

end Walk

end KagomeFront
