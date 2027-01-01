/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LegalPlan

/-! # The first plan `N` keeps away from the ends of the older lines (text item 21)

`right_off`: a node beside the chain on its right side, at a corner other than the start of `N`, is not on `N`.  (Go from the corner to this node and back along `N` to its last node on `Γ`: this walk leaves `Γ`
to the right, but `N` leaves `Γ` to the left there.)  `own_off`: `N` does not come back to the tip at its own start.  `self_off`: nor to the end of the older line, if it starts at
a left corner.  `first_full`: so the conditions `stub`, `own` of `full` hold. -/

namespace KagomeFront

variable {n a o σ y : ℕ} {g : ℤ} {Dead : ℤ × ℤ → Prop}

/-- one edge to the right of a path -/
theorem OnRight.start {P : Walk n} {k : ℕ} {e : ℤ} (base : ∀ i, i ≤ n → advance g (P.p 0) ≤ advance g (P.p i)) (target : ∀ i, i ≤ n → advance g (P.p i) ≤ advance g (P.p n)) (hk : 1 ≤ k) (hkn : k ≤ n)
    (t : -2 ≤ e - P.D (k - 1) ∧ e - P.D (k - 1) ≤ 2) (r : e < P.D k) (off : ∀ j, j ≤ n → P.p j ≠ P.p k + u e) (low : advance g (P.p 0) ≤ advance g (P.p k + u e))
    (high : advance g (P.p k + u e) ≤ advance g (P.p n)) : OnRight P g k (P.p k + u e) := by
  have new : ∀ i, i ≤ k → (P.take k hkn).p i ≠ P.p k + u e := fun i hi => off i (by omega)
  have tt : ∀ i, i + 1 = k → -2 ≤ e - (P.take k hkn).D i ∧ e - (P.take k hkn).D i ≤ 2 := fun i hi => by
    change -2 ≤ e - P.D i ∧ e - P.D i ≤ 2; rw [show i = k - 1 by omega]; exact t
  have pe : ∀ i, i ≤ k → ((P.take k hkn).grow (P.p k + u e) e rfl new tt).p i = P.p i := fun i hi => Walk.grow_p _ _ _ _ _ _ hi
  have pn : ((P.take k hkn).grow (P.p k + u e) e rfl new tt).p (k + 1) = P.p k + u e := Walk.grow_end _ _ _ _ _ _
  have De : ∀ i, i < k → ((P.take k hkn).grow (P.p k + u e) e rfl new tt).D i = P.D i := fun i hi => Walk.grow_D _ _ _ _ _ _ hi
  have Dn : ((P.take k hkn).grow (P.p k + u e) e rfl new tt).D k = e := Walk.grow_last _ _ _ _ _ _
  refine ⟨k + 1, (P.take k hkn).grow (P.p k + u e) e rfl new tt, ⟨by omega, pe, De, by rw [Dn]; exact r, pn, fun i i1 i2 j hj => ?_, fun i hi => ?_, fun i hi => ?_⟩⟩
  · rw [show i = k + 1 by omega, pn]; exact off j hj
  · rcases Nat.lt_or_ge k i with h | h
    · rw [show i = k + 1 by omega, pn]; exact low
    · rw [pe i h]; exact base i (by omega)
  · rcases Nat.lt_or_ge k i with h | h
    · rw [show i = k + 1 by omega, pn]; exact high
    · rw [pe i h]; exact target i (by omega)

namespace VirtualPlan

variable {n₁ n₂ : ℕ} (f : VirtualPlan g n₁ n₂ y o)

/-- **A node on the right side of the chain is not on `N`.** -/
theorem right_off (hR : f.RightN) (py : 1 ≤ y) {κ j : ℕ} {c : ℤ} (k1 : 1 ≤ κ) (k2 : κ ≤ o) (cr : c < f.v.D κ) (t : -2 ≤ c - f.v.D (κ - 1) ∧ c - f.v.D (κ - 1) ≤ 2)
    (off : ∀ i, i ≤ n₁ → f.v.p i ≠ f.v.p κ + u c) (low : advance g (f.v.p 0) ≤ advance g (f.v.p κ + u c)) (high : advance g (f.v.p κ + u c) ≤ advance g (f.v.p n₁)) (left : f.v.D y < f.w.D y)
    (yj : y < j) (jn : j ≤ n₂) (hκ : κ ≠ y ∨ ∃ r i, y < r ∧ r ≤ j ∧ i ≤ n₁ ∧ f.w.p r = f.v.p i) : f.w.p j ≠ f.v.p κ + u c := by
  classical
  intro e
  have on := f.o_lt; have yo := f.y_le; have lt := f.lt_w
  have p0 : f.w.p 0 = f.v.p 0 := f.same_p 0 (by omega)
  let Q : ℕ → Prop := fun r => y ≤ r ∧ ∃ i, i ≤ n₁ ∧ f.w.p r = f.v.p i
  have q0 : Q y := ⟨le_rfl, y, by omega, f.same_p y le_rfl⟩
  -- the last node of `N` on `Γ` before the node in question
  obtain ⟨s, ⟨sy, i, i1, i2⟩, sj, mx⟩ : ∃ s, Q s ∧ s ≤ j ∧ ∀ r, s < r → r ≤ j → ¬ Q r :=
    ⟨Nat.findGreatest Q j, Nat.findGreatest_spec (P := Q) yj.le q0, Nat.findGreatest_le j, fun r r1 r2 => Nat.findGreatest_is_greatest r1 r2⟩
  have sj' : s < j := by
    rcases Nat.eq_or_lt_of_le sj with h | h
    · exfalso; rw [h, e] at i2; exact off i i1 i2.symm
    · exact h
  have free : ∀ r, s < r → r ≤ j → ∀ i, i ≤ n₁ → f.v.p i ≠ f.w.p r := fun r r1 r2 i h1 h2 => mx r r1 r2 ⟨by omega, i, h1, h2.symm⟩
  obtain ⟨I, rfl, hA⟩ := f.arrived hR (s - y) s (by omega) (by omega) i i1 i2
  have In : I + 1 < n₁ := by
    rcases Nat.eq_or_lt_of_le i1 with h | h
    · exfalso
      have := f.only_end s (by omega)
      rw [i2, h, f.same_target] at this; exact lt_irrefl _ this
    · exact h
  rcases Nat.lt_or_ge κ (I + 1) with h | h
  · have st := OnRight.start f.base_v f.target.1 k1 (by omega) t cr off low high
    have all : ∀ d, d < j - s → OnRight f.v g κ (f.w.p (j - d)) := by
      intro d
      induction d with
      | zero => intro _; rw [Nat.sub_zero, e]; exact st
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have stp := f.w.step (j - (d + 1)) (by omega)
        rw [show j - (d + 1) + 1 = j - d by omega] at stp
        have bk : f.w.p (j - (d + 1)) = f.w.p (j - d) + u (f.w.D (j - (d + 1)) + 3) := by rw [stp]; exact (u_opp (by omega)).symm
        rw [bk]
        refine h1.next (by omega) _ (fun i hi => ?_) ?_ ?_ <;> rw [← bk]
        · exact free _ (by omega) (by omega) i hi
        · rw [← p0]; exact f.base_w _ (by omega)
        · exact f.target.2 _ (by omega)
    obtain ⟨m', W, Fl⟩ := all (j - s - 1) (by omega)
    rw [show j - (j - s - 1) = s + 1 by omega] at Fl
    have stp := f.w.step s (by omega)
    have bk : f.v.p (I + 1) = W.p m' + u (f.w.D s + 3) := by rw [Fl.ends, stp, ← i2]; exact (u_opp (by omega)).symm
    obtain ⟨κ', x1, -, x4⟩ := hit_numbers W k1 Fl.lt.le h i1 f.base_v f.target.1 Fl.same_p Fl.same_D Fl.off Fl.low Fl.high bk
    have r := Fl.right
    rw [if_pos Fl.lt] at x4
    obtain ⟨-, x5, x6⟩ := x4 (by omega)
    have x5 := x5 r
    have x6 := x6 In
    obtain ⟨g1, g2, g3⟩ := f.goes_on hR hA (by omega) In
    omega
  · have sy' : s = y := by
      by_contra hs
      exact f.last_contact (I + 1) s (by omega) (by omega) (by omega) i2.symm
    have Iy : I + 1 = y := f.v.index_eq (by omega) (by omega) (by rw [← i2, sy']; exact f.same_p y le_rfl)
    have κy : κ ≠ y := by
      rcases hκ with h' | ⟨r, i', r1, r2, r3, r4⟩
      · exact h'
      · exact absurd r4.symm (free r (by omega) r2 i' r3)
    obtain ⟨κ', x1, -, x4⟩ := hit_numbers (P := f.v) (i := y) (j := κ - 1) (f.w.take j jn) py yj.le (by omega) (by omega) f.base_v f.target.1 f.same_p f.same_D
      (fun r r1 r2 => free r (by omega) r2) (fun r hr => by rw [← p0]; exact f.base_w r (by omega)) (fun r hr => f.target.2 r (by omega))
      (e := c + 3) (by rw [show κ - 1 + 1 = κ by omega]; change _ = f.w.p j + _; rw [e]; exact (u_opp (by omega)).symm)
    have tk : (f.w.take j jn).D y = f.w.D y := rfl
    rw [if_pos yj, tk] at x4
    obtain ⟨x5, -, x6⟩ := x4 (by omega)
    have x5 := x5 left
    have x6 := x6 (by omega)
    rw [show κ - 1 + 1 = κ by omega] at x6
    omega

/-- `N` leaves the chain to the left, also at the front, because the end of the lost edge is dead -/
theorem goes_left (L : Lost f.v g a o Dead) (alive : ∀ j, y < j → j ≤ n₂ → ¬ Reach f.v o Dead (f.w.p j)) : f.v.D y < f.w.D y := by
  have lt := f.lt_w; have yo := f.y_le; have on := f.o_lt
  refine f.leaves_to_the_left fun h => ?_
  rcases Nat.lt_or_ge y o with h' | h'
  · exact f.last_contact (y + 1) (y + 1) (by omega) (by omega) (by omega) h.symm
  · have yo' : y = o := by omega
    refine alive (y + 1) (by omega) (by omega) ?_
    have e : f.v.p y + u (f.v.D y) = f.v.p o + u (f.v.D o) := congrArg (fun i => f.v.p i + u (f.v.D i)) yo'
    rw [h, f.v.step y (by omega), e]; exact Reach.first _ L.one

/-- **`N` does not come back to the tip at its own start.** -/
theorem own_off (hR : f.RightN) (L : Lost f.v g a o Dead) (ay : a < y) (alive : ∀ j, y < j → j ≤ n₂ → ¬ Reach f.v o Dead (f.w.p j)) (cl : f.v.D (y - 1) < f.w.D y)
    (cy : f.v.D y = f.v.D (y - 1) - 1) {j : ℕ} (yj : y < j) (jn : j ≤ n₂) : f.w.p j ≠ f.v.fin (y - 1) := by
  intro e
  have lt := f.lt_w; have yo := f.y_le; have on := f.o_lt
  have e' : f.w.p j = f.v.p y + u (f.v.D (y - 1)) := by rw [e]; unfold Walk.fin; rw [show y - 1 + 1 = y by omega]
  have sD : f.w.D (y - 1) = f.v.D (y - 1) := f.same_D (y - 1) (by omega)
  obtain ⟨c, hc⟩ : ∃ c, f.v.D (y - 1) = c := ⟨_, rfl⟩
  rw [hc] at cl cy e' sD
  have sp : f.w.p y = f.v.p y := f.same_p y le_rfl
  have fy := L.far y yo
  have jn' : j < n₂ := by
    rcases Nat.eq_or_lt_of_le jn with h | h
    · exfalso
      have h2 : f.w.p j = f.w.p n₂ := congrArg f.w.p h
      have h3 := f.same_target
      rw [← h2, e', advance_u] at h3
      have := adv_le_one g c; omega
    · exact h
  have tw : ∀ r, r ≤ n₂ → advance g (f.w.p r) ≤ advance g (f.w.p n₂) := fun r hr => by rw [f.same_target]; exact f.target.2 r hr
  have tn := f.w.turn (y - 1) (by omega)
  rw [show y - 1 + 1 = y by omega, sD] at tn
  obtain ⟨κ', x1, ⟨x2, x3⟩, x4⟩ := hit_numbers (P := f.w) (i := y) (j := j - 1) (f.w.take y lt.le) (by omega) le_rfl (by omega) (by omega) f.base_w tw (fun _ _ => rfl) (fun _ _ => rfl)
    (fun r r1 r2 => by omega) (fun r hr => f.base_w r (by omega)) (fun r hr => tw r (by omega)) (e := c) (by rw [show j - 1 + 1 = j by omega, e', ← sp]; rfl)
  change -2 ≤ c + κ' - f.w.D (y - 1) at x2
  change c + κ' - f.w.D (y - 1) ≤ 2 at x3
  rw [if_neg (lt_irrefl _)] at x4
  obtain ⟨-, x5, x6⟩ := x4 (by omega)
  have x5 := x5 (by omega)
  have x6 := x6 (by omega)
  rw [show j - 1 + 1 = j by omega] at x6
  have rj := hR (j - 1) (by omega) (by omega)
  rw [show j - 1 + 1 = j by omega] at rj
  have cases : f.w.D j = c - 2 ∨ f.w.D (j - 1) = c - 1 := by omega
  rcases cases with h | h
  · -- the next node is the next node of `Γ`
    have s1 := f.w.step j jn'
    have s2 := f.v.step y (by omega)
    have v := (u_mid (f.v.p y) (c - 2)).2
    rw [show c - 2 + 2 = c by ring, show c - 2 + 1 = c - 1 by ring] at v
    rw [h, e', v] at s1
    rw [cy] at s2
    have s3 : f.w.p (j + 1) = f.v.p (y + 1) := s1.trans s2.symm
    rcases Nat.lt_or_ge y o with h' | h'
    · exact f.last_contact (y + 1) (j + 1) (by omega) (by omega) (by omega) s3.symm
    · have yo' : y = o := by omega
      refine alive (j + 1) (by omega) (by omega) ?_
      have e2 : f.v.p y + u (f.v.D y) = f.v.p o + u (f.v.D o) := congrArg (fun i => f.v.p i + u (f.v.D i)) yo'
      rw [s3, f.v.step y (by omega), e2]; exact Reach.first _ L.one
  · -- at least one edge in the direction `c + 1` and one in the direction `c`: too far to the left
    have v0 : adv (c + 1) (ux (c - 1)) (uy (c - 1)) = 0 := by
      rcases adv_cases (c + 1) (ux (c - 1)) (uy (c - 1)) with k | k | k | k | k | k <;> rcases u_cases (c - 1) with h | h | h | h | h | h <;> omega
    have v1 := adv_prev (c + 1)
    rw [show c + 1 - 1 = c by ring] at v1
    have v2 := adv_u_self (c + 1) (c + 1) rfl
    have v3 := (adv_two (c + 1)).2
    rw [show c + 1 + 1 = c + 2 by ring] at v3
    have inc : ∀ r, y ≤ r → r ≤ j - 1 → (f.w.D r = c + 2 ∧ advance (c + 1) (f.w.p (r + 1)) = advance (c + 1) (f.w.p r)) ∨ (f.w.D r = c + 1 ∧ advance (c + 1) (f.w.p (r + 1)) = advance (c + 1) (f.w.p r) + 1) ∨
        (f.w.D r = c ∧ advance (c + 1) (f.w.p (r + 1)) = advance (c + 1) (f.w.p r) + 1) ∨ (f.w.D r = c - 1 ∧ advance (c + 1) (f.w.p (r + 1)) = advance (c + 1) (f.w.p r)) := by
      intro r r1 r2
      have a1 := f.w.right_antitone hR r1 r2 (by omega)
      have a2 := f.w.right_antitone hR le_rfl r1 (by omega)
      have st := congrArg (advance (c + 1)) (f.w.step r (by omega))
      rw [advance_u] at st
      rcases (by omega : f.w.D r = c + 2 ∨ f.w.D r = c + 1 ∨ f.w.D r = c ∨ f.w.D r = c - 1) with q | q | q | q <;> rw [q] at st
      · exact Or.inl ⟨q, by omega⟩
      · exact Or.inr (Or.inl ⟨q, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨q, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨q, by omega⟩))
    have key : ∀ r, y ≤ r → r ≤ j - 1 → (f.w.D r = c + 2 ∧ advance (c + 1) (f.w.p y) ≤ advance (c + 1) (f.w.p (r + 1))) ∨ (f.w.D r = c + 1 ∧ advance (c + 1) (f.w.p y) + 1 ≤ advance (c + 1) (f.w.p (r + 1))) ∨
        (f.w.D r ≤ c ∧ advance (c + 1) (f.w.p y) + 2 ≤ advance (c + 1) (f.w.p (r + 1))) := by
      intro r r1
      induction r, r1 using Nat.le_induction with
      | base => intro r2; have := inc y le_rfl r2; omega
      | succ r r1 ih =>
        intro r2
        have a1 := ih (by omega)
        have a2 := inc (r + 1) (by omega) r2
        have a3 := hR r r1 (by omega)
        omega
    have a1 := key (j - 1) (by omega) le_rfl
    rw [show j - 1 + 1 = j by omega, e', advance_u, v1, sp] at a1
    omega

/-- **`N` does not come back to the end of the older line at its own start, if it starts at a left corner** (the case that was called `self`).  The chain up to `y`, the edge to this end and `N` behind it form a
second path `Q` to the target line.  `Γ` leaves `y` on the left side of `Q` and on the right side of `N`.  So at its first contact with `N` behind this end, or on the target line, it would have to be on both sides. -/
theorem self_off (L : Lost f.v g a o Dead) (cy : f.v.D (y - 1) < f.v.D y) (cl : f.v.D y < f.w.D y) {j : ℕ} (yj : y < j) (jn : j ≤ n₂)
    (free : ∀ r i, y < r → r ≤ j → i ≤ n₁ → f.w.p r ≠ f.v.p i) : f.w.p j ≠ f.v.fin (y - 1) := by
  classical
  intro e
  have lt := f.lt_w; have yo := f.y_le; have on := f.o_lt; have po := f.pos
  have e' : f.w.p j = f.v.p y + u (f.v.D (y - 1)) := by rw [e]; unfold Walk.fin; rw [show y - 1 + 1 = y by omega]
  have sD : f.w.D (y - 1) = f.v.D (y - 1) := f.same_D (y - 1) (by omega)
  obtain ⟨c, hc⟩ : ∃ c, f.v.D (y - 1) = c := ⟨_, rfl⟩
  rw [hc] at cy e' sD
  have sp : f.w.p y = f.v.p y := f.same_p y le_rfl
  have p0 : f.w.p 0 = f.v.p 0 := f.same_p 0 (by omega)
  have fy := L.far y yo
  have jn' : j < n₂ := by
    rcases Nat.eq_or_lt_of_le jn with h | h
    · exfalso
      have h2 : f.w.p j = f.w.p n₂ := congrArg f.w.p h
      have h3 := f.same_target
      rw [← h2, e', advance_u] at h3
      have := adv_le_one g c; omega
    · exact h
  have tw : ∀ r, r ≤ n₂ → advance g (f.w.p r) ≤ advance g (f.w.p n₂) := fun r hr => by rw [f.same_target]; exact f.target.2 r hr
  obtain ⟨κ', x1, ⟨x2, x3⟩, x4⟩ := hit_numbers (P := f.w) (i := y) (j := j - 1) (f.w.take y lt.le) (by omega) le_rfl (by omega) (by omega) f.base_w tw (fun _ _ => rfl) (fun _ _ => rfl)
    (fun r r1 r2 => by omega) (fun r hr => f.base_w r (by omega)) (fun r hr => tw r (by omega)) (e := c) (by rw [show j - 1 + 1 = j by omega, e', ← sp]; rfl)
  change -2 ≤ c + κ' - f.w.D (y - 1) at x2
  change c + κ' - f.w.D (y - 1) ≤ 2 at x3
  rw [if_neg (lt_irrefl _)] at x4
  obtain ⟨-, -, x6⟩ := x4 (by omega)
  have x6 := x6 (by omega)
  rw [show j - 1 + 1 = j by omega] at x6
  have κ0 : κ' = 0 := by omega
  rw [κ0, add_zero] at x6
  -- the second path
  have new : ∀ i, i ≤ y → (f.v.take y (by omega)).p i ≠ f.w.p j := fun i hi h => f.w.simple i j (by omega) jn ((f.same_p i hi).trans h)
  have tt : ∀ i, i + 1 = y → -2 ≤ c - (f.v.take y (by omega)).D i ∧ c - (f.v.take y (by omega)).D i ≤ 2 := fun i hi => by
    change -2 ≤ c - f.v.D i ∧ c - f.v.D i ≤ 2; rw [show i = y - 1 by omega, hc]; omega
  obtain ⟨W, Wp, We, WD, Wl⟩ : ∃ W : Walk (y + 1), (∀ i, i ≤ y → W.p i = f.v.p i) ∧ W.p (y + 1) = f.w.p j ∧ (∀ i, i < y → W.D i = f.v.D i) ∧ W.D y = c :=
    ⟨(f.v.take y (by omega)).grow (f.w.p j) c e' new tt, fun i hi => Walk.grow_p _ _ _ _ _ _ hi, Walk.grow_end _ _ _ _ _ _, fun i hi => Walk.grow_D _ _ _ _ _ _ hi, Walk.grow_last _ _ _ _ _ _⟩
  have ap : ∀ i k, i ≤ y → 1 ≤ k → k ≤ n₂ - j → W.p i ≠ f.w.p (j + k) := fun i k h1 h2 h3 h =>
    f.w.simple i (j + k) (by omega) (by omega) ((f.same_p i h1).trans ((Wp i h1).symm.trans h))
  have tu : -2 ≤ f.w.D j + 0 - W.D y ∧ f.w.D j + 0 - W.D y ≤ 2 := by rw [Wl]; omega
  obtain ⟨Q, Qp, Qr, QD, Qy, Qs⟩ : ∃ Q : Walk (y + 1 + (n₂ - j)), (∀ i, i ≤ y → Q.p i = f.v.p i) ∧ (∀ k, Q.p (y + 1 + k) = f.w.p (j + k)) ∧ (∀ i, i < y → Q.D i = f.v.D i) ∧ Q.D y = c ∧
      ∀ k, Q.D (y + 1 + k) = f.w.D (j + k) :=
    ⟨splice W f.w y j (n₂ - j) 0 le_rfl (by omega) (by norm_num) We.symm ap tu,
      fun i hi => (splice_p_left W f.w y j (n₂ - j) 0 le_rfl (by omega) (by norm_num) We.symm ap tu (by omega : i ≤ y + 1)).trans (Wp i hi),
      fun k => splice_p_right W f.w y j (n₂ - j) 0 le_rfl (by omega) (by norm_num) We.symm ap tu k,
      fun i hi => (splice_D_left W f.w y j (n₂ - j) 0 le_rfl (by omega) (by norm_num) We.symm ap tu (by omega : i < y + 1)).trans (WD i hi),
      (splice_D_left W f.w y j (n₂ - j) 0 le_rfl (by omega) (by norm_num) We.symm ap tu (by omega : y < y + 1)).trans Wl,
      fun k => (splice_D_right W f.w y j (n₂ - j) 0 le_rfl (by omega) (by norm_num) We.symm ap tu k).trans (add_zero _)⟩
  have Qb : ∀ i, i ≤ y + 1 + (n₂ - j) → advance g (Q.p 0) ≤ advance g (Q.p i) := fun i hi => by
    rw [Qp 0 (by omega)]
    rcases Nat.lt_or_ge y i with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show y + 1 ≤ i from h)
      rw [Qr, ← p0]; exact f.base_w _ (by omega)
    · rw [Qp i h]; exact f.base_v i (by omega)
  let f₂ : Fork g n₁ (y + 1 + (n₂ - j)) y := ⟨f.v, Q, po, f.lt_v, by omega, Qp, QD, f.base_v, Qb⟩
  have T₂ : f₂.Target := ⟨f.target.1, fun i hi => by
    change advance g (Q.p i) ≤ advance g (f.v.p n₁)
    rcases Nat.lt_or_ge y i with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show y + 1 ≤ i from h)
      rw [Qr]; exact f.target.2 _ (by omega)
    · rw [Qp i h]; exact f.target.1 i (by omega)⟩
  have hQ : f₂.w.D y < f₂.v.D y := by change Q.D y < f.v.D y; rw [Qy]; exact cy
  by_cases hm : ∃ r, y + 1 ≤ r ∧ r ≤ n₂ ∧ ∃ i, y ≤ i ∧ i ≤ n₁ ∧ f.v.p i = f.w.p r
  · obtain ⟨h1, h2, i, h3, h4, h5⟩ := Nat.find_spec hm
    have hmin : ∀ m, m < Nat.find hm → ¬(y + 1 ≤ m ∧ m ≤ n₂ ∧ ∃ i, y ≤ i ∧ i ≤ n₁ ∧ f.v.p i = f.w.p m) := fun m hm' => Nat.find_min hm hm'
    generalize Nat.find hm = r at h1 h2 h5 hmin
    have jr : j < r := by
      by_contra h
      exact free r i (by omega) (by omega) h4 h5.symm
    have iy : i ≠ y := by
      rintro rfl
      exact f.w.simple i r (by omega) h2 (sp.trans h5)
    obtain ⟨b, rfl⟩ : ∃ b, r = b + 1 := ⟨r - 1, by omega⟩
    obtain ⟨A, rfl⟩ : ∃ A, i = A + 1 := ⟨i - 1, by omega⟩
    obtain ⟨c1, -, -⟩ := f.toFork.first_contact f.target (a := A) (b := b) (by omega) h4 (by omega) h2 h5.symm (fun i' j' a1 a2 a3 a4 h => hmin j' (by omega) ⟨a3, by omega, i', a1, a2, h⟩) (by omega)
    obtain ⟨-, c2, -⟩ := f₂.first_contact T₂ (a := A) (b := y + 1 + (b - j)) (by omega) h4 (by omega) (by omega)
      (by change Q.p (y + 1 + (b - j + 1)) = f.v.p (A + 1); rw [Qr, show j + (b - j + 1) = b + 1 by omega]; exact h5.symm)
      (fun i' j' a1 a2 a3 a4 h => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le a3
        change f.v.p i' = Q.p (y + 1 + k) at h
        rw [Qr] at h
        exact hmin (j + k) (by omega) ⟨by omega, by omega, i', a1, a2, h⟩) hQ.ne'
    have c1 := c1 cl
    have c2 := c2 hQ
    change 1 ≤ Q.D (y + 1 + (b - j)) - f.v.D A ∧ _ at c2
    rw [Qs, show j + (b - j) = b by omega] at c2
    omega
  · have e1 := (f.toFork.ends_on_its_side f.target f.same_target (fun i j a1 a2 a3 a4 h => hm ⟨j, a3, a4, i, a1, a2, h⟩)).1 cl
    have qe : Q.p (y + 1 + (n₂ - j)) = f.w.p n₂ := by rw [Qr, show j + (n₂ - j) = n₂ by omega]
    have e2 := (f₂.ends_on_its_side T₂ (by change advance g (Q.p _) = _; rw [qe]; exact f.same_target) (fun i' j' a1 a2 a3 a4 h => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le a3
        change f.v.p i' = Q.p (y + 1 + k) at h
        rw [Qr] at h
        exact hm ⟨j + k, by omega, by omega, i', a1, a2, h⟩)).2 hQ
    change advance (g + 2) (Q.p _) < advance (g + 2) (f.v.p n₁) at e2
    rw [qe] at e2
    exact lt_asymm e1 e2

/-- **The first plan has the form that the procedure keeps.**  `oldF`: the old plan does not meet the end of an older line at a left corner (it was legal). -/
theorem first_full (hR : f.RightN) (L : Lost f.v g a o Dead) (ay : a < y) (short : (n₂ : ℤ) - y + advance g (f.v.p a) + σ < advance g (f.v.p n₁))
    (alive : ∀ j, y < j → j ≤ n₂ → ¬ Reach f.v o Dead (f.w.p j))
    (rim : y = o → ∀ e, Dead (f.v.p o + u e) → (∃ i, i ≤ o ∧ f.v.p i = f.v.p o + u e) ∨ ∃ e', u e' = u e ∧ -2 ≤ e' - f.v.D (o - 1) ∧ e' - f.v.D (o - 1) ≤ 2 ∧ e' < f.w.D o)
    (oldF : ∀ k, a ≤ k → k + 1 ≤ o → f.v.D k < f.v.D (k + 1) → ∀ i, o < i → i ≤ n₁ → f.v.p i ≠ f.v.fin k) :
    Full f.v g a o Dead σ f.w y := by
  have lt := f.lt_w; have yo := f.y_le; have on := f.o_lt
  have left := f.goes_left L alive
  refine f.full hR L ay short alive rim (fun k k1 k2 k3 j j1 j2 => ?_) (fun h1 h2 j j1 j2 => f.own_off hR L ay alive h1 h2 j1 j2)
  have b := L.deep (k + 1) (by omega) (by omega)
  have b' := L.far (k + 1) k2
  have x1 := adv_ge g (f.v.D k)
  have x2 := adv_le_one g (f.v.D k)
  by_cases hy : k + 1 ≠ y ∨ ∃ r i, y < r ∧ r ≤ j ∧ i ≤ n₁ ∧ f.w.p r = f.v.p i
  · refine f.right_off hR (by omega) (κ := k + 1) (c := f.v.D k) (by omega) k2 k3 (by rw [Nat.add_sub_cancel]; omega) (fun i hi => ?_) (by rw [advance_u]; omega) (by rw [advance_u]; omega) left j1 j2 hy
    rcases Nat.lt_or_ge o i with h | h
    · exact oldF k k1 k2 k3 i h hi
    · exact L.ends_ k k1 k2 (by omega) i h
  · have h1 : k + 1 = y := by by_contra h; exact hy (Or.inl h)
    have hk : k = y - 1 := by omega
    have tn := f.w.turn (y - 1) (by omega)
    rw [show y - 1 + 1 = y by omega, f.same_D (y - 1) (by omega)] at tn
    rw [show k + 1 = y from h1, hk] at k3
    rw [hk]
    exact f.self_off L (by omega) left j1 j2 (fun r i r1 r2 r3 r4 => hy (Or.inr ⟨r, i, r1, r2, r3, r4⟩))

end VirtualPlan

end KagomeFront
