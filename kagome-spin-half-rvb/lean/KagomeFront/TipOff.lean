/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Turned
import KagomeFront.Moves2

/-! # Section 9 (b): the end of an older line is not on the new last ray

`T = fin k` is the end of the older line at the corner number `k + 1`.  The path from `T` over this corner to the target line is simple, because `T` is not on the path (`Board.Fine.ends_`), and it turns at the corner by
at most two units, also at a left corner of 120 degrees (`Walk.fromEnd`): so no node beside the corner is needed.  `back_from_ray` for this path gives `D (k + 1) ≤ g - 2` if `T` is on the new ray (`end_on_ray`); then the
corner was cut at least two phases ago and lies behind the front, the new ray does not (`tip_off`).  Random test of `end_on_ray`:  -/

namespace KagomeFront

namespace Walk

variable {n : ℕ}

/-- the path from the end of the older line at the corner number `k + 1` back to this corner and on -/
def fromEnd (w : Walk n) (k : ℕ) (hk : k + 1 < n) (tu : w.D (k + 1) ≠ w.D k) (free : ∀ i, i ≤ n → w.p i ≠ w.fin k) : Walk (n - k) where
  p i := if i = 0 then w.fin k else w.p (k + i)
  D i := if i = 0 then (if w.D (k + 1) < w.D k then w.D k - 3 else w.D k + 3) else w.D (k + i)
  step i hi := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · rw [if_neg (by omega), if_pos rfl, if_pos rfl]
      change w.p (k + 1) = w.p (k + 1) + u (w.D k) + u _
      split_ifs
      · exact (u_opp (by omega)).symm
      · exact (u_opp (by omega)).symm
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact w.step (k + i) (by omega)
  simple i j hij hj := by
    rw [if_neg (show ¬ j = 0 by omega)]
    split_ifs with h
    · exact (free _ (by omega)).symm
    · exact w.simple _ _ (by omega) (by omega)
  turn i hi := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · have t := w.turn k hk
      rw [if_neg (by omega), if_pos rfl]
      change -2 ≤ w.D (k + 1) - _ ∧ w.D (k + 1) - _ ≤ 2
      split_ifs <;> omega
    · rw [if_neg (by omega), if_neg (by omega)]; exact w.turn (k + i) (by omega)

/-- **The end of an older line on the new ray** belongs to a ray that is followed by a direction of at most `g - 2`. -/
theorem end_on_ray (w : Walk n) {g : ℤ} (high : ∀ i, i < n → advance g (w.p i) < advance g (w.p n)) {c k t : ℕ} (kc : k + 1 < c) (cn : c < n) (ray : ∀ j, c ≤ j → j < n → w.D j = g)
    (b1 : g ≤ w.D (c - 1)) (b2 : w.D (c - 1) ≤ g + 1) (tu : w.D (k + 1) ≠ w.D k) (free : ∀ i, i ≤ n → w.p i ≠ w.fin k)
    (miss : ∀ j, k < j → j < c → ∀ t' : ℕ, 1 ≤ t' → w.p j ≠ w.p c + ku t' (g + 1)) (ht : 1 ≤ t) (e : w.fin k = w.p c + ku t (g + 1)) : w.D (k + 1) ≤ g - 2 := by
  have hk : k + 1 < n := by omega
  have p0 : (w.fromEnd k hk tu free).p 0 = w.fin k := by first | exact if_pos rfl | rfl | simp [fromEnd]
  have pj : ∀ j, 1 ≤ j → (w.fromEnd k hk tu free).p j = w.p (k + j) := fun j hj => if_neg (by omega)
  have Dj : ∀ j, 1 ≤ j → (w.fromEnd k hk tu free).D j = w.D (k + j) := fun j hj => if_neg (by omega)
  have adv0 : advance g (w.fin k) = advance g (w.p c) := by rw [e]; exact advance_side g _ t
  have ec : k + (c - k) = c := by omega
  have en : k + (n - k) = n := by omega
  have B : (w.fromEnd k hk tu free).D 0 ≤ g - 3 := by
    refine back_from_ray (g := g) (c := c - k) (t := t) (fun i hi => ?_) (by omega) (by omega) (fun j j1 j2 => ?_) ?_ ?_ ht ?_ (fun j j1 j2 t' t1 t2 => ?_)
    · rw [pj (n - k) (by omega), en]
      rcases Nat.eq_zero_or_pos i with rfl | h
      · rw [p0, adv0]; exact high c cn
      · rw [pj i h]; exact high _ (by omega)
    · rw [Dj j (by omega)]; exact ray _ (by omega) (by omega)
    · rw [Dj _ (by omega), show k + (c - k - 1) = c - 1 by omega]; omega
    · rw [Dj _ (by omega), show k + (c - k - 1) = c - 1 by omega]; exact b2
    · rw [p0, pj _ (by omega), ec]; exact e
    · rw [pj j j1, pj (c - k) (by omega), ec]; exact miss _ (by omega) (by omega) t' t1
  have D0 : (w.fromEnd k hk tu free).D 0 = if w.D (k + 1) < w.D k then w.D k - 3 else w.D k + 3 := by first | exact if_pos rfl | rfl | simp [fromEnd]
  rw [D0] at B
  have tn := w.turn k hk
  split_ifs at B with r
  · by_contra hh
    have e1 : w.D k = g := by omega
    have e2 : w.D (k + 1) = g - 1 := by omega
    have st := w.step (k + 1) (by omega)
    rcases Nat.eq_or_lt_of_le (show k + 2 ≤ c by omega) with q | q
    · rw [← q, show k + 2 - 1 = k + 1 by omega] at b1; omega
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have m := (u_mid (w.p (k + 1)) (g - 1)).1
      rw [show g - 1 + 2 = g + 1 by ring, show g - 1 + 1 = g by ring] at m
      have e3 : w.p (k + 2) = w.p c + ku t' (g + 1) := by
        apply add_right_cancel (b := u (g + 1))
        rw [ku_succ, ← e, show w.p (k + 2) = w.p (k + 1) + u (w.D (k + 1)) from st, e2, m]
        change _ = w.p (k + 1) + u (w.D k)
        rw [e1]
      rcases Nat.eq_zero_or_pos t' with rfl | h'
      · rw [ku_zero] at e3; exact w.simple _ _ q cn.le e3
      · exact miss (k + 2) (by omega) q t' h' e3
  · omega

end Walk

variable {c : Params} {K Kf : ℝ} {Λ : Law} {ι : Type*} [Fintype ι] {C : Coins (State c K Kf Λ) ι}

/-- **No end of an older line on the new last ray**, for every corner of the path before its start `z` (the last corner of the plan, or the node before the front). -/
theorem tip_off (h : Room c K Kf) (hK : K ≤ c.η * Kf) {s : State c K Kf Λ} (h5 : s.ph ≤ 5) (ns : ¬ s.start) (S : (ruleOf C).Sector c s) (d : Due s) (R : Round s) (E : s.B.Tagged s.tag)
    {z : ℕ} (z1 : s.B.o ≤ z + 1) (z2 : z < s.B.n) (z3 : ∀ k, z ≤ k → k < s.B.n → s.B.Γ.D k = s.B.g) (b1 : s.B.g ≤ s.B.Γ.D (z - 1)) (b2 : s.B.Γ.D (z - 1) ≤ s.B.g + 1)
    {k t : ℕ} (k1 : s.B.a ≤ k) (k2 : k + 1 < z) (tu : s.B.Γ.D (k + 1) ≠ s.B.Γ.D k) (free : ∀ i, i ≤ s.B.n → s.B.Γ.p i ≠ s.B.Γ.fin k) (ht : 1 ≤ t) :
    s.B.Γ.fin k ≠ s.B.Γ.p z + ku t (s.B.g + 1) := by
  intro e
  have D1 := s.B.Γ.end_on_ray s.B.target k2 z2 z3 b1 b2 tu free
    (fun j j1 j2 t' ht' => ray_chain h hK h5 ns S d R E z1 z2 z3 (by omega) b2 (i := j) (by omega) j2 ht') ht e
  have d0 := s.dir_eq
  rw [if_pos h5] at d0
  rcases Nat.lt_or_ge (k + 1) s.B.o with io | io
  · have e1 := E (k + 1) (by omega) io
    have g1 := tag_ge h R (by omega) (i := k + 2) (by omega) (by omega)
    have tl := s.tag_le (k + 2) (by omega) (by omega)
    obtain ⟨r1, r2⟩ := R (k + 2) (by omega) (by omega) (by omega)
    have po := plan_pos' h hK h5 ns S d z1 z2.le
    have a1 := advance_side s.B.g (s.B.Γ.p z) t
    rw [← e] at a1
    have q1 : advance s.B.g (s.B.Γ.fin k) = advance s.B.g (s.B.Γ.p (k + 1)) + adv s.B.g (ux (s.B.Γ.D k)) (uy (s.B.Γ.D k)) := advance_add _ _ _
    have q2 : advance s.B.g (s.B.Γ.p (k + 2)) = advance s.B.g (s.B.Γ.p (k + 1)) + adv s.B.g (ux (s.B.Γ.D (k + 1))) (uy (s.B.Γ.D (k + 1))) := by
      rw [show s.B.Γ.p (k + 2) = _ from s.B.Γ.step (k + 1) (by omega)]; exact advance_add _ _ _
    have q3 := adv_le_one s.B.g (s.B.Γ.D k)
    have q4 := adv_ge s.B.g (s.B.Γ.D (k + 1))
    have a2 := advance_opp (s.tag (k + 2) : ℤ) (s.B.Γ.p (k + 2))
    have a3 := advance_opp3 (s.tag (k + 2) : ℤ) (s.B.Γ.p (k + 2))
    have hn := h.n; have hf := h.Kf2
    unfold av at r1 r2
    have r3 : (2 : ℤ) ≤ advance ((s.tag (k + 2) : ℤ) - 1) (s.B.Γ.p (k + 2)) := by
      have : (2 : ℝ) ≤ ((advance ((s.tag (k + 2) : ℤ) - 1) (s.B.Γ.p (k + 2)) : ℤ) : ℝ) := by linarith
      exact_mod_cast this
    have r4 : (2 : ℤ) ≤ advance (s.tag (k + 2) : ℤ) (s.B.Γ.p (k + 2)) := by
      have : (2 : ℝ) ≤ ((advance (s.tag (k + 2) : ℤ) (s.B.Γ.p (k + 2)) : ℤ) : ℝ) := by linarith
      exact_mod_cast this
    rw [show k + 1 + 1 = k + 2 by ring] at e1
    rcases (show (s.tag (k + 2) : ℤ) + 2 = s.B.g ∨ (s.tag (k + 2) : ℤ) + 3 = s.B.g by omega) with q | q
    · rw [q] at a2; omega
    · rw [q] at a3; omega
  · have := s.B.plan_ge (s.B.n - (k + 1) - 1) (k + 1) (by omega) io
    omega

end KagomeFront
