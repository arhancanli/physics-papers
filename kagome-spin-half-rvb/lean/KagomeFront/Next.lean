/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Phase

/-! # The next final direction, the base path for `g ≥ 1`, and the end of the walk

Steps (b) to (f) of Section 9 on a typical path. -/

namespace KagomeFront

open Finset

namespace Rule

variable {S ι : Type*} [Fintype ι] {w : Rule S ι} {c : Params}

section

variable (hw : w.Lawful c) (pos : c.Pos) {f : ℕ → S} {a : ℝ} {m m' N : ℕ} (ht : w.Typical c a m m' N f) {τ k g : ℕ} {x : ℝ} (hg : g ≤ 5)
  (E : w.Entry c f τ k g x) (sc : c.Scale a m x)

/-- the first node of the chain is not in front of `e_0` -/
theorem base_behind (hw : w.Lawful c) {s : S} {g : ℕ} (h : w.ph s = g) (h1 : 1 ≤ g) (h5 : g ≤ 5) : av g (w.base s) ≤ 0 := by
  rcases Nat.lt_or_ge g 4 with h' | h'
  · obtain ⟨i, i', e, -⟩ := hw.below s (by omega)
    obtain ⟨-, -, t1, t2, t3⟩ := below_table i i'
    rw [e]
    rcases (show g = 1 ∨ g = 2 ∨ g = 3 by omega) with rfl | rfl | rfl
    · exact t1
    · exact t2
    · exact t3
  · obtain ⟨i, i', e⟩ := hw.above s (by omega) (by omega)
    obtain ⟨t1, t2⟩ := above_table i i'
    rw [e]
    rcases (show g = 4 ∨ g = 5 by omega) with rfl | rfl
    · exact t1
    · exact t2

include hw pos ht hg E sc

/-- **The base path is not met for `g ≥ 1`**: `e_0` lies between, the first node of the chain is not in front of `e_0`, and the front is far in front of it. -/
theorem depth_large (h1 : 1 ≤ g) : ∀ L, k + L ≤ N → w.Runs c f k L → w.X c (f (k + L)) ≤ 2 * x → w.V (f (k + L)) ≤ w.V (f k) + a - c.q / 2 * L →
      w.fB c f g k - 13 * x ≤ c.η * (av g (w.goal (f (k + L))) - w.r (f (k + L))) →
      ¬ w.failed c (f (k + L)) ∧ w.X c (f (k + L)) + c.J + c.K₁ + c.K₃ < c.η * w.depth (f (k + L)) := by
  intro L hL R hX _ low
  obtain ⟨z1, z2, z3, z4⟩ := size_facts hw pos ht hg E sc
  have ph := (runs_phase hw ht hg E hL R L le_rfl).1
  refine ⟨fun h => by have := h.1; omega, ?_⟩
  have b := base_behind hw ph h1 hg
  have hK := sc.K
  have := pos.K₂; have := pos.K₀; have := sc.one
  have b' := mul_nonneg pos.η.le (neg_nonneg.mpr b)
  unfold depth
  rw [dir_of ph hg]
  linarith

/-- **Step (b): the next final direction.** -/
theorem next_entry (hg4 : g ≤ 4) {L : ℕ} (hL : k + L + 1 ≤ N) (F : w.Ended c f k g L x) : w.Entry c f τ (k + L + 1) (g + 1) ((30 + 4 * c.K₂) * x) := by
  obtain ⟨z1, z2, z3, z4⟩ := size_facts hw pos ht hg E sc
  have hx : 1 ≤ x := sc.one
  have hη := pos.η
  have hK := sc.K
  have hJ := pos.J; have hK1 := pos.K₁; have hK2 := pos.K₂; have hK3 := pos.K₃; have hK0 := pos.K₀
  have K2x : c.η * c.K₂ ≤ x := by
    have := sc.m1
    have : 0 ≤ c.η * c.K₂ * (m : ℝ) := by positivity
    linarith
  have hy : 0 ≤ c.K₂ * x := by positivity
  obtain ⟨p1, p2, p3⟩ := F.ph L le_rfl
  obtain ⟨s, hs⟩ := ht.path
  have d := dir_of p1 hg
  have began : w.Began c f τ (k + L) := by
    obtain ⟨b1, b2, b3, b4⟩ := E.began
    refine ⟨by omega, b2, b3, fun j h1 h2 => ?_⟩
    rcases Nat.lt_or_ge k j with h | h
    · obtain ⟨l', rfl⟩ : ∃ l', j = k + l' := ⟨j - k, by omega⟩
      exact (F.ph l' (by omega)).2
    · exact b4 j h1 h
  have hn := sc.n
  have hhalf := E.half
  have sect : ∀ j, τ ≤ j → j < k + L + 1 → w.Sector c (f j) := by
    intro j h1 h2
    rcases Nat.lt_or_ge j k with h | h
    · exact E.sect j h1 h
    · obtain ⟨l, rfl⟩ : ∃ l, j = k + l := ⟨j - k, by omega⟩
      exact F.sect l (by omega)
  have tame : w.Tame c f τ (k + L) := by
    refine ⟨fun j h1 h2 => sect j h1 (by omega), fun _ _ => ⟨by linarith [F.X], ?_, ?_⟩⟩
    · rw [d]
      have h := F.fin
      unfold fA fB at h
      refine le_of_mul_le_mul_left ?_ hη
      linarith
    · rw [d]
      have h := F.fin
      have h0 := F.A1 L le_rfl
      unfold fA fB at h
      unfold fA at h0
      refine le_of_mul_le_mul_left ?_ hη
      linarith
  have T := hw.turned N s f hs τ (k + L) (by omega) began tame (by omega) F.turn F.safe
  have hA' : ∀ j, w.fA c f ((g + 1 : ℕ) : ℤ) j = w.fB c f g j := by intro j; unfold fA fB; push_cast; rw [add_sub_cancel_right]
  have hB' : ∀ j, w.fB c f ((g + 1 : ℕ) : ℤ) j = w.fB c f g j - w.fA c f g j := by intro j; unfold fA fB; push_cast; rw [av_next]; ring
  have hB1 : ∀ j, w.fB c f ((g : ℤ) + 1) j = w.fB c f g j - w.fA c f g j := by intro j; unfold fA fB; rw [av_next]; ring
  have hB'' : ∀ j, w.fB c f (((g + 1 : ℕ) : ℤ) + 1) j = -w.fA c f g j := by
    intro j; unfold fA fB; push_cast; rw [show (g : ℤ) + 1 + 1 = g + 2 by ring, av_opp]; ring
  have near : ∀ j : ℤ, |c.η * av j (w.front (f (k + L + 1))) - c.η * av j (w.front (f (k + L)))| ≤ x := by
    intro j
    rw [← mul_sub, abs_mul, abs_of_pos hη]
    exact (mul_le_mul_of_nonneg_left (T.front j) hη.le).trans K2x
  have nA : |w.fA c f g (k + L + 1) - w.fA c f g (k + L)| ≤ x := near _
  have nB : |w.fB c f g (k + L + 1) - w.fB c f g (k + L)| ≤ x := near _
  rw [abs_le] at nA nB
  have A1 := F.A1 L le_rfl
  have B1 := F.B1 L le_rfl
  have B2 := F.B2 L le_rfl
  have fin := F.fin
  -- where an older node lies
  have place : ∀ j, τ ≤ j → j ≤ k + L → (∃ l, l ≤ L ∧ j = k + l ∧ w.ph (f j) = g) ∨ (j < k ∧ w.ph (f j) < g) := by
    intro j h1 h2
    rcases Nat.lt_or_ge j k with h | h
    · exact Or.inr ⟨h, E.phs j h1 h⟩
    · obtain ⟨l, rfl⟩ : ∃ l, j = k + l := ⟨j - k, by omega⟩
      exact Or.inl ⟨l, by omega, rfl, (F.ph l (by omega)).1⟩
  have older : ∀ j, w.Older f τ (k + L) ((g : ℤ) + 1) j → w.fB c f ((g + 1 : ℕ) : ℤ) j ≤ w.fB c f ((g + 1 : ℕ) : ℤ) (k + L + 1) + 18 * x := by
    intro j ⟨h1, h2, h3⟩
    rw [hB' (k + L + 1)]
    rcases place j h1 h2 with ⟨l, l1, rfl, -⟩ | ⟨l1, l2⟩
    · rw [hB']
      have := F.B3 l l1
      have := F.A3 l l1
      linarith [nA.1, nA.2, nB.1, nB.2]
    · have h3' : g + 1 ≤ w.ph (f j) + 3 := by exact_mod_cast h3
      have : w.fB c f ((g + 1 : ℕ) : ℤ) j ≤ 2 * x := by
        rcases (show w.ph (f j) + 1 = g ∨ w.ph (f j) + 2 = g by omega) with p | p
        · have o := (E.old1 j h1 l1 p).2.2
          have := E.top
          rw [hB1 k] at o
          rw [hB', ← hB1]
          linarith
        · have o := E.old3 j h1 l1 p
          rw [hB', ← hB1]
          linarith
      linarith [nA.1, nA.2, nB.1, nB.2]
  have e : ((g + 1 : ℕ) : ℤ) = (g : ℤ) + 1 := by push_cast; ring
  refine ⟨⟨by have := E.began.1; omega, E.began.2.1, E.began.2.2.1, fun j h1 h2 => ?_⟩, ?_, fun j h1 h2 => ?_, ?_, fun h => ?_, ?_, ?_, ?_, ?_, ?_, fun j h1 h2 h3 => ?_,
    fun j h1 h2 h3 => ?_, fun j h1 h2 h3 => ?_, fun j h1 h2 i => ?_, fun j h1 h2 => ?_⟩
  · rcases Nat.lt_or_ge j (k + L + 1) with h | h
    · exact began.2.2.2 j h1 (by omega)
    · obtain rfl : j = k + L + 1 := by omega
      exact ⟨T.start, fun h => by have := h.1; have := T.ph; omega⟩
  · rw [T.ph, p1]
  · rcases place j h1 (by omega) with ⟨l, -, -, h⟩ | ⟨-, h⟩ <;> omega
  · -- the excess after the change
    obtain ⟨j, o1, o2⟩ := hw.chain N s f hs τ (k + L) (by omega) began tame (by omega) F.turn F.safe
    rw [d] at o1 o2
    have o3 := older j o1
    have cost := T.cost
    rw [d] at cost
    have o4 := mul_le_mul_of_nonneg_left o2 hη.le
    rw [e] at o3
    unfold fB at o3
    have q1 : c.K₂ * (1 + w.X c (f (k + L)) + c.K₁) ≤ c.K₂ * (4 * x) := mul_le_mul_of_nonneg_left (by linarith [F.X]) hK2
    unfold X at q1 cost ⊢
    linarith
  · have l1 := T.late h
    rw [d] at l1
    rw [hA', hB']
    have l2 := mul_le_mul_of_nonneg_left l1 hη.le
    have l3 := hB1 (k + L + 1)
    rw [← l3]
    unfold fB
    linarith
  · have h1 := E.lo
    have h2 := E.half
    rw [hA']
    have h3 : c.η * c.n / (1024 * 2 ^ (g + 1)) = c.η * c.n / (1024 * 2 ^ g) / 2 := by rw [pow_succ, div_div]; ring_nf
    rw [h3]
    linarith [nB.1]
  · have h1 := E.up
    rw [hA', pow_succ]
    linarith [nB.2]
  · rw [hA', hB']; linarith [nA.1, nA.2, nB.1, nB.2]
  · rw [hA', hB']; linarith [nA.1, nA.2, nB.1, nB.2]
  · have := T.far; rw [d] at this; rw [e]; exact this
  · rcases place j h1 (by omega) with ⟨l, l1, rfl, -⟩ | ⟨-, h⟩
    · rw [hA', hB', hB', hB'', hB'']
      have := F.B1 l l1
      have := F.B3 l l1
      have := F.A3 l l1
      refine ⟨?_, ?_, ?_⟩ <;> linarith [nA.1, nA.2, nB.1, nB.2]
    · omega
  · rcases place j h1 (by omega) with ⟨l, l1, rfl, h⟩ | ⟨h, -⟩
    · omega
    · rw [hB', ← hB1]
      rcases (show w.ph (f j) + 1 = g ∨ w.ph (f j) + 2 = g by omega) with p | p
      · have o := (E.old1 j h1 h p).2.2
        have := E.top
        rw [hB1 k] at o
        linarith
      · have := E.old3 j h1 h p
        linarith
  · rcases place j h1 (by omega) with ⟨l, l1, rfl, h⟩ | ⟨h, -⟩
    · omega
    · rw [hB'']
      have := (E.old1 j h1 h (by omega)).1
      linarith
  rotate_left
  · exact sect j h1 h2
  · rcases Nat.lt_or_ge j (k + L + 1) with h | h
    · rcases Nat.lt_or_ge j k with h' | h'
      · exact E.inside j h1 h'.le i
      · obtain ⟨l, rfl⟩ : ∃ l, j = k + l := ⟨j - k, by omega⟩
        exact (F.inside l (by omega) i).trans (by linarith)
    · obtain rfl : j = k + L + 1 := by omega
      have h1 := abs_le.mp (F.inside L le_rfl i)
      have h2 := abs_le.mp (T.front i)
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end

/-- **Steps (c) to (f): the circuit closes, and at the time of closing all premises of `Lawful.close` hold** (phase 6, `safe`, the front at least `n / 2^20` below `e_0`, `Tame`): they are supplied here, for every typical path. -/
theorem closes_met (hw : w.Lawful c) (pos : c.Pos) {f : ℕ → S} {a : ℝ} {m m' N : ℕ} (ht : w.Typical c a m m' N f) {τ k : ℕ} {x : ℝ} (E : w.Entry c f τ k 5 x) (sc : c.Scale a m x)
    {L : ℕ} (F : w.Ended c f k 5 L x) {H : ℕ} (hN : k + L + 1 + H ≤ N) (c1 : 4 * c.K₂ * x + 2 * x + c.J * H < c.η * c.n / 2097152) (c2 : c.K₂ * H ≤ c.n / 6)
    (c3 : 4 * c.K₂ * x + 2 * x + (c.J + c.q / 2) * m' < c.q / 2 * H) : ∃ j, j < N ∧ w.ph (f (j + 1)) = 7 ∧ w.ph (f j) = 6 ∧ w.safe c (f j) ∧ c.n / 1048576 ≤ av 5 (w.front (f j)) ∧ w.Began c f τ j ∧ w.Tame c f τ j ∧ w.X c (f j) ≤ c.η * c.n / 2097152 := by
  classical
  by_contra none
  obtain ⟨z1, z2, z3, z4⟩ := size_facts hw pos ht le_rfl E sc
  have hx : 1 ≤ x := sc.one
  have hη := pos.η
  have hK := sc.K
  have hJ := pos.J; have hK1 := pos.K₁; have hK2 := pos.K₂; have hK3 := pos.K₃; have hK0 := pos.K₀; have hq := pos.q
  obtain ⟨p1, p2, p3⟩ := F.ph L le_rfl
  obtain ⟨s, hs⟩ := ht.path
  have hn := sc.n
  have sect : ∀ j, τ ≤ j → j < k + L + 1 → w.Sector c (f j) := by
    intro j h1 h2
    rcases Nat.lt_or_ge j k with h | h
    · exact E.sect j h1 h
    · obtain ⟨l, rfl⟩ : ∃ l, j = k + l := ⟨j - k, by omega⟩
      exact F.sect l (by omega)
  have T : w.Last c (f (k + L)) (f (k + L + 1)) := by
    refine hw.last N s f hs τ (k + L) (by omega) ?_ ⟨fun j h1 h2 => sect j h1 (by omega), fun _ _ => ⟨by linarith [F.X], ?_, ?_⟩⟩ p1 F.turn F.safe
    · obtain ⟨b1, b2, b3, b4⟩ := E.began
      refine ⟨by omega, b2, b3, fun j h1 h2 => ?_⟩
      rcases Nat.lt_or_ge k j with h | h
      · obtain ⟨l', rfl⟩ : ∃ l', j = k + l' := ⟨j - k, by omega⟩
        exact (F.ph l' (by omega)).2
      · exact b4 j h1 h
    · rw [show w.dir (f (k + L)) = 5 from dir_of p1 le_rfl]
      have h := F.fin
      unfold fA fB at h
      push_cast at h
      refine le_of_mul_le_mul_left ?_ hη
      have h' : 2 * (c.η * av (5 - 1) (w.front (f (k + L)))) ≤ c.η * av 5 (w.front (f (k + L))) + 23 * x := h
      linarith
    · rw [show w.dir (f (k + L)) = 5 from dir_of p1 le_rfl]
      have h := F.fin
      have h0 := F.A1 L le_rfl
      unfold fA fB at h
      unfold fA at h0
      push_cast at h h0
      refine le_of_mul_le_mul_left ?_ hη
      have h' : 2 * (c.η * av (5 - 1) (w.front (f (k + L)))) ≤ c.η * av 5 (w.front (f (k + L))) + 23 * x := h
      have h1 : c.η * c.n / 131072 - 8 * x ≤ c.η * av (5 - 1) (w.front (f (k + L))) := h0
      linarith
  set k₁ := k + L + 1 with hk₁
  have V0 : w.V (f k₁) ≤ 4 * c.K₂ * x := by
    have := T.cost
    have q1 : c.K₂ * (1 + w.X c (f (k + L)) + c.K₁) ≤ c.K₂ * (4 * x) := mul_le_mul_of_nonneg_left (by linarith [F.X]) hK2
    linarith
  have G0 : c.η * c.n / 131072 ≤ c.η * av 5 (w.goal (f k₁)) := by
    have h1 := mul_le_mul_of_nonneg_left T.below hη.le
    have h2 : w.fB c f ((5 : ℕ) : ℤ) k - 13 * x ≤ c.η * (av 5 (w.goal (f (k + L))) - w.r (f (k + L))) := F.low
    have key : ∀ A B C D n' y : ℝ, 1 ≤ y → n' / 32768 ≤ A + y → C ≤ D → B - 13 * y ≤ C → A ≤ 2 * B + y → 4194304 * y ≤ n' → n' / 131072 ≤ D := by
      intro A B C D n' y; intros; linarith
    exact key _ _ _ _ _ _ hx z4 h1 h2 E.half sc.n
  -- the tries to close the circuit
  let t : ℕ → ℕ := fun l => w.isTry c.pc (fun t => w.ph t = 7) (f (k₁ + l))
  have t1 : ∀ l, ((t l : ℕ) : ℝ) ≤ 1 := fun l => by exact_mod_cast w.isTry_le _ _ _
  have t0 : ∀ l, (0 : ℝ) ≤ (t l : ℕ) := fun l => Nat.cast_nonneg _
  -- the cost of the state after `l` good units
  have cost : ∀ l, l ≤ H → (∀ l', l' < l → w.Good c (f (k₁ + l')) ∧ c.q / 2 - (c.J + c.q / 2) * (t l' : ℕ) ≤ w.drop c (f (k₁ + l'))) →
      w.V (f (k₁ + l)) ≤ 4 * c.K₂ * x + a - c.q / 2 * l + (c.J + c.q / 2) * (∑ j ∈ range l, t j : ℕ) := by
    intro l hl h
    have r := ht.regular k₁ l (by omega) (fun j hj => (h j hj).1)
    have r2 : ∑ j ∈ range l, (c.q / 2 - (c.J + c.q / 2) * ((t j : ℕ) : ℝ)) ≤ ∑ j ∈ range l, w.drop c (f (k₁ + j)) :=
      sum_le_sum (fun j hj => (h j (mem_range.mp hj)).2)
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at r2
    push_cast
    linarith
  have cnt : ∀ l, ((∑ j ∈ range l, t j : ℕ) : ℝ) ≤ l := by
    intro l
    have : ∑ j ∈ range l, t j ≤ ∑ j ∈ range l, 1 := sum_le_sum (fun j _ => w.isTry_le _ _ _)
    rw [sum_const, card_range, smul_eq_mul, mul_one] at this
    exact_mod_cast this
  have main : ∀ l, l ≤ H → (∀ l', l' ≤ l → w.ph (f (k₁ + l')) = 6 ∧ ¬ w.start (f (k₁ + l')) ∧ (∀ i, |av i (w.front (f (k₁ + l')))| ≤ c.n / 3 + c.K₂ * l')) ∧
      advance 5 (w.goal (f (k₁ + l))) = advance 5 (w.goal (f k₁)) ∧
      ∀ l', l' < l → w.Good c (f (k₁ + l')) ∧ c.q / 2 - (c.J + c.q / 2) * (t l' : ℕ) ≤ w.drop c (f (k₁ + l')) := by
    intro l
    induction l with
    | zero =>
      intro _
      refine ⟨fun l' hl' => ?_, rfl, fun l' hl' => absurd hl' (by omega)⟩
      obtain rfl : l' = 0 := by omega
      refine ⟨T.ph, T.start, fun i => ?_⟩
      have h1 := abs_le.mp (F.inside L le_rfl i)
      have h2 := abs_le.mp (T.front i)
      rw [abs_le]
      simp only [add_zero, Nat.cast_zero, mul_zero]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    | succ l ih =>
      intro hl
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      obtain ⟨a1, a2, a3⟩ := i1 l le_rfl
      have d : w.dir (f (k₁ + l)) = 5 := by unfold dir; rw [if_neg (by omega)]
      have c4 := cost l (by omega) i3
      have c5 := cnt l
      have lH : (l : ℝ) + 1 ≤ H := by exact_mod_cast hl
      have goal5 : av 5 (w.goal (f (k₁ + l))) = av 5 (w.goal (f k₁)) := by unfold av; rw [i2]
      have sf : w.safe c (f (k₁ + l)) := by
        refine ⟨?_, fun j => (a3 j).trans ?_, fun h => by omega⟩
        · obtain ⟨i, i', e⟩ := hw.above _ (by omega) (by omega : w.ph (f (k₁ + l)) ≤ 6)
          have b := (above_table i i').2
          rw [← e] at b
          have b' := mul_nonneg hη.le (neg_nonneg.mpr b)
          unfold depth X
          rw [d, goal5]
          have q1 := mul_le_mul_of_nonneg_left c5 (show 0 ≤ c.J + c.q / 2 by positivity)
          have q2 := mul_le_mul_of_nonneg_left lH hJ
          linarith [sc.a]
        · have := mul_le_mul_of_nonneg_left (show (l : ℝ) ≤ H by linarith) hK2
          linarith
      have began : w.Began c f τ (k₁ + l) := by
        obtain ⟨b1, b2, b3, b4⟩ := E.began
        refine ⟨by omega, b2, b3, fun j h1 h2 => ?_⟩
        rcases Nat.lt_or_ge j k with h | h
        · exact b4 j h1 h.le
        · rcases Nat.lt_or_ge j k₁ with h' | h'
          · obtain ⟨l', rfl⟩ : ∃ l', j = k + l' := ⟨j - k, by omega⟩
            exact (F.ph l' (by omega)).2
          · obtain ⟨l', rfl⟩ : ∃ l', j = k₁ + l' := ⟨j - k₁, by omega⟩
            obtain ⟨u1, u2, -⟩ := i1 l' (by omega)
            exact ⟨u2, fun h => by have := h.1; omega⟩
      have tame : w.Tame c f τ (k₁ + l) := by
        refine ⟨fun j h1 h2 => ?_, fun h => absurd h (by omega)⟩
        rcases Nat.lt_or_ge j k₁ with h | h
        · exact sect j h1 h
        · obtain ⟨l', rfl⟩ : ∃ l', j = k₁ + l' := ⟨j - k₁, by omega⟩
          exact fun h => absurd h (by have := (i1 l' (by omega)).1; omega)
      -- the plan costs at least `η` per edge, and its cost is small: the front is far below `e_0`
      have lowf : c.n / 1048576 ≤ av 5 (w.front (f (k₁ + l))) := by
        have pl := (abs_le.mp (hw.plan _ (by omega) a2).2.1).2
        rw [d, goal5] at pl
        unfold X at pl
        have e : c.η * (av 5 (w.goal (f k₁)) - av 5 (w.front (f (k₁ + l))) - w.r (f (k₁ + l))) =
            c.η * av 5 (w.goal (f k₁)) - c.η * av 5 (w.front (f (k₁ + l))) - c.η * w.r (f (k₁ + l)) := by ring
        rw [e] at pl
        have q1 := mul_le_mul_of_nonneg_left c5 (show 0 ≤ c.J + c.q / 2 by positivity)
        have q2 := mul_le_mul_of_nonneg_left lH hJ
        have q3 : 0 ≤ c.η * c.n := by linarith [sc.n]
        refine le_of_mul_le_mul_left ?_ hη
        have q4 : c.η * (c.n / 1048576) = c.η * c.n / 1048576 := by ring
        rw [q4]
        linarith [sc.a]
      have smallX : w.X c (f (k₁ + l)) ≤ c.η * c.n / 2097152 := by
        have r0 := mul_nonneg hη.le (hw.plan _ (by omega) a2).1
        have q1 := mul_le_mul_of_nonneg_left c5 (show 0 ≤ c.J + c.q / 2 by positivity)
        have q2 := mul_le_mul_of_nonneg_left lH hJ
        unfold X
        linarith [sc.a, sc.one]
      obtain ⟨i, hi⟩ := hs.2 (k₁ + l) (by omega)
      have no7 : w.ph (f (k₁ + l + 1)) ≠ 7 := fun h7 => none ⟨k₁ + l, by omega, h7, a1, sf, lowf, began, tame, smallX⟩
      have step : w.StayLast (f (k₁ + l)) (f (k₁ + l + 1)) ∧ w.Good c (f (k₁ + l)) ∧ c.q / 2 - (c.J + c.q / 2) * (t l : ℕ) ≤ w.drop c (f (k₁ + l)) := by
        have tl := t0 l
        have tp := mul_nonneg (show 0 ≤ c.J + c.q / 2 by positivity) tl
        by_cases hF : w.Fall c (f (k₁ + l))
        · have dr : w.drop c (f (k₁ + l)) = c.q / 2 := if_pos hF
          refine ⟨?_, Or.inl hF, by rw [dr]; linarith⟩
          rcases hw.close N s f hs τ _ (by omega) began tame a1 sf lowf smallX with ⟨-, h⟩ | ⟨h, -⟩
          · rw [hi]; exact h i
          · rw [hi] at no7 ⊢; exact (h i).2.resolve_left no7
        · have dr : w.drop c (f (k₁ + l)) = -c.J := if_neg hF
          rcases hw.close N s f hs τ _ (by omega) began tame a1 sf lowf smallX with ⟨h, -⟩ | ⟨h, h'⟩
          · exact absurd h hF
          · have one : t l = 1 := w.isTry_of h'
            refine ⟨?_, Or.inr (fun i => (h i).1), by rw [dr, one]; push_cast; linarith⟩
            rw [hi] at no7 ⊢; exact (h i).2.resolve_left no7
      obtain ⟨s1, s2, s3⟩ := step
      obtain ⟨g1, g2, g3⟩ := s1
      obtain ⟨j, ⟨o1, o2, -⟩, o4⟩ := hw.jump N s f hs τ (k₁ + l) (by omega) began tame (by omega) (fun h => by have := h.1; omega) sf (by omega)
      have old : ∀ i, |av i (w.front (f j))| ≤ c.n / 3 + c.K₂ * l := by
        intro i
        have pl : 0 ≤ c.K₂ * (l : ℝ) := by positivity
        rcases Nat.lt_or_ge j k with h | h
        · exact (E.inside j o1 h.le i).trans (by linarith)
        · rcases Nat.lt_or_ge j k₁ with h' | h'
          · obtain ⟨l', rfl⟩ : ∃ l', j = k + l' := ⟨j - k, by omega⟩
            exact (F.inside l' (by omega) i).trans (by linarith)
          · obtain ⟨l', rfl⟩ : ∃ l', j = k₁ + l' := ⟨j - k₁, by omega⟩
            refine ((i1 l' (by omega)).2.2 i).trans ?_
            have : (l' : ℝ) ≤ l := by exact_mod_cast (show l' ≤ l by omega)
            have := mul_le_mul_of_nonneg_left this hK2
            linarith
      refine ⟨fun l' hl' => ?_, ?_, fun l' hl' => ?_⟩
      · rcases Nat.lt_or_ge l' (l + 1) with h | h
        · exact i1 l' (by omega)
        · obtain rfl : l' = l + 1 := by omega
          refine ⟨g1, g2, fun i => ?_⟩
          have h1 := abs_le.mp (old i)
          have h2 := abs_le.mp (o4 i)
          rw [show k₁ + (l + 1) = k₁ + l + 1 by omega, abs_le]
          push_cast
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      · rw [show k₁ + (l + 1) = k₁ + l + 1 by omega, g3, i2]
      · rcases Nat.lt_or_ge l' l with h | h
        · exact i3 l' h
        · obtain rfl : l' = l := by omega
          exact ⟨s2, s3⟩
  obtain ⟨m1, m2, m3⟩ := main H le_rfl
  have c4 := cost H le_rfl m3
  have cl := ht.closes k₁ H (by omega) (fun j hj h7 => absurd ((((main H le_rfl).1 (j + 1) (by omega)).1).symm.trans h7) (by norm_num))
  have cl' : ((∑ j ∈ range H, t j : ℕ) : ℝ) ≤ m' := by exact_mod_cast cl.le
  have q1 := mul_le_mul_of_nonneg_left cl' (show 0 ≤ c.J + c.q / 2 by positivity)
  obtain ⟨u1, u2, u3⟩ := m1 H le_rfl
  obtain ⟨v1, v2, -⟩ := hw.plan (f (k₁ + H)) (by omega) u2
  have v3 := (abs_nonneg _).trans v2
  have v4 := mul_nonneg hη.le v1
  unfold X at v3
  linarith [sc.a]

/-- **Steps (c) to (f): the circuit closes.** -/
theorem closes (hw : w.Lawful c) (pos : c.Pos) {f : ℕ → S} {a : ℝ} {m m' N : ℕ} (ht : w.Typical c a m m' N f) {τ k : ℕ} {x : ℝ} (E : w.Entry c f τ k 5 x) (sc : c.Scale a m x)
    {L : ℕ} (F : w.Ended c f k 5 L x) {H : ℕ} (hN : k + L + 1 + H ≤ N) (c1 : 4 * c.K₂ * x + 2 * x + c.J * H < c.η * c.n / 2097152) (c2 : c.K₂ * H ≤ c.n / 6)
    (c3 : 4 * c.K₂ * x + 2 * x + (c.J + c.q / 2) * m' < c.q / 2 * H) : ∃ j, j ≤ N ∧ w.ph (f j) = 7 := by
  obtain ⟨j, j1, j2, -⟩ := closes_met hw pos ht E sc F hN c1 c2 c3
  exact ⟨j + 1, j1, j2⟩

end Rule

end KagomeFront
