/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Sheets
import KagomeFront.Board

/-! # The new last ray (step (b) of Section 9)

When the final direction `g` is raised, the last ray of the plan is taken away and the ray before it goes on from the last corner `p c` in the direction `g + 1`, up to the new target line.
`Walk.back_from_ray`: if a node `p i` of the path lies on this new ray, and no later node lies on it before `p i`, then the path leaves `p i` in a direction `≤ g - 3` (with the turns counted).
So the new ray meets no part of the path whose directions are `≥ g - 2` (`Walk.ray_free`, `Board.new_ray`); this part contains every edge that was cut in the phases `g - 2`, `g - 1`, `g`, since the directions
of a plan are not below its final direction (`Board.plan_ge`).  Older nodes are kept off by their sectors (`old_off`). -/

set_option maxHeartbeats 3200000

namespace KagomeFront

namespace Walk

variable {n : ℕ} {w : Walk n}

/-- the angle of the chords to the end of the path -/
theorem lift_end {Θ : ℕ → ℕ → ℤ} (L : IsLift w Θ) {g : ℤ} (high : ∀ i, i < n → advance g (w.p i) < advance g (w.p n)) (last : ∀ k, k + 1 = n → w.D k = g) :
    ∀ m i, i + 1 + m = n → 2 * g - 3 ≤ Θ i n ∧ Θ i n ≤ 2 * g + 1
  | 0, i, e => by
    have h := L.1 i (by omega)
    rw [last i (by omega), show i + 1 = n by omega] at h; omega
  | m + 1, i, e => by
    have ih := lift_end L high last m (i + 1) (by omega)
    have s := L.2.2.2 i n (by omega) le_rfl
    have hi := high i (by omega)
    obtain ⟨ρ, r1, r2⟩ := dc_side (w.simple i n (by omega) le_rfl) (g - 2)
    rw [show g - 2 + 2 = g by ring] at r2
    have m1 := L.2.1 i n (by omega) le_rfl
    omega

theorem back_from_ray {g : ℤ} (high : ∀ i, i < n → advance g (w.p i) < advance g (w.p n)) {c i t : ℕ} (hic : i < c) (cn : c < n) (ray : ∀ k, c ≤ k → k < n → w.D k = g)
    (b1 : g - 1 ≤ w.D (c - 1)) (b2 : w.D (c - 1) ≤ g + 1) (ht : 1 ≤ t) (e : w.p i = w.p c + ku t (g + 1))
    (free : ∀ j, i < j → j < c → ∀ t' : ℕ, 1 ≤ t' → t' < t → w.p j ≠ w.p c + ku t' (g + 1)) : w.D i ≤ g - 3 := by
  obtain ⟨Θ, L0⟩ := w.lifted_angle
  have L : IsLift w Θ := L0
  have q := adv_ku_self (g + 1) (w.p c) t
  rw [← e] at q
  obtain ⟨q1, q2⟩ := q
  have co : ∀ v : ℤ × ℤ, advance (g + 1 + 2) v = -advance g v ∧ advance (g + 2) v = advance (g + 1) v - advance g v := fun v =>
    ⟨by rw [show g + 1 + 2 = g + 3 by ring]; exact advance_opp3 g v, by have := advance_mid g v; omega⟩
  obtain ⟨i1, i2⟩ := co (w.p i)
  obtain ⟨c1, c2⟩ := co (w.p c)
  -- along the last ray
  have along : ∀ m, c + m ≤ n → advance g (w.p (c + m)) = advance g (w.p c) + m ∧ advance (g + 2) (w.p (c + m)) = advance (g + 2) (w.p c) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨by simp, rfl⟩
    | succ m ih =>
      intro h
      have h1 := ih (by omega)
      have s1 := w.adv1 g (i := c + m) (by omega)
      have s2 := w.adv1 (g + 2) (i := c + m) (by omega)
      have u1 := adv_unit g
      rw [ray (c + m) (by omega) (by omega)] at s1 s2
      rw [show c + (m + 1) = c + m + 1 by omega]
      push_cast
      constructor <;> omega
  have res : ∀ k, c ≤ k → k ≤ n → ∃ ρ : ℤ, (Θ i k - 2 * g - ρ) % 12 = 0 ∧ 7 ≤ ρ ∧ ρ ≤ 11 := by
    intro k h1 h2
    obtain ⟨ρ, r1, r2⟩ := dc_side (w.simple i k (by omega) h2) g
    have m1 := L.2.1 i k (by omega) h2
    have a := along (k - c) (by omega)
    rw [show c + (k - c) = k by omega] at a
    exact ⟨ρ, by omega, by omega, by omega⟩
  have ic : ∀ m, m ≤ n - c → 2 * g - 5 ≤ Θ i (n - m) ∧ Θ i (n - m) ≤ 2 * g - 1 := by
    intro m
    induction m with
    | zero =>
      intro _
      have h1 := lift_end L high (fun k hk => ray k (by omega) (by omega)) (n - i - 1) i (by omega)
      obtain ⟨ρ, r1, r2⟩ := res n (by omega) le_rfl
      rw [Nat.sub_zero]; omega
    | succ m ih =>
      intro h
      have h1 := ih (by omega)
      have s := L.2.2.1 i (n - (m + 1)) (by omega) (by omega)
      rw [show n - (m + 1) + 1 = n - m by omega] at s
      obtain ⟨ρ, r1, r2⟩ := res (n - (m + 1)) (by omega) (by omega)
      omega
  have S : Θ i c = 2 * g - 4 := by
    have h1 := ic (n - c) le_rfl
    rw [show n - (n - c) = c by omega] at h1
    obtain ⟨ρ, r1, r2⟩ := dc_side (w.simple i c hic cn.le) (g + 1)
    have m1 := L.2.1 i c hic cn.le
    omega
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hic) with h | h2c
  · have h1 := L.1 i (by omega)
    have h : i + 1 = c := h
    rw [h, S] at h1
    rw [show c - 1 = i by omega] at b1; omega
  have h2c : i + 1 < c := h2c
  -- the ends of the chord, seen from the nodes between them
  have see : ∀ j, i < j → j < c → ∃ ρ₁ ρ₂ : ℤ, (Θ i j - (2 * g + 2) - ρ₁) % 12 = 0 ∧ (Θ j c - (2 * g + 2) - ρ₂) % 12 = 0 ∧
      ((advance (g + 1 + 2) (w.p c) < advance (g + 1 + 2) (w.p j) ∧ 1 ≤ ρ₁ ∧ ρ₁ ≤ 5 ∧ 7 ≤ ρ₂ ∧ ρ₂ ≤ 11) ∨
        (advance (g + 1 + 2) (w.p j) = advance (g + 1 + 2) (w.p c) ∧ ((ρ₁ = 0 ∧ ρ₂ = 6) ∨ (ρ₁ = 6 ∧ ρ₂ = 0))) ∨
        (advance (g + 1 + 2) (w.p j) < advance (g + 1 + 2) (w.p c) ∧ 7 ≤ ρ₁ ∧ ρ₁ ≤ 11 ∧ 1 ≤ ρ₂ ∧ ρ₂ ≤ 5)) := by
    intro j j1 j2
    obtain ⟨ρ₁, r1, r2⟩ := dc_side (w.simple i j j1 (by omega)) (g + 1)
    obtain ⟨ρ₂, s1, s2⟩ := dc_side (w.simple j c j2 cn.le) (g + 1)
    have m1 := L.2.1 i j j1 (by omega)
    have m2 := L.2.1 j c j2 cn.le
    refine ⟨ρ₁, ρ₂, by omega, by omega, ?_⟩
    have ne : ¬(advance (g + 1 + 2) (w.p j) = advance (g + 1 + 2) (w.p c) ∧ advance (g + 1) (w.p c) < advance (g + 1) (w.p j) ∧ advance (g + 1) (w.p j) < advance (g + 1) (w.p i)) := fun ⟨z1, z2, z3⟩ => by
      obtain ⟨t', t1, t2⟩ := on_line_ku (d := g + 1) (P := w.p c) (X := w.p j) z1 z2.le
      exact free j j1 j2 t' (by omega) (by omega) t1
    rcases r2 with r2 | r2 | r2 | r2 <;> rcases s2 with s2 | s2 | s2 | s2 <;> omega
  have back : ∀ m j, j + 1 + m = c → i < j → 2 ≤ Θ j c - Θ i j ∧ Θ j c - Θ i j ≤ 10 := by
    intro m
    induction m with
    | zero =>
      intro j h1 h2
      have a1 := L.1 j (by omega)
      have a2 := L.2.2.1 i j h2 (by omega)
      obtain ⟨ρ₁, ρ₂, r1, r2, r3⟩ := see j h2 (by omega)
      rw [show j + 1 = c by omega] at a1 a2
      rw [show c - 1 = j by omega] at b1 b2
      rcases r3 with r3 | r3 | r3 <;> omega
    | succ m ih =>
      intro j h1 h2
      have h3 := ih (j + 1) (by omega) (by omega)
      have a1 := L.2.2.2 j c (by omega) cn.le
      have a2 := L.2.2.1 i j h2 (by omega)
      obtain ⟨ρ₁, ρ₂, r1, r2, r3⟩ := see j h2 (by omega)
      obtain ⟨ρ₁', ρ₂', r1', r2', r3'⟩ := see (j + 1) (by omega) (by omega)
      have s1 := w.adv1 (g + 1 + 2) (i := j) (by omega)
      have s2 := adv_unit_le (g + 1 + 2) (w.D j)
      rcases r3 with r3 | ⟨r3, r4 | r4⟩ | r3 <;> rcases r3' with r3' | ⟨r3', r4' | r4'⟩ | r3' <;> omega
  have f1 := back (c - (i + 2)) (i + 1) (by omega) (by omega)
  have f2 := L.1 i (by omega)
  have f3 := L.2.2.2 i c h2c cn.le
  obtain ⟨ρ₁, ρ₂, r1, r2, r3⟩ := see (i + 1) (by omega) h2c
  rcases r3 with r3 | r3 | r3 <;> omega

/-- **The new last ray does not meet the path as long as its directions are at least `g - 2`.** -/
theorem ray_free {g : ℤ} (high : ∀ i, i < n → advance g (w.p i) < advance g (w.p n)) {c i₀ : ℕ} (cn : c < n) (ray : ∀ k, c ≤ k → k < n → w.D k = g) (b1 : g - 1 ≤ w.D (c - 1)) (b2 : w.D (c - 1) ≤ g + 1)
    (dir : ∀ i, i₀ ≤ i → i < c → g - 2 ≤ w.D i) : ∀ t : ℕ, 1 ≤ t → ∀ i, i₀ ≤ i → i < c → w.p i ≠ w.p c + ku t (g + 1) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht i h0 hic e
    have h1 := back_from_ray high hic cn ray b1 b2 ht e (fun j j1 j2 t' t1 t2 => ih t' t2 t1 j (by omega) j2)
    have h2 := dir i h0 hic
    omega

end Walk

/-- older nodes: a node of the phase `g - 2` or `g - 3` in its sector is not on the new last ray -/
theorem old_off {g τ : ℤ} {z q : ℤ × ℤ} (h0 : 0 < advance g z) (h1 : 0 < advance (g + 1) z) (hτ : τ = g - 2 ∨ τ = g - 3) (hq : 0 < advance τ q) (t : ℕ) : q ≠ z + ku t (g + 1) := by
  rintro rfl
  have a := adv_ku_self (g + 1) z t
  have b1 := advance_opp3 (g - 3) (z + ku t (g + 1))
  have b2 := advance_opp3 (g - 2) (z + ku t (g + 1))
  have b3 := advance_opp3 g (z + ku t (g + 1))
  have b4 := advance_opp3 g z
  rw [show g - 3 + 3 = g by ring] at b1
  rw [show g - 2 + 3 = g + 1 by ring] at b2
  rw [show g + 1 + 2 = g + 3 by ring] at a
  rcases hτ with rfl | rfl <;> omega

namespace Board

/-- the directions of a plan are not below its final direction -/
theorem plan_ge (B : Board) : ∀ m k, k + 1 + m = B.n → B.o ≤ k → B.g ≤ B.Γ.D k
  | 0, k, e, _ => (B.last k e).ge
  | m + 1, k, e, h => by
    have h1 := B.plan_ge m (k + 1) (by omega) (by omega)
    have h2 := B.right k h (by omega)
    omega

/-- **Step (b): the new last ray meets neither the plan nor the chain from the node `i₀` on**, if the edges of the chain from there on have directions at least `g - 2`. -/
theorem new_ray (B : Board) {c i₀ : ℕ} (oc : B.o ≤ c) (cn : c < B.n) (ray : ∀ k, c ≤ k → k < B.n → B.Γ.D k = B.g) (b1 : B.g - 1 ≤ B.Γ.D (c - 1)) (b2 : B.Γ.D (c - 1) ≤ B.g + 1)
    (dir : ∀ i, i₀ ≤ i → i < B.o → B.g - 2 ≤ B.Γ.D i) : ∀ t : ℕ, 1 ≤ t → ∀ i, i₀ ≤ i → i < c → B.Γ.p i ≠ B.Γ.p c + ku t (B.g + 1) :=
  Walk.ray_free B.target cn ray b1 b2 fun i h0 h1 => by
    rcases Nat.lt_or_ge i B.o with h | h
    · exact dir i h0 h
    · have := B.plan_ge (B.n - i - 1) i (by omega) h; omega

end Board

end KagomeFront
