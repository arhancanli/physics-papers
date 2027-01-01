/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Fork

/-! # Lemma 7.2: a virtual plan leaves the chain to the left

`v` is the path `Γ`: a path of the base from `p 0`, the chain `C` up to its front `p o`, then the old plan `F` with right corners only and the final
direction `g`.  `w` is the chain up to `p y`, the last node of the new plan `N` on `C`, then `N`.  Conditions (α), (β), (γ) as in the paper.
Result: `N` ends with the counted direction `g`, so its counted directions are the assigned ones; and it leaves `C` to the left. -/

namespace KagomeFront

namespace Fork

variable {g : ℤ} {n₁ n₂ y : ℕ} (f : Fork g n₁ n₂ y)

/-- the same pair with the names exchanged -/
def swap : Fork g n₂ n₁ y where
  v := f.w
  w := f.v
  pos := f.pos
  lt_v := f.lt_w
  lt_w := f.lt_v
  same_p i h := (f.same_p i h).symm
  same_D i h := (f.same_D i h).symm
  base_v := f.base_w
  base_w := f.base_v

/-- if the directions at `p y` differ, the next nodes differ -/
theorem next_ne (hne : f.v.D y ≠ f.w.D y) : f.v.p (y + 1) ≠ f.w.p (y + 1) := by
  intro h
  rw [f.v.step y f.lt_v, f.w.step y f.lt_w, f.same_p y le_rfl] at h
  have h1 : ux (f.v.D y) = ux (f.w.D y) := by have := congrArg Prod.fst h; change _ + ux _ = _ + ux _ at this; omega
  have h2 : uy (f.v.D y) = uy (f.w.D y) := by have := congrArg Prod.snd h; change _ + uy _ = _ + uy _ at this; omega
  have hp := f.pos
  have t1 := f.v.turn (y - 1) (by have := f.lt_v; omega)
  have t2 := f.w.turn (y - 1) (by have := f.lt_w; omega)
  have ey : y - 1 + 1 = y := by omega
  rw [ey] at t1 t2
  rw [f.same_D (y - 1) (by omega)] at t2
  rcases u_cases (f.v.D y) with k | k | k | k | k | k <;> rcases u_cases (f.w.D y) with l | l | l | l | l | l <;> omega

/-- the side of the arrival when `w` reaches `v` with a single step -/
theorem single_step_side (T : f.Target) {a : ℕ} (ha : y ≤ a) (ha' : a + 1 < n₁) (meet : f.w.p (y + 1) = f.v.p (a + 1)) :
    -2 ≤ f.v.D (a + 1) - f.w.D y ∧ f.v.D (a + 1) - f.w.D y ≤ 2 := by
  obtain ⟨Θ₁, h₁⟩ := f.v.exists_lift
  obtain ⟨Θ₂, h₂⟩ := f.w.exists_lift
  have vw := f.same_view h₁ h₂ (by omega : y < a + 1) (by omega) (by omega : y < y + 1) f.lt_w meet
  rw [h₂.1 y f.lt_w] at vw
  have e1 := end_sheet f.v h₁ g f.base_v T.1 y f.lt_v
  have e2 := end_sheet f.v h₁ g f.base_v T.1 (a + 1) ha'
  have md : ∀ k, a + 1 + 1 ≤ k → k ≤ n₁ → (Θ₁ y k - Θ₁ (a + 1) k + 2) % 12 ≤ 4 := by
    intro k a1 a2
    have b1 := h₁.2.1 y k (by omega) a2
    have b2 := h₁.2.1 (a + 1) k (by omega) a2
    have b3 := dc_left (f.v.simple y k (by omega) a2) (f.v.simple (a + 1) k (by omega) a2)
      (by rw [← meet, f.w.step y f.lt_w, f.same_p y le_rfl] : f.v.p (a + 1) = f.v.p y + u (f.w.D y))
    omega
  have r := near (fun k => Θ₁ y k) (fun k => Θ₁ (a + 1) k) (a := a + 1 + 1) (b := n₁) (m := n₁)
    (fun k a1 a2 => h₁.2.2.1 y k (by omega) a2) (fun k a1 a2 => h₁.2.2.1 (a + 1) k (by omega) a2) md (by omega) le_rfl
    (by have := md n₁ (by omega) le_rfl; omega) (a + 1 + 1) le_rfl (by omega)
  have e := h₁.1 (a + 1) ha'
  have s := h₁.2.2.1 y (a + 1) (by omega) (by omega)
  omega

/-- **First contact**, in all cases: if `w` leaves `v` at `p y` and `w.p (b+1) = v.p (a+1)` is its first later node on `v`, the order of the
directions is reversed there, and `w` comes from the side to which it had left. -/
theorem first_contact (T : f.Target) {a b : ℕ} (ha : y ≤ a) (ha' : a + 1 ≤ n₁) (hb : y ≤ b) (hb' : b + 1 ≤ n₂)
    (meet : f.w.p (b + 1) = f.v.p (a + 1))
    (apart : ∀ i j, y ≤ i → i ≤ n₁ → y + 1 ≤ j → j ≤ b → f.v.p i ≠ f.w.p j) (hne : f.v.D y ≠ f.w.D y) :
    (f.v.D y < f.w.D y → 1 ≤ f.v.D a - f.w.D b ∧ f.v.D a - f.w.D b ≤ 5) ∧
    (f.w.D y < f.v.D y → 1 ≤ f.w.D b - f.v.D a ∧ f.w.D b - f.v.D a ≤ 5) ∧
    (a + 1 < n₁ → -2 ≤ f.v.D (a + 1) - f.w.D b ∧ f.v.D (a + 1) - f.w.D b ≤ 2) := by
  rcases Nat.lt_or_ge y b with h | h
  · have p := f.polygon ha ha' h hb' meet (fun i j a1 a2 a3 a4 => apart i j a1 (by omega) a3 a4)
    exact ⟨p.1, p.2, fun h' => f.comes_from_its_side T ha h' h hb' meet apart hne⟩
  · obtain rfl : b = y := by omega
    have hay : b ≠ a := by
      rintro rfl
      exact f.next_ne hne meet.symm
    have p := f.swap.polygon (a := b) (b := a) le_rfl hb' (by omega) ha' meet.symm (by
      intro i j a1 a2 a3 a4 h'
      change f.w.p i = f.v.p j at h'
      rcases Nat.lt_or_ge b i with hi | hi
      · obtain rfl : i = b + 1 := by omega
        rw [meet] at h'
        exact f.v.simple j (a + 1) (by omega) ha' h'.symm
      · obtain rfl : i = b := by omega
        rw [f.same_p i le_rfl] at h'
        exact f.v.simple i j (by omega) (by omega) h')
    exact ⟨p.2, p.1, fun h' => f.single_step_side T ha h' meet⟩

end Fork

/-- chain, old plan `F` and virtual plan `N` with the conditions of Section 7 -/
structure VirtualPlan (g : ℤ) (n₁ n₂ y o : ℕ) extends Fork g n₁ n₂ y where
  /-- `N` leaves the chain for good at `p y`, not behind the front `p o` -/
  y_le : y ≤ o
  o_lt : o < n₁
  /-- no node is in front of the target line, and both plans end on it -/
  target : toFork.Target
  same_target : advance g (w.p n₂) = advance g (v.p n₁)
  /-- the old plan has right corners only and ends in the direction `g` -/
  rightF : ∀ k, o ≤ k → k + 1 < n₁ → v.D (k + 1) = v.D k ∨ v.D (k + 1) = v.D k - 1
  lastF : ∀ k, k + 1 = n₁ → v.D k = g
  /-- the last ray of `N` is parallel to the last ray of `F` (no counting of turns is assumed) -/
  lastN : ∀ k, k + 1 = n₂ → (w.D k - g) % 6 = 0
  /-- `p y` is the last node of `N` on the chain -/
  last_contact : ∀ i j, i ≤ o → y < j → j ≤ n₂ → v.p i ≠ w.p j
  /-- `N` reaches the target line only at its end -/
  only_end : ∀ i, i < n₂ → advance g (w.p i) < advance g (w.p n₂)
  /-- (β): a ray of `N` with a direction that occurs in `F` lies on or left of the line of `F` with this direction -/
  beta : ∀ j k, y ≤ j → j < n₂ → o ≤ k → k < n₁ → w.D j = v.D k →
    advance (v.D k + 2) (v.p k) ≤ advance (v.D k + 2) (w.p j)
  /-- (γ): a ray of `N` with a larger direction than all of `F` contains no node of `F` behind the first node of `N` (which may be the front `p o`) -/
  gamma : ∀ j k, y ≤ j → j < n₂ → o ≤ k → k ≤ n₁ → v.D o < w.D j → w.p (j + 1) ≠ v.p k

namespace VirtualPlan

variable {g : ℤ} {n₁ n₂ y o : ℕ} (f : VirtualPlan g n₁ n₂ y o)

/-- **Lemma 7.2 (1).**  The last ray of `N`, counted along the chain, has the direction `g`: counted and assigned directions agree. -/
theorem counted_direction {k : ℕ} (hk : k + 1 = n₂) : f.w.D k = g := by
  obtain rfl : k = n₂ - 1 := by omega
  have s1 := f.v.same_turn g (by have := f.lt_v; omega : 0 < n₁) le_rfl (fun i _ h => f.base_v i h) (fun i _ h => f.target.1 i (by omega))
  have s2 := f.w.same_turn g (by omega : 0 < n₂) le_rfl (fun i _ h => f.base_w i h) (fun i _ h => by rw [f.same_target]; exact f.target.2 i (by omega))
  rw [f.lastF (n₁ - 1) (by have := f.lt_v; omega)] at s1
  rw [f.toFork.D_zero] at s2
  have := f.lastN (n₂ - 1) hk
  omega

theorem F_antitone {i j : ℕ} (hi : o ≤ i) (hij : i ≤ j) (hj : j < n₁) : f.v.D j ≤ f.v.D i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have := ih (by omega)
    rcases f.rightF j (by omega) hj with h | h <;> omega

/-- the last edge of `F` in a direction `d` that `F` passes -/
theorem last_edge {d : ℤ} (h0 : d ≤ f.v.D o) {a : ℕ} (ha : o ≤ a) : a < n₁ → f.v.D a < d →
    ∃ k, o ≤ k ∧ k < a ∧ f.v.D k = d ∧ ∀ l, k < l → l ≤ a → f.v.D l < d := by
  induction a, ha using Nat.le_induction with
  | base => intro _ h; omega
  | succ a ha ih =>
    intro h1 h2
    rcases lt_or_ge (f.v.D a) d with h | h
    · obtain ⟨k, k1, k2, k3, k4⟩ := ih (by omega) h
      refine ⟨k, k1, by omega, k3, fun l a1 a2 => ?_⟩
      rcases Nat.lt_or_ge a l with h' | h'
      · obtain rfl : l = a + 1 := by omega
        exact h2
      · exact k4 l a1 h'
    · refine ⟨a, ha, by omega, ?_, fun l a1 a2 => ?_⟩
      · rcases f.rightF a ha h1 with h' | h' <;> omega
      · obtain rfl : l = a + 1 := by omega
        exact h2

theorem side_step (d e : ℤ) : (e = d → adv (d + 2) (ux e) (uy e) = 0) ∧
    ((e = d - 1 ∨ e = d - 2) → adv (d + 2) (ux e) (uy e) = -1) := by
  unfold adv
  rcases u_cases e with k | k | k | k | k | k <;> split_ifs <;> omega

theorem advance_step' {n : ℕ} (w : Walk n) (g : ℤ) {i : ℕ} (h : i < n) :
    advance g (w.p (i + 1)) = advance g (w.p i) + adv g (ux (w.D i)) (uy (w.D i)) := by
  unfold advance
  rw [w.step_fst h, w.step_snd h, adv_add]

/-- A node of `F` on one of the next two rays behind the ray of direction `d` lies strictly right of the line of this ray. -/
theorem strictly_right {d : ℤ} {k a : ℕ} (hk : k < a) (ha : a < n₁) (hd : f.v.D k = d)
    (hl : ∀ l, k < l → l ≤ a → f.v.D l = d - 1 ∨ f.v.D l = d - 2) :
    advance (d + 2) (f.v.p (a + 1)) < advance (d + 2) (f.v.p k) := by
  have s0 := advance_step' f.v (d + 2) (by omega : k < n₁)
  rw [(side_step d _).1 hd] at s0
  have st : ∀ l, k + 1 ≤ l → l ≤ a → advance (d + 2) (f.v.p (l + 1)) < advance (d + 2) (f.v.p k) := by
    intro l h1
    induction l, h1 using Nat.le_induction with
    | base =>
      intro h2
      have s1 := advance_step' f.v (d + 2) (by omega : k + 1 < n₁)
      rw [(side_step d _).2 (hl (k + 1) (by omega) h2)] at s1
      omega
    | succ l h1 ih =>
      intro h2
      have := ih (by omega)
      have s1 := advance_step' f.v (d + 2) (by omega : l + 1 < n₁)
      rw [(side_step d _).2 (hl (l + 1) (by omega) h2)] at s1
      omega
  exact st a (by omega) le_rfl

/-- **Lemma 7.2 (2).**  A virtual plan does not leave the chain to the right. -/
theorem not_to_the_right : ¬ f.w.D y < f.v.D y := by
  classical
  intro hr
  have hn2 := f.lt_w
  have hn1 := f.lt_v
  have hyo := f.y_le
  have hon := f.o_lt
  by_cases hm : ∃ j, y + 1 ≤ j ∧ j ≤ n₂ ∧ ∃ i, y ≤ i ∧ i ≤ n₁ ∧ f.v.p i = f.w.p j
  · obtain ⟨h1, h2, i, h3, h4, h5⟩ := Nat.find_spec hm
    have hmin : ∀ m, m < Nat.find hm → ¬(y + 1 ≤ m ∧ m ≤ n₂ ∧ ∃ i, y ≤ i ∧ i ≤ n₁ ∧ f.v.p i = f.w.p m) :=
      fun m hm' => Nat.find_min hm hm'
    generalize Nat.find hm = j at h1 h2 h5 hmin
    have hio : o < i := by
      by_contra h
      exact f.last_contact i j (by omega) (by omega) h2 h5
    obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
    obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
    obtain ⟨_, c2, c3⟩ := f.toFork.first_contact f.target (a := a) (b := b) (by omega) h4 (by omega) h2 h5.symm
      (fun i' j' a1 a2 a3 a4 h => hmin j' (by omega) ⟨a3, by omega, i', a1, a2, h⟩) (by omega)
    have c2 := c2 hr
    have hd : f.w.D b ≤ f.v.D o := by
      by_contra h
      exact f.gamma b (a + 1) (by omega) (by omega) (by omega) h4 (by omega) h5.symm
    obtain ⟨k, k1, k2, k3, k4⟩ := f.last_edge hd (a := a) (by omega) (by omega) (by omega)
    rcases Nat.lt_or_ge (a + 1) n₁ with ha | ha
    · have c3 := c3 ha
      have m1 := f.F_antitone (by omega : o ≤ a) (by omega : a ≤ a + 1) ha
      have sr := f.strictly_right k2 (by omega) k3 (fun l a1 a2 => by
        have := k4 l a1 a2
        have := f.F_antitone (by omega : o ≤ l) a2 (by omega)
        omega)
      have be := f.beta b k (by omega) (by omega) k1 (by omega) k3.symm
      have s0 := advance_step' f.w (f.w.D b + 2) (by omega : b < n₂)
      rw [(side_step (f.w.D b) _).1 rfl, ← h5] at s0
      rw [k3] at be
      omega
    · obtain rfl : a + 1 = n₁ := by omega
      have la := f.lastF a rfl
      have hb : b + 1 = n₂ := by
        by_contra h
        have := f.only_end (b + 1) (by omega)
        rw [← h5, f.same_target] at this
        omega
      have := f.counted_direction hb
      omega
  · have e := (f.toFork.ends_on_its_side f.target f.same_target (fun i j a1 a2 a3 a4 h => hm ⟨j, a3, a4, i, a1, a2, h⟩)).2 hr
    obtain ⟨b, rfl⟩ : ∃ b, n₂ = b + 1 := ⟨n₂ - 1, by omega⟩
    obtain ⟨a, rfl⟩ : ∃ a, n₁ = a + 1 := ⟨n₁ - 1, by omega⟩
    have d1 := f.lastF a rfl
    have d2 := f.counted_direction (k := b) rfl
    have be := f.beta b a (by omega) (by omega) (by omega) (by omega) (by omega)
    have s1 := advance_step' f.v (g + 2) (by omega : a < a + 1)
    have s2 := advance_step' f.w (g + 2) (by omega : b < b + 1)
    rw [(side_step g _).1 d1] at s1
    rw [(side_step g _).1 d2] at s2
    rw [d1] at be
    omega

/-- **The end of the plan on the target line moves only in the direction `g + 1`** (used for the cone in Lemma 9.1 (iii)): by (β) for the last rays the
new end is not on the right of the old one. -/
theorem end_moves_left : advance (g + 2) (f.v.p n₁) ≤ advance (g + 2) (f.w.p n₂) := by
  have hn2 := f.lt_w
  have hn1 := f.lt_v
  have hyo := f.y_le
  have hon := f.o_lt
  obtain ⟨b, rfl⟩ : ∃ b, n₂ = b + 1 := ⟨n₂ - 1, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, n₁ = a + 1 := ⟨n₁ - 1, by omega⟩
  have d1 := f.lastF a rfl
  have d2 := f.counted_direction (k := b) rfl
  have be := f.beta b a (by omega) (by omega) (by omega) (by omega) (by omega)
  have s1 := advance_step' f.v (g + 2) (by omega : a < a + 1)
  have s2 := advance_step' f.w (g + 2) (by omega : b < b + 1)
  rw [(side_step g _).1 d1] at s1
  rw [(side_step g _).1 d2] at s2
  rw [d1] at be
  omega

/-- **Lemma 7.2.**  If the next node of `N` is not the next node of `Γ`, then `N` leaves the chain at its last node on it to the left. -/
theorem leaves_to_the_left (h : f.w.p (y + 1) ≠ f.v.p (y + 1)) : f.v.D y < f.w.D y := by
  have h1 := f.not_to_the_right
  rcases lt_trichotomy (f.v.D y) (f.w.D y) with h2 | h2 | h2
  · exact h2
  · exfalso
    apply h
    rw [f.v.step y f.lt_v, f.w.step y f.lt_w, f.same_p y le_rfl, h2]
  · exact absurd h2 h1

end VirtualPlan

end KagomeFront
