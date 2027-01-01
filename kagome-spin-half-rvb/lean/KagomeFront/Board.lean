/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Rule
import KagomeFront.Side
import KagomeFront.Front

/-! # The walk on the lattice: positions and moves

A `Board` is what one sees on the coarse lattice at one moment: a self-avoiding path made of the base path (up to the node number `a`), the chain (up to the front, number `o`) and the plan
(up to the target line, number `n`).  A `State` is a board with the cost of the plan and a few marks.  `Ahead`, `Renew`, `UnitMove`, `TurnMove`, `LastMove` say what one step of the walk may do.
Nothing here is assumed about probabilities.  `Lawful` proves from this the list `Rule.Lawful`. -/

namespace KagomeFront

open Finset

/-! ## Paths -/

/-- right corners from `y` on and a last edge of direction `g`: there is a last corner -/
theorem Walk.last_corner {n : ℕ} (w : Walk n) {g : ℤ} {y : ℕ} (hy : y < n)
    (R : ∀ k, y ≤ k → k + 1 < n → w.D (k + 1) = w.D k ∨ w.D (k + 1) = w.D k - 1) (L : ∀ k, k + 1 = n → w.D k = g)
    (T : ∀ i, i ≤ n → advance g (w.p i) ≤ advance g (w.p n)) : ∃ z, ∃ c : ChainAndPlan n g y z, c.toWalk = w := by
  classical
  have ex : ∃ z, y ≤ z ∧ z < n ∧ ∀ i, z ≤ i → i < n → w.D i = g := ⟨n - 1, by omega, by omega, fun i h1 h2 => L i (by omega)⟩
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, ⟨w, h1, h2, R, fun i a1 a2 => ?_, h3, T⟩, rfl⟩
  have a3 := h3 (i + 1) (by omega) (by omega)
  rcases R i a1 (by omega) with h | h
  · exfalso
    refine Nat.find_min ex (show i < Nat.find ex by omega) ⟨a1, by omega, fun j b1 b2 => ?_⟩
    rcases Nat.lt_or_ge i j with hj | hj
    · exact h3 j (by omega) b2
    · obtain rfl : j = i := by omega
      omega
  · omega

/-- `m` steps change an advance by at most `m` -/
theorem Walk.lip {n : ℕ} (w : Walk n) (j : ℤ) (i m : ℕ) (h : i + m ≤ n) :
    advance j (w.p i) - m ≤ advance j (w.p (i + m)) ∧ advance j (w.p (i + m)) ≤ advance j (w.p i) + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 := VirtualPlan.advance_step' w j (show i + m < n by omega)
    have h4 := adv_ge j (w.D (i + m))
    have h5 := adv_le_one j (w.D (i + m))
    rw [show i + (m + 1) = i + m + 1 by omega]
    push_cast
    constructor <;> omega

theorem Walk.near {n : ℕ} (w : Walk n) (j : ℤ) {i i' m : ℕ} (h1 : i ≤ i') (h2 : i' ≤ i + m) (h3 : i' ≤ n) : |av j (w.p i') - av j (w.p i)| ≤ m := by
  obtain ⟨l, rfl⟩ : ∃ l, i' = i + l := ⟨i' - i, by omega⟩
  obtain ⟨a1, a2⟩ := w.lip j i l h3
  have b1 : av j (w.p i) - l ≤ av j (w.p (i + l)) := by unfold av; exact_mod_cast a1
  have b2 : av j (w.p (i + l)) ≤ av j (w.p i) + l := by unfold av; exact_mod_cast a2
  have b3 : (l : ℝ) ≤ m := by exact_mod_cast (by omega : l ≤ m)
  rw [abs_le]; constructor <;> linarith

/-- a stretch of direction `g` -/
theorem Walk.ray_adv {n : ℕ} (w : Walk n) {g : ℤ} (i m : ℕ) (h : i + m ≤ n) (hD : ∀ k, i ≤ k → k < i + m → w.D k = g) :
    advance g (w.p (i + m)) = advance g (w.p i) + m ∧ advance (g - 1) (w.p (i + m)) = advance (g - 1) (w.p i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (by omega) (fun k a b => hD k a (by omega))
    have e := hD (i + m) (by omega) (by omega)
    have h3 := VirtualPlan.advance_step' w g (show i + m < n by omega)
    have h4 := VirtualPlan.advance_step' w (g - 1) (show i + m < n by omega)
    rw [e, adv_u_self g g rfl] at h3
    have h5 : adv (g - 1) (ux g) (uy g) = 0 := by
      rcases adv_cases (g - 1) (ux g) (uy g) with k | k | k | k | k | k <;> rcases u_cases g with h | h | h | h | h | h <;> omega
    rw [e, h5] at h4
    rw [show i + (m + 1) = i + m + 1 by omega]
    push_cast
    constructor <;> omega

/-! ## Boards -/

/-- base path, chain and plan at one moment -/
structure Board where
  /-- final direction -/
  g : ℤ
  n : ℕ
  /-- number of the first node of the chain -/
  a : ℕ
  /-- number of the front -/
  o : ℕ
  Γ : Walk n
  a_pos : 1 ≤ a
  a_le : a ≤ o
  o_lt : o < n
  /-- the plan has right corners only and ends with the direction `g` on the target line, which it reaches only there -/
  right : ∀ k, o ≤ k → k + 1 < n → Γ.D (k + 1) = Γ.D k ∨ Γ.D (k + 1) = Γ.D k - 1
  last : ∀ k, k + 1 = n → Γ.D k = g
  target : ∀ i, i < n → advance g (Γ.p i) < advance g (Γ.p n)
  /-- the base path begins behind all nodes, and none of its nodes is in front of its end `p a` -/
  base : ∀ i, i ≤ n → advance g (Γ.p 0) ≤ advance g (Γ.p i)
  slit : ∀ i, i ≤ a → advance g (Γ.p i) ≤ advance g (Γ.p a)

namespace Board

variable (B : Board)

/-- the nearest node of the chain, seen from the target line -/
def top : ℤ := (Icc B.a B.o).sup' ⟨B.a, mem_Icc.mpr ⟨le_rfl, B.a_le⟩⟩ (fun i => advance B.g (B.Γ.p i))

theorem le_top {i : ℕ} (h1 : B.a ≤ i) (h2 : i ≤ B.o) : advance B.g (B.Γ.p i) ≤ B.top :=
  Finset.le_sup' (fun i => advance B.g (B.Γ.p i)) (mem_Icc.mpr ⟨h1, h2⟩)

theorem top_at : ∃ i, B.a ≤ i ∧ i ≤ B.o ∧ advance B.g (B.Γ.p i) = B.top := by
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup' (⟨B.a, mem_Icc.mpr ⟨le_rfl, B.a_le⟩⟩ : (Icc B.a B.o).Nonempty) (fun i => advance B.g (B.Γ.p i))
  exact ⟨i, (mem_Icc.mp hi).1, (mem_Icc.mp hi).2, h.symm⟩

/-- steps from the nearest node of the chain to the target line -/
def rr : ℤ := advance B.g (B.Γ.p B.n) - B.top

theorem rr_pos : 0 < B.rr := by
  obtain ⟨i, h1, h2, h3⟩ := B.top_at
  have := B.target i (by have := B.o_lt; omega)
  unfold rr; omega

theorem target' (i : ℕ) (h : i ≤ B.n) : advance B.g (B.Γ.p i) ≤ advance B.g (B.Γ.p B.n) := by
  rcases Nat.lt_or_ge i B.n with h' | h'
  · exact (B.target i h').le
  · rw [show i = B.n by omega]

/-- the last corner of the plan, with Lemma 8.1 -/
theorem corner : ∃ z, B.o ≤ z ∧ z < B.n ∧ (∀ i, z ≤ i → i < B.n → B.Γ.D i = B.g) ∧ (z : ℤ) + B.rr ≤ B.n ∧
    ∀ j, B.o ≤ j → j < B.n → B.top < advance B.g (B.Γ.p (j + 1)) → z ≤ j := by
  obtain ⟨z, c, e⟩ := B.Γ.last_corner B.o_lt B.right B.last B.target'
  obtain ⟨-, h2, h3⟩ := c.growing_front B.a_le (by rw [e]; exact B.base) (by rw [e]; exact B.slit)
  rw [e] at h2 h3
  refine ⟨z, c.start_le, c.corner_lt, fun i a b => by have := c.lastRay i a b; rwa [e] at this, ?_, fun j a b h => h2 j a b (fun i x y => lt_of_le_of_lt (B.le_top x y) h)⟩
  have hr := B.rr_pos
  have := h3 B.rr.toNat (fun i x y => by have := B.le_top x y; have : B.rr = advance B.g (B.Γ.p B.n) - B.top := rfl; omega)
  omega

/-- the four numbers of the plan -/
theorem plan_num : advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.o) ≤ (B.n : ℤ) - B.o ∧ B.rr ≤ advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.o) ∧
    -((B.n : ℤ) - B.o - B.rr) ≤ advance (B.g - 1) (B.Γ.p B.n) - advance (B.g - 1) (B.Γ.p B.o) ∧
    advance (B.g - 1) (B.Γ.p B.n) - advance (B.g - 1) (B.Γ.p B.o) ≤ (B.n : ℤ) - B.o - B.rr := by
  obtain ⟨z, z1, z2, z3, z4, -⟩ := B.corner
  have o1 := B.o_lt
  have l1 := B.Γ.lip B.g B.o (B.n - B.o) (by omega)
  rw [show B.o + (B.n - B.o) = B.n by omega] at l1
  have l2 := B.Γ.lip (B.g - 1) B.o (z - B.o) (by omega)
  rw [show B.o + (z - B.o) = z by omega] at l2
  have l3 := (B.Γ.ray_adv (g := B.g) z (B.n - z) (by omega) (fun k a b => z3 k a (by omega))).2
  rw [show z + (B.n - z) = B.n by omega] at l3
  have t := B.le_top B.a_le le_rfl
  have e : B.rr = advance B.g (B.Γ.p B.n) - B.top := rfl
  refine ⟨by omega, by omega, by omega, by omega⟩

end Board

/-! ## Moves of the board -/

/-- the unit succeeds: one or two edges of the plan are added to the chain -/
structure Ahead (s t : Board) : Prop where
  n : t.n = s.n
  p : ∀ i, i ≤ s.n → t.Γ.p i = s.Γ.p i
  D : ∀ i, i < s.n → t.Γ.D i = s.Γ.D i
  a : t.a = s.a
  lt : s.o < t.o
  le : t.o ≤ s.o + 2

/-- a step of the unit is lost: at the front `o'` (the old front, or one edge farther) a new virtual plan is taken, which leaves the chain at the node number `y`; the new front is `y`, or the
next node, if this is a tip -/
structure RenewAt (s t : Board) (y : ℕ) : Prop where
  y_le : y ≤ s.o + 1
  y_lt : y < s.n
  a_le : s.a ≤ y
  a : t.a = s.a
  o_ge : y ≤ t.o
  o_le : t.o ≤ y + 1
  /-- up to the node number `y` it is the old path -/
  p : ∀ i, i ≤ y → t.Γ.p i = s.Γ.p i
  D : ∀ i, i < y → t.Γ.D i = s.Γ.D i
  right : ∀ k, y ≤ k → k + 1 < t.n → t.Γ.D (k + 1) = t.Γ.D k ∨ t.Γ.D (k + 1) = t.Γ.D k - 1
  /-- both plans end on the target line, the new one not farther to the right -/
  goal : advance s.g (t.Γ.p t.n) = advance s.g (s.Γ.p s.n)
  side : advance (s.g + 2) (s.Γ.p s.n) ≤ advance (s.g + 2) (t.Γ.p t.n)

def Renew (s t : Board) : Prop := ∃ y, RenewAt s t y

/-- the first plan, before the procedure of Lemma 7.4 -/
theorem Renew.of_virtual {s t : Board} {y o' : ℕ} (f : VirtualPlan s.g s.n t.n y o') (fv : f.v = s.Γ) (fw : f.w = t.Γ) (R : f.RightN) (o2 : o' ≤ s.o + 1) (y1 : s.a ≤ y) (ea : t.a = s.a)
    (y2 : y ≤ t.o) (y3 : t.o ≤ y + 1) : Renew s t :=
  ⟨y, f.y_le.trans o2, f.lt_v, y1, ea, y2, y3, fun i h => by rw [← fv, ← fw]; exact f.same_p i h, fun i h => by rw [← fv, ← fw]; exact f.same_D i h, by rw [← fw]; exact R,
    by rw [← fv, ← fw]; exact f.same_target, by rw [← fv, ← fw]; exact f.end_moves_left⟩

variable {s t : Board}

/-- the new nodes of the chain are at most two steps nearer to the target line -/
theorem move_two (hg : t.g = s.g) (h : Ahead s t ∨ Renew s t) : t.top ≤ s.top + 2 := by
  obtain ⟨i, i1, i2, i3⟩ := t.top_at
  have hs := s.o_lt
  have ha := s.a_le
  have front := s.le_top ha le_rfl
  rw [← i3, hg]
  rcases h with A | ⟨y, V⟩
  · have := t.o_lt
    have h1 := A.n; have h2 := A.lt; have h3 := A.le; have h4 := A.a
    rw [A.p i (by omega)]
    rcases Nat.lt_or_ge s.o i with h | h
    · have := (s.Γ.lip s.g s.o (i - s.o) (by omega)).2
      rw [show s.o + (i - s.o) = i by omega] at this
      omega
    · have := s.le_top (i := i) (by omega) h; omega
  · have yo := V.y_le; have yv := V.y_lt; have y1 := V.a_le; have ea := V.a; have y2 := V.o_ge; have y3 := V.o_le
    have old : ∀ i, s.a ≤ i → i ≤ y → advance s.g (t.Γ.p i) ≤ s.top + 1 := by
      intro i h1 h2
      rw [V.p i h2]
      rcases Nat.lt_or_ge s.o i with h | h
      · have := (s.Γ.lip s.g s.o (i - s.o) (by omega)).2
        rw [show s.o + (i - s.o) = i by omega] at this
        omega
      · have := s.le_top (i := i) (by omega) h; omega
    rcases Nat.lt_or_ge y i with h | h
    · have := (t.Γ.lip s.g y 1 (by have := t.o_lt; omega)).2
      rw [show y + 1 = i by omega] at this
      have := old y y1 le_rfl
      push_cast at *; omega
    · have := old i (by omega) h; omega

/-- both plans end on the same line, and the end moves only to the left -/
theorem move_goal (hg : t.g = s.g) (h : Ahead s t ∨ Renew s t) : advance s.g (t.Γ.p t.n) = advance s.g (s.Γ.p s.n) ∧ advance (s.g + 2) (s.Γ.p s.n) ≤ advance (s.g + 2) (t.Γ.p t.n) := by
  rcases h with A | ⟨y, V⟩
  · have e : t.Γ.p t.n = s.Γ.p s.n := (congrArg t.Γ.p A.n).trans (A.p s.n le_rfl)
    rw [e]; exact ⟨rfl, le_rfl⟩
  · exact ⟨V.goal, V.side⟩

theorem move_base (h : Ahead s t ∨ Renew s t) : t.Γ.p t.a = s.Γ.p s.a := by
  rcases h with A | ⟨y, V⟩
  · rw [A.a, A.p s.a (by have := s.a_le; have := s.o_lt; omega)]
  · rw [V.a, V.p s.a V.a_le]

/-- **Lemma 8.1 (ii) for one unit.**  If the chain comes nearer to the target line, either the new plan is only a last ray, whose length is the distance, or the old one was one. -/
theorem move_down (hg : t.g = s.g) (h : Ahead s t ∨ Renew s t) (lower : t.rr < s.rr) :
    ((∀ k, t.o + 1 ≤ k → k < t.n → t.Γ.D k = t.g) ∧ (t.n : ℤ) - t.o ≤ t.rr) ∨ ((∀ k, s.o + 1 ≤ k → k < s.n → s.Γ.D k = s.g) ∧ (s.n : ℤ) - s.o ≤ s.rr) := by
  have G := (move_goal hg h).1
  have e1 : t.rr = advance t.g (t.Γ.p t.n) - t.top := rfl
  have e2 : s.rr = advance s.g (s.Γ.p s.n) - s.top := rfl
  rw [hg] at e1
  have up : s.top < t.top := by omega
  obtain ⟨i, i1, i2, i3⟩ := t.top_at
  have hs := s.o_lt
  have ht := t.o_lt
  have ha := s.a_le
  obtain ⟨z, z1, z2, z3, z4, z5⟩ := s.corner
  rcases h with A | ⟨y, V⟩
  · left
    have h1 := A.n; have h2 := A.lt; have h3 := A.le; have h4 := A.a
    have pi := A.p i (by omega)
    have io : s.o < i := by
      by_contra hh
      have := s.le_top (i := i) (by omega) (by omega)
      rw [hg, pi] at i3; omega
    have hz := z5 (i - 1) (by omega) (by omega) (by rw [show i - 1 + 1 = i by omega, ← pi, ← hg, i3]; exact up)
    have D : ∀ k, i ≤ k → k < t.n → t.Γ.D k = t.g := fun k k1 k2 => by rw [A.D k (by omega), hg]; exact z3 k (by omega) (by omega)
    refine ⟨fun k k1 k2 => D k (by omega) k2, ?_⟩
    have r := (t.Γ.ray_adv (g := t.g) i (t.n - i) (by omega) (fun k k1 k2 => D k k1 (by omega))).1
    rw [show i + (t.n - i) = t.n by omega, i3, hg] at r
    omega
  · have same := V.p
    have yo := V.y_le; have yv := V.y_lt; have y1 := V.a_le; have ea := V.a; have y2 := V.o_ge; have y3 := V.o_le
    by_cases hh : ∃ j, s.a ≤ j ∧ j ≤ y ∧ s.top < advance s.g (t.Γ.p j)
    · right
      obtain ⟨j, j1, j2, j3⟩ := hh
      rw [same j j2] at j3
      have jo : s.o < j := by
        by_contra hh
        have := s.le_top (i := j) j1 (by omega)
        omega
      obtain rfl : j = s.o + 1 := by omega
      have hz := z5 s.o le_rfl hs j3
      have D : ∀ k, s.o ≤ k → k < s.n → s.Γ.D k = s.g := fun k k1 k2 => z3 k (by omega) k2
      refine ⟨fun k k1 k2 => D k (by omega) k2, ?_⟩
      have r := (s.Γ.ray_adv (g := s.g) s.o (s.n - s.o) (by omega) (fun k k1 k2 => D k k1 (by omega))).1
      rw [show s.o + (s.n - s.o) = s.n by omega] at r
      have l := (s.Γ.lip s.g s.o 1 (by omega)).2
      push_cast at l
      omega
    · left
      push_neg at hh
      have iy : y < i := by
        by_contra h'
        have := hh i (by omega) (by omega)
        rw [hg] at i3; omega
      obtain rfl : i = y + 1 := by omega
      have R' := V.right
      obtain ⟨z', c, e⟩ := t.Γ.last_corner (by omega) R' t.last t.target'
      obtain ⟨-, k2, -⟩ := c.growing_front (a := t.a) (by omega) (by rw [e]; exact t.base) (by rw [e]; exact t.slit)
      rw [e] at k2
      have hz := k2 y le_rfl (by omega) (fun j j1 j2 => by rw [i3, hg]; exact lt_of_le_of_lt (hh j (by omega) j2) up)
      have D : ∀ k, y ≤ k → k < t.n → t.Γ.D k = t.g := fun k k1 k2 => by have := c.lastRay k (by omega) k2; rwa [e] at this
      refine ⟨fun k k1 k2 => D k (by omega) k2, ?_⟩
      have r := (t.Γ.ray_adv (g := t.g) (y + 1) (t.n - (y + 1)) (by omega) (fun k k1 k2 => D k (by omega) (by omega))).1
      rw [show y + 1 + (t.n - (y + 1)) = t.n by omega, i3, hg] at r
      omega

end KagomeFront
