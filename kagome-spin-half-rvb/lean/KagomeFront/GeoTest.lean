/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LeftFront
import KagomeFront.WindowFree

/-! # Emptiness test for `GeoTables`

One pair of boards: a straight chain of four edges whose first step is lost (`exOld`, `i = 0`), and a new plan that starts one node after the beginning of the chain by 60 degrees and goes round the nineteen dead nodes (`exNew`).  **`exGeo : GeoTables exOld exNew 0`**, and
`exRenew : RenewAt exOld exNew 2`.  The field `other` speaks about all edges of the plane: an edge with a dead end has an end on the right side, all others are allowed (`allowed_free`). -/

namespace KagomeFront

open Win

/-- the old board: nodes `(-5,0), …, (5,0)`, chain from `(-4,0)` to the front `(0,0)` -/
def exOld : Board := Board.straight (-4, 0) 1 5 10 le_rfl (by norm_num) (by norm_num)

def exNewP (i : ℕ) : ℤ × ℤ := if i ≤ 2 then ((i : ℤ) - 5, 0) else if i ≤ 6 then (-3, (i : ℤ) - 2) else ((i : ℤ) - 9, 4)
def exNewD (i : ℕ) : ℤ := if i < 2 then 0 else if i < 6 then 1 else 0

def exNewW : Walk 14 where
  p := exNewP
  D := exNewD
  step := by intro i hi; interval_cases i <;> decide
  simple := by intro i j h1 h2; interval_cases j <;> interval_cases i <;> decide
  turn := by intro i hi; have : i < 13 := by omega
             interval_cases i <;> decide

/-- the new board: it leaves the old chain at `(-3,0)` -/
def exNew : Board where
  g := 0
  n := 14
  a := 1
  o := 2
  Γ := exNewW
  a_pos := le_rfl
  a_le := by norm_num
  o_lt := by norm_num
  right := by intro k h1 h2; have : k < 13 := by omega
              interval_cases k <;> decide
  last := by intro k h; obtain rfl : k = 13 := by omega
             decide
  target := by intro i hi; interval_cases i <;> decide
  base := by intro i hi; interval_cases i <;> decide
  slit := by intro i hi; interval_cases i <;> decide

/-- the two boards are an old and a new board in the sense of Section 7 -/
theorem exRenew : RenewAt exOld exNew 2 where
  y_le := by decide
  y_lt := by decide
  a_le := by decide
  a := rfl
  o_ge := by decide
  o_le := by decide
  p := by intro i hi; interval_cases i <;> decide
  D := by intro i hi; interval_cases i <;> decide
  right := by intro k h1 h2; have h2 : k + 1 < 14 := h2; have : k < 13 := by omega
              interval_cases k <;> decide
  goal := by decide
  side := by decide

theorem exU0 : u 0 = ((1 : ℤ), (0 : ℤ)) := by decide
theorem exU1 : u 1 = ((0 : ℤ), (1 : ℤ)) := by decide
theorem exU5 : u (-1) = ((1 : ℤ), (-1 : ℤ)) := by decide

/-- along the old chain and then up -/
def upW (s h : ℕ) : Walk (2 + s + h) where
  p i := if i ≤ 2 + s then ((i : ℤ) - 5, 0) else ((s : ℤ) - 3, (i : ℤ) - 2 - s)
  D i := if i < 2 + s then 0 else 1
  step i hi := by
    split_ifs <;> first
      | (exfalso; omega)
      | (rw [exU0]; refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> omega)
      | (rw [exU1]; refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> omega)
  simple i j h1 h2 e := by
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    (try dsimp only at e1 e2)
    split_ifs at e1 e2 <;> (try dsimp only at e1 e2) <;> omega
  turn i hi := by split_ifs <;> omega

/-- along the old chain and then down -/
def downW (s h : ℕ) : Walk (2 + s + h) where
  p i := if i ≤ 2 + s then ((i : ℤ) - 5, 0) else ((i : ℤ) - 5, 2 + (s : ℤ) - i)
  D i := if i < 2 + s then 0 else -1
  step i hi := by
    split_ifs <;> first
      | (exfalso; omega)
      | (rw [exU0]; refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> omega)
      | (rw [exU5]; refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> omega)
  simple i j h1 h2 e := by
    have e1 := congrArg Prod.fst e
    (try dsimp only at e1)
    split_ifs at e1 <;> (try dsimp only at e1) <;> omega
  turn i hi := by split_ifs <;> omega

theorem exNew_up (s h : ℕ) (s1 : 1 ≤ s) (h3 : h ≤ 3) (sh : s + h ≤ 8) : exNew.Right ((s : ℤ) - 3, (h : ℤ)) := by
  refine ⟨2, by decide, le_rfl, 2 + s + h, upW s h, ?_⟩
  exact
  { lt := by omega
    same_p := fun i hi => by
      change (if i ≤ 2 + s then _ else _) = (if i ≤ 2 then _ else _)
      rw [if_pos (by omega), if_pos hi]
    same_D := fun i hi => by
      change (if i < 2 + s then _ else _) = (if i < 2 then _ else _)
      rw [if_pos (by omega), if_pos hi]
    right := by
      change (if 2 < 2 + s then (0 : ℤ) else 1) < 1
      rw [if_pos (by omega)]; norm_num
    ends := by
      change (if 2 + s + h ≤ 2 + s then _ else _) = _
      split_ifs <;> (refine Prod.ext ?_ ?_ <;> dsimp only <;> push_cast <;> omega)
    off := fun i i1 i2 j j1 e => by
      have j1 : j ≤ 14 := j1
      have e1 : (exNewP j).1 = (if i ≤ 2 + s then ((i : ℤ) - 5, (0 : ℤ)) else ((s : ℤ) - 3, (i : ℤ) - 2 - s)).1 := congrArg Prod.fst e
      have e2 : (exNewP j).2 = (if i ≤ 2 + s then ((i : ℤ) - 5, (0 : ℤ)) else ((s : ℤ) - 3, (i : ℤ) - 2 - s)).2 := congrArg Prod.snd e
      unfold exNewP at e1 e2
      split_ifs at e1 e2 <;> (try dsimp only at e1 e2) <;> omega
    low := fun i hi => by
      change advance 0 _ ≤ advance 0 _
      rw [(adv_xy _).1, (adv_xy _).1]
      change (-5 : ℤ) ≤ (if i ≤ 2 + s then ((i : ℤ) - 5, (0 : ℤ)) else ((s : ℤ) - 3, (i : ℤ) - 2 - s)).1
      split_ifs <;> dsimp only <;> omega
    high := fun i hi => by
      change advance 0 _ ≤ advance 0 _
      rw [(adv_xy _).1, (adv_xy _).1]
      change (if i ≤ 2 + s then ((i : ℤ) - 5, (0 : ℤ)) else ((s : ℤ) - 3, (i : ℤ) - 2 - s)).1 ≤ (5 : ℤ)
      split_ifs <;> dsimp only <;> omega }

theorem exNew_down (s h : ℕ) (s1 : 1 ≤ s) (sh : s + h ≤ 8) : exNew.Right ((s : ℤ) - 3 + h, -(h : ℤ)) := by
  refine ⟨2, by decide, le_rfl, 2 + s + h, downW s h, ?_⟩
  exact
  { lt := by omega
    same_p := fun i hi => by
      change (if i ≤ 2 + s then _ else _) = (if i ≤ 2 then _ else _)
      rw [if_pos (by omega), if_pos hi]
    same_D := fun i hi => by
      change (if i < 2 + s then _ else _) = (if i < 2 then _ else _)
      rw [if_pos (by omega), if_pos hi]
    right := by
      change (if 2 < 2 + s then (0 : ℤ) else -1) < 1
      rw [if_pos (by omega)]; norm_num
    ends := by
      change (if 2 + s + h ≤ 2 + s then _ else _) = _
      split_ifs <;> (refine Prod.ext ?_ ?_ <;> dsimp only <;> push_cast <;> omega)
    off := fun i i1 i2 j j1 e => by
      have j1 : j ≤ 14 := j1
      have e1 : (exNewP j).1 = (if i ≤ 2 + s then ((i : ℤ) - 5, (0 : ℤ)) else ((i : ℤ) - 5, 2 + (s : ℤ) - i)).1 := congrArg Prod.fst e
      have e2 : (exNewP j).2 = (if i ≤ 2 + s then ((i : ℤ) - 5, (0 : ℤ)) else ((i : ℤ) - 5, 2 + (s : ℤ) - i)).2 := congrArg Prod.snd e
      unfold exNewP at e1 e2
      split_ifs at e1 e2 <;> (try dsimp only at e1 e2) <;> omega
    low := fun i hi => by
      change advance 0 _ ≤ advance 0 _
      rw [(adv_xy _).1, (adv_xy _).1]
      change (-5 : ℤ) ≤ (if i ≤ 2 + s then ((i : ℤ) - 5, (0 : ℤ)) else ((i : ℤ) - 5, 2 + (s : ℤ) - i)).1
      split_ifs <;> dsimp only <;> omega
    high := fun i hi => by
      change advance 0 _ ≤ advance 0 _
      rw [(adv_xy _).1, (adv_xy _).1]
      change (if i ≤ 2 + s then ((i : ℤ) - 5, (0 : ℤ)) else ((i : ℤ) - 5, 2 + (s : ℤ) - i)).1 ≤ (5 : ℤ)
      split_ifs <;> dsimp only <;> omega }

/-- every dead node lies on the right side of the new path -/
theorem exNew_dead {q : ℤ × ℤ} (h : Pic.dead 3 0 q = true) : exNew.Right q := by
  obtain ⟨x, y⟩ := q
  have b : -3 < x ∧ -3 < x + y ∧ y < 3 ∧ -3 < y ∧ x + y < 3 ∧ x < 3 := by
    simp [Pic.dead] at h
    omega
  rcases le_or_gt 0 y with c | c
  · have := exNew_up (x + 3).toNat y.toNat (by omega) (by omega) (by omega)
    rwa [show (((x + 3).toNat : ℤ) - 3, (y.toNat : ℤ)) = (x, y) from Prod.ext (by dsimp only; omega) (by dsimp only; omega)] at this
  · have := exNew_down (x + y + 3).toNat (-y).toNat (by omega) (by omega)
    rwa [show (((x + y + 3).toNat : ℤ) - 3 + ((-y).toNat : ℤ), -((-y).toNat : ℤ)) = (x, y) from Prod.ext (by dsimp only; omega) (by dsimp only; omega)] at this

theorem exOld_p (i : ℕ) : exOld.Γ.p i = ((i : ℤ) - 5, 0) := by
  change ((-4 : ℤ) + (i : ℤ) - ((1 : ℕ) : ℤ), (0 : ℤ)) = _
  refine Prod.ext ?_ rfl
  dsimp only; push_cast; ring

/-- the right side of the old path lies below it -/
theorem exOld_below {v : ℤ × ℤ} (h : exOld.Right v) : v.2 < 0 := by
  obtain ⟨y, y1, y2, m, W, F⟩ := h
  have y1 : 1 ≤ y := y1
  have ym := F.lt
  have key : ∀ k, y + 1 + k ≤ m → (W.p (y + 1 + k)).2 < 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have s := W.step y ym
      have r : W.D y < 0 := F.right
      have t := W.turn (y - 1) (by omega)
      rw [show y - 1 + 1 = y by omega, F.same_D (y - 1) (by omega)] at t
      have t0 : exOld.Γ.D (y - 1) = 0 := rfl
      rw [F.same_p y le_rfl, exOld_p] at s
      have s2 := congrArg Prod.snd s
      change (W.p (y + 1)).2 = 0 + uy (W.D y) at s2
      rw [Nat.add_zero, s2]
      rcases u_cases (W.D y) with c | c | c | c | c | c <;> omega
    | succ k ih =>
      intro hk
      have i0 := ih (by omega)
      have s := W.step (y + 1 + k) (by omega)
      have s2 := congrArg Prod.snd s
      change (W.p (y + 1 + k + 1)).2 = (W.p (y + 1 + k)).2 + uy (W.D (y + 1 + k)) at s2
      have lo := F.low (y + 1 + k + 1) (by omega)
      have hi := F.high (y + 1 + k + 1) (by omega)
      rw [exOld_p] at lo hi
      change advance 0 _ ≤ advance 0 _ at lo
      change advance 0 _ ≤ advance 0 _ at hi
      rw [(adv_xy _).1, (adv_xy _).1] at lo hi
      have hi : (W.p (y + 1 + k + 1)).1 ≤ (10 : ℤ) - 5 := hi
      have lo : ((0 : ℕ) : ℤ) - 5 ≤ (W.p (y + 1 + k + 1)).1 := lo
      have le : (W.p (y + 1 + k + 1)).2 ≤ 0 := by rcases u_cases (W.D (y + 1 + k)) with c | c | c | c | c | c <;> omega
      rw [show y + 1 + (k + 1) = y + 1 + k + 1 by omega]
      refine lt_of_le_of_ne le fun e0 => ?_
      refine F.off (y + 1 + k + 1) (by omega) (by omega) ((W.p (y + 1 + k + 1)).1 + 5).toNat (by change _ ≤ 10; omega) ?_
      rw [exOld_p]
      exact Prod.ext (by dsimp only; omega) e0.symm
  have := key (m - y - 1) (by omega)
  rwa [show y + 1 + (m - y - 1) = m by omega, F.ends] at this

theorem ex_go (X : ℤ × ℤ) (d : ℕ) : go X d 1 = X + U d :=
  Prod.ext (by change X.1 + 1 * (U d).1 = X.1 + (U d).1; ring) (by change X.2 + 1 * (U d).2 = X.2 + (U d).2; ring)

theorem exOld_step : exOld.stepAt 0 = (org (0, 0) 0 0, 0) := by decide

theorem ex_apart {X : ℤ × ℤ} {d : ℕ} (d6 : d < 6) (a1 : Pic.dead 3 0 X = false) (a2 : Pic.dead 3 0 (X + U d) = false) : ∀ j, j < 3 → (exOld.bare 0).Apart (exOld.stepAt 0) (own X d j) (org X d j, d) := fun j hj => by
  rw [exOld_step]
  exact apart_of_allowed (M := []) (allowed_free (by norm_num) d6 a1 (by rw [ex_go]; exact a2)) hj (fun s hs => absurd hs List.not_mem_nil) (fun s hs => absurd hs List.not_mem_nil)

theorem ex_patch : ∀ T ∈ patch 0, -6 ≤ T.1.1 := by decide +kernel
theorem ex_far : ∀ s ∈ fine (-4, 0) 0 ++ fine (-3, 0) 0, s.1.1 ≤ -7 ∧ s ∈ sides (s.1, true) := by decide
theorem ex_table : ∀ k < 14, 2 ≤ k → (Pic.dead 3 0 (exNewP k) = false ∧ Pic.dead 3 0 (exNewP k + U (dir6 (exNewD k))) = false ∧ 0 ≤ (exNewP k + U (dir6 (exNewD k))).2) ∧
    Pic.dead 3 0 (exNewP (k + 1)) = false ∧ Pic.dead 3 0 (exNewP (k + 1) + U (dir6 (exNewD k))) = false ∧ 0 ≤ (exNewP (k + 1) + U (dir6 (exNewD k))).2 := by decide

/-- **`GeoTables` is not empty** -/
theorem exGeo : GeoTables exOld exNew 0 where
  back h := absurd h (by norm_num)
  kept := by
    rintro s ⟨k, k1, k2, h⟩
    have k1 : 1 ≤ k := k1
    have k2 : k < 2 := k2
    obtain rfl : k = 1 := by omega
    have a1 : exNew.Γ.p 1 = (-4, 0) := by decide
    have a2 : exNew.Γ.p (1 + 1) = (-3, 0) := by decide
    have a3 : dir6 (exNew.Γ.D 1) = 0 := by decide
    rw [a1, a2, a3] at h
    obtain ⟨b1, b2⟩ := ex_far s (List.mem_append.2 (h.imp_right And.right))
    refine ⟨(s.1, true), b2, fun w => ?_⟩
    rw [exOld_step] at w
    have n : Near (org (0, 0) 0 0) 0 (s.1, true) := by
      have w : InWin _ _ _ _ := w
      cases w with
      | seed => assumption
      | pass => assumption
    have := ex_patch _ n
    have o : (org (0, 0) 0 0).1 = 0 := by decide
    change -6 ≤ s.1.1 - (org (0, 0) 0 0).1 at this
    omega
  whole e := absurd e (by decide)
  new := by
    rintro X d ⟨k, k1, k2, rfl, hX⟩
    obtain ⟨t1, t2⟩ := ex_table k k2 k1
    have d6 := dir6_lt (exNew.Γ.D k)
    rcases hX with rfl | ⟨-, -, rfl⟩
    · exact ⟨fun h => absurd (exOld_below h) (not_lt.2 t1.2.2), ex_apart d6 t1.1 t1.2.1⟩
    · exact ⟨fun h => absurd (exOld_below h) (not_lt.2 t2.2.2), ex_apart d6 t2.1 t2.2.1⟩
  other X d d6 h1 h2 _ := ex_apart d6 (Bool.eq_false_iff.2 fun h => h1 (exNew_dead h)) (Bool.eq_false_iff.2 fun h => h2 (exNew_dead h))

end KagomeFront

#print axioms KagomeFront.exGeo
#print axioms KagomeFront.exRenew
