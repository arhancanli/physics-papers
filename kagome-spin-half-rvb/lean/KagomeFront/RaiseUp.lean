/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RaiseHeart

/-! # The two boards of a raise to 1, 2, 3, 5

`Up B t f z c Z`: the new board `t` keeps the old path from `p_a` to `p_z` (`z` the last corner of the old plan, or the node before the front), its front is `p_f`, `f = o` or `f = o - 1`; behind `p_z` it runs in the direction `g + 1` (`c = 0`), or first one edge `g + 2` (`c = 1`, the way out);
the way out is taken exactly when the last corner `g + 1 -> g` is the new front, because there the first edge of the straight ray is the overshoot that is cut already.  Nothing is said about the base path.
PAPER PROOFS.  `ray0`: `p_z + u(g+1)` is not right of the old path.  Else, step by step in the direction `g`, neither is off the path (`side`) until `p_(z+2) + u(g+1)`, which lies in the left fan of a node of the old plan: contradiction (`left_fan`).  `new_not`: no node of the new plan is right of the old path:
the first one because of `ray0`, the others one after the other, backwards along the ray, on which `A_g` is constant.  `tip_not`: nor the end of the overshoot of the way out.  `grow`: the heart (`Board.carry`) with `L = ∅`.
`geo`: the five clauses of `GeoQ`, from the growth of the right side on `Ω`. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

theorem adv_s0 (g : ℤ) : advance g (u (g + 1)) = 0 := by
  have h := (adv_unit (g + 1)).2.1
  rw [show g + 1 + 2 = g + 3 by ring, advance_opp3] at h; omega
theorem adv_s2 (g : ℤ) : advance g (u (g + 2)) = -1 := by
  have h := (adv_unit (g + 3)).2.2.2.1
  rw [show g + 3 - 1 = g + 2 by ring, advance_opp3] at h; omega
theorem u_midR (g : ℤ) : u (g + 2) + u g = u (g + 1) := by
  have key : ∀ d, d < 6 → U ((d + 2) % 6) + U d = U ((d + 1) % 6) := by decide
  have b : dir6 (g + 2) = (dir6 g + 2) % 6 := by unfold dir6; omega
  have b' : dir6 (g + 1) = (dir6 g + 1) % 6 := by unfold dir6; omega
  rw [u_dir6 (g + 2), u_dir6 g, u_dir6 (g + 1), b, b']; exact key _ (dir6_lt _)

theorem Board.Right.low {B : Board} {v : ℤ × ℤ} (h : B.Right v) : advance B.g (B.Γ.p 0) ≤ advance B.g v := by
  obtain ⟨y, -, -, m, W, F⟩ := h
  have := F.low m le_rfl; rwa [F.ends] at this

theorem Board.ChainEdge.endsR {B : Board} {X : ℤ × ℤ} {d : ℕ} (h : B.ChainEdge X d) : ∃ k, B.a ≤ k ∧ k < B.o ∧ ((X = B.Γ.p k ∧ X + U d = B.Γ.p (k + 1)) ∨ (X = B.Γ.p (k + 1) ∧ X + U d = B.Γ.p k)) := by
  obtain ⟨k, k1, k2, h⟩ := h
  have s := B.Γ.step k (by have := B.o_lt; omega)
  refine ⟨k, k1, k2, h.imp (fun ⟨a, b⟩ => ⟨a, ?_⟩) fun ⟨a, b⟩ => ⟨a, ?_⟩⟩
  · rw [a, b, ← u_dir6, ← s]
  · rw [a, b, ← u_dir6, s, add_assoc, u_rev, add_zero]

structure Up (B t : Board) (f z c Z : ℕ) : Prop where
  g : t.g = B.g + 1
  deep : ∀ i, B.a ≤ i → i ≤ B.n → advance B.g (B.Γ.p 0) + 1 ≤ advance B.g (B.Γ.p i)
  af : B.a < f
  fo : f ≤ B.o
  oo : B.o ≤ f + 1
  fz : f ≤ z
  zn : z + 3 ≤ B.n
  fzo : f < z → B.o = f
  o : t.o = t.a + (f - B.a)
  hZ : Z = t.a + (z - B.a)
  Zn : Z + 2 ≤ t.n
  p : ∀ j, j ≤ z - B.a → t.Γ.p (t.a + j) = B.Γ.p (B.a + j)
  D : ∀ j, j < z - B.a → t.Γ.D (t.a + j) = B.Γ.D (B.a + j)
  zg : ∀ k, z ≤ k → k < B.n → B.Γ.D k = B.g
  lo : B.g ≤ B.Γ.D (z - 1)
  up : B.Γ.D (z - 1) ≤ B.g + 1
  corner : f < z → B.Γ.D (z - 1) = B.g + 1
  atF : B.o = z → B.Γ.D (z - 1) = B.g + 1
  wc : (c = 1 ∧ f = z ∧ B.Γ.D (z - 1) = B.g + 1) ∨ (c = 0 ∧ (f = z → B.Γ.D (z - 1) = B.g))
  D0 : t.Γ.D Z = B.g + 1 + c
  D1 : ∀ i, 1 ≤ i → Z + i < t.n → t.Γ.D (Z + i) = B.g + 1
  /-- the new plan is off the old path -/
  new : ∀ i, 1 ≤ i → Z + i ≤ t.n → ∀ j, j ≤ B.n → B.Γ.p j ≠ t.Γ.p (Z + i)
  /-- and so are the left neighbours of the next nodes of the old last ray -/
  side : ∀ s, s ≤ 2 → ∀ j, j ≤ B.n → B.Γ.p j ≠ B.Γ.p (z + s) + u (B.g + 1)

namespace Up
variable {B t : Board} {f z c Z : ℕ}

theorem pz (U : Up B t f z c Z) : t.Γ.p Z = B.Γ.p z := by
  have a := U.af; have b := U.fz
  rw [U.hZ, U.p _ le_rfl, show B.a + (z - B.a) = z by omega]

theorem ray0 (U : Up B t f z c Z) : ¬ B.Right (B.Γ.p z + u (B.g + 1)) := by
  have zn := U.zn; have oo := U.oo; have fz := U.fz
  have st : ∀ s, s < 2 → B.Right (B.Γ.p (z + s) + u (B.g + 1)) → B.Right (B.Γ.p (z + (s + 1)) + u (B.g + 1)) := fun s hs r => by
    have e : B.Γ.p (z + s) + u (B.g + 1) + u B.g = B.Γ.p (z + (s + 1)) + u (B.g + 1) := by
      rw [show z + (s + 1) = z + s + 1 by omega, B.Γ.step (z + s) (by omega), U.zg (z + s) (by omega) (by omega), add_right_comm]
    have q := r.step B.g
    rw [e] at q
    refine q (U.side (s + 1) (by omega)) ?_ ?_
    · rw [advance_add, adv_s0, add_zero]; exact B.target' _ (by omega)
    · rw [advance_add, adv_s0, add_zero]; exact B.base _ (by omega)
  intro r
  have r2 := st 1 (by omega) (st 0 (by omega) r)
  refine B.left_fan (k := z + 1) (δ := B.g + 1) (by omega) (by omega) ?_ ?_ r2
  · rw [U.zg _ (by omega) (by omega)]; omega
  · rw [U.zg _ (by omega) (by omega)]; omega

theorem p1 (U : Up B t f z c Z) : t.Γ.p (Z + 1) = B.Γ.p z + u (B.g + 1 + c) := by
  have := U.Zn
  rw [t.Γ.step Z (by omega), U.pz, U.D0]

theorem adv_new (U : Up B t f z c Z) : ∀ i, Z + (i + 1) ≤ t.n → advance B.g (t.Γ.p (Z + (i + 1))) = advance B.g (B.Γ.p z) - c
  | 0, _ => by
    rw [Nat.zero_add, U.p1, advance_add]
    rcases U.wc with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · rw [show B.g + 1 + ((1 : ℕ) : ℤ) = B.g + 2 by push_cast; ring, adv_s2]; push_cast; ring
    · rw [show B.g + 1 + ((0 : ℕ) : ℤ) = B.g + 1 by push_cast; ring, adv_s0]; push_cast; ring
  | i + 1, h => by
    rw [show Z + (i + 1 + 1) = Z + (i + 1) + 1 by omega, t.Γ.step _ (by omega), U.D1 (i + 1) (by omega) (by omega), advance_add, adv_s0, add_zero]
    exact adv_new U i (by omega)

theorem strip_new (U : Up B t f z c Z) {i : ℕ} (hi : Z + (i + 1) ≤ t.n) : advance B.g (t.Γ.p (Z + (i + 1))) ≤ advance B.g (B.Γ.p B.n) ∧ advance B.g (B.Γ.p 0) ≤ advance B.g (t.Γ.p (Z + (i + 1))) := by
  rw [U.adv_new i hi]
  have a := U.af; have b := U.fz; have zn := U.zn
  have h1 := U.deep z (by omega) (by omega)
  have h2 := B.target' z (by omega)
  have c1 : (c : ℤ) ≤ 1 := by rcases U.wc with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> norm_num
  constructor <;> omega

/-- **no node of the new plan is right of the old path** -/
theorem new_not (U : Up B t f z c Z) : ∀ i, Z + (i + 1) ≤ t.n → ¬ B.Right (t.Γ.p (Z + (i + 1)))
  | 0, _ => by
    have zn := U.zn
    rw [Nat.zero_add, U.p1]
    rcases U.wc with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · rw [show B.g + 1 + ((1 : ℕ) : ℤ) = B.g + 2 by push_cast; ring]
      intro r
      have q := r.step B.g
      rw [add_assoc, u_midR] at q
      refine U.ray0 (q (U.side 0 (by omega)) ?_ ?_)
      · rw [advance_add, adv_s0, add_zero]; exact B.target' _ (by omega)
      · rw [advance_add, adv_s0, add_zero]; exact B.base _ (by omega)
    · rw [show B.g + 1 + ((0 : ℕ) : ℤ) = B.g + 1 by push_cast; ring]; exact U.ray0
  | i + 1, h => fun r => by
    have e : t.Γ.p (Z + (i + 1 + 1)) + u (B.g + 4) = t.Γ.p (Z + (i + 1)) := by
      rw [show Z + (i + 1 + 1) = Z + (i + 1) + 1 by omega, t.Γ.step _ (by omega), U.D1 (i + 1) (by omega) (by omega)]; exact u_opp (by omega)
    have q := r.step (B.g + 4)
    rw [e] at q
    obtain ⟨s1, s2⟩ := U.strip_new (i := i) (by omega)
    exact new_not U i (by omega) (q (U.new (i + 1) (by omega) (by omega)) s1 s2)

/-- nor the end of the overshoot of the way out -/
theorem tip_not (U : Up B t f z c Z) : ¬ B.Right (t.Γ.p (Z + 1) + u (B.g + 2)) := fun r => by
  have zn := U.Zn
  have q := r.step (B.g + 5)
  rw [u_opp (by omega)] at q
  obtain ⟨s1, s2⟩ := U.strip_new (i := 0) (by omega)
  exact U.new_not 0 (by omega) (q (U.new 1 le_rfl (by omega)) s1 s2)

/-- the path of `t` behind its base path has no node right of the old one -/
theorem off_late (U : Up B t f z c Z) {v : ℤ × ℤ} (r : B.Right v) {j : ℕ} (j1 : t.a ≤ j) (hj : j ≤ t.n) : t.Γ.p j ≠ v := by
  have a := U.af; have b := U.fz; have zn := U.zn; have hZ := U.hZ
  rcases Nat.lt_or_ge Z j with q | q
  · obtain ⟨i, rfl⟩ : ∃ i, j = Z + (i + 1) := ⟨j - Z - 1, by omega⟩
    intro e; exact U.new_not i hj (by rw [e]; exact r)
  · obtain ⟨i, rfl⟩ : ∃ i, j = t.a + i := ⟨j - t.a, by omega⟩
    rw [U.p i (by omega)]; exact r.off (by omega)

/-- the old front is off the late part of `t`, if the front went back -/
theorem off_front (U : Up B t f z c Z) (o1 : B.o = f + 1) {j : ℕ} (j1 : t.a ≤ j) (hj : j ≤ t.n) : t.Γ.p j ≠ B.Γ.p B.o := by
  have a := U.af; have b := U.fz; have zn := U.zn; have hZ := U.hZ
  have zf : z = f := by by_contra h; have := U.fzo (by omega); omega
  rcases Nat.lt_or_ge Z j with q | q
  · obtain ⟨i, rfl⟩ : ∃ i, j = Z + (i + 1) := ⟨j - Z - 1, by omega⟩
    exact (U.new (i + 1) (by omega) hj B.o (by omega)).symm
  · obtain ⟨i, rfl⟩ : ∃ i, j = t.a + i := ⟨j - t.a, by omega⟩
    rw [U.p i (by omega)]; exact B.Γ.simple _ _ (by omega) (by omega)

/-- **if the front went back by one node, the old front is right of the new path** -/
theorem front_right (U : Up B t f z c Z) (o1 : B.o = f + 1) (off : ∀ j, j < t.a → t.Γ.p j ≠ B.Γ.p B.o) (strip : advance t.g (t.Γ.p 0) ≤ advance t.g (B.Γ.p B.o) ∧ advance t.g (B.Γ.p B.o) ≤ advance t.g (t.Γ.p t.n)) : t.Right (B.Γ.p B.o) := by
  have a := U.af; have b := U.fz; have zn := U.zn; have hZ := U.hZ; have Zn := U.Zn; have tO := U.o; have lo := U.lo; have up := U.up
  have zf : z = f := by by_contra h; have := U.fzo (by omega); omega
  have e : B.Γ.p B.o = t.Γ.p Z + u B.g := by rw [U.pz, o1, ← zf, B.Γ.step z (by omega), U.zg z le_rfl (by omega)]
  have d : t.Γ.D (Z - 1) = B.Γ.D (z - 1) := by
    rw [show Z - 1 = t.a + (z - B.a - 1) by omega, U.D _ (by omega), show B.a + (z - B.a - 1) = z - 1 by omega]
  refine ⟨Z, by omega, by omega, ?_⟩
  rw [e] at strip ⊢
  refine OnRight.start t.base t.target' (by omega) (by omega) (by rw [d]; omega) (by rw [U.D0]; omega) (fun j hj => ?_) strip.1 strip.2
  rw [← e]
  rcases Nat.lt_or_ge j t.a with q | q
  · exact off j q
  · exact U.off_front o1 q hj

/-- **the first node of a way** -/
theorem start (U : Up B t f z c Z) {y : ℕ} {e : ℤ} (y1 : B.a ≤ y) (y2 : y ≤ B.o) (t1 : -2 ≤ e - B.Γ.D (y - 1)) (t2 : e - B.Γ.D (y - 1) ≤ 2) (ta : y = B.a → -2 ≤ e - t.Γ.D (t.a - 1) ∧ e - t.Γ.D (t.a - 1) ≤ 2) (ri : e < B.Γ.D y)
    (off : ∀ j, j ≤ t.n → t.Γ.p j ≠ B.Γ.p y + u e) (strip : advance t.g (t.Γ.p 0) ≤ advance t.g (B.Γ.p y + u e) ∧ advance t.g (B.Γ.p y + u e) ≤ advance t.g (t.Γ.p t.n)) (fr : B.o = f + 1 → t.Right (B.Γ.p B.o)) : t.Right (B.Γ.p y + u e) := by
  have a := U.af; have b := U.fz; have zn := U.zn; have hZ := U.hZ; have Zn := U.Zn; have tO := U.o; have a1 := t.a_pos; have oo := U.oo
  rcases Nat.lt_or_ge f y with q | q
  · obtain rfl : y = B.o := by omega
    exact (fr (by omega)).step e off strip.2 strip.1
  have py : t.Γ.p (t.a + (y - B.a)) = B.Γ.p y := by rw [U.p _ (by omega), show B.a + (y - B.a) = y by omega]
  refine ⟨t.a + (y - B.a), by omega, by omega, ?_⟩
  rw [← py] at off strip ⊢
  refine OnRight.start t.base t.target' (by omega) (by omega) ?_ ?_ off strip.1 strip.2
  · rcases Nat.eq_or_lt_of_le y1 with h | h
    · rw [show t.a + (y - B.a) - 1 = t.a - 1 by omega]; exact ta h.symm
    · rw [show t.a + (y - B.a) - 1 = t.a + (y - 1 - B.a) by omega, U.D _ (by omega), show B.a + (y - 1 - B.a) = y - 1 by omega]; exact ⟨t1, t2⟩
  · rcases Nat.lt_or_ge y z with h | h
    · rw [U.D _ (by omega), show B.a + (y - B.a) = y by omega]; exact ri
    · rw [show t.a + (y - B.a) = Z by omega, U.D0]
      rw [U.zg y h (by omega)] at ri; omega

/-- **the right side grows** (raises to 2, 3, 5): the nodes of the new base path are nodes of the old one or lie behind it -/
theorem grow (U : Up B t f z c Z) {N : ℤ} (strip : ∀ v, Bd N v → advance t.g (t.Γ.p 0) ≤ advance t.g v ∧ advance t.g v ≤ advance t.g (t.Γ.p t.n)) (bo : Bd N (B.Γ.p B.o))
    (base : ∀ i, i < t.a → (∃ i', i' < B.a ∧ t.Γ.p i = B.Γ.p i') ∨ advance B.g (t.Γ.p i) < advance B.g (B.Γ.p 0)) (Da : t.Γ.D (t.a - 1) = B.Γ.D (B.a - 1)) {v : ℤ × ℤ} (h : B.RightN N v) : t.Right v := by
  have a := U.af; have on := B.o_lt; have fo := U.fo
  have off : ∀ v, B.Right v → ∀ j, j ≤ t.n → t.Γ.p j ≠ v := fun v r j hj => by
    rcases Nat.lt_or_ge j t.a with q | q
    · rcases base j q with ⟨i', i1, e⟩ | e
      · rw [e]; exact r.off (by omega)
      · intro e'; rw [e'] at e; have := r.low; omega
    · exact U.off_late r q hj
  have fr : B.o = f + 1 → t.Right (B.Γ.p B.o) := fun o1 => U.front_right o1 (fun j hj => by
    rcases base j hj with ⟨i', i1, e⟩ | e
    · rw [e]; exact B.Γ.simple _ _ (by omega) (by omega)
    · intro e'; rw [e'] at e; have := B.base B.o on.le; omega) (strip _ bo)
  rcases Board.carry (B := B) (t := t) (N := N) ∅ (fun y e y1 y2 t1 t2 ri bd r => Or.inr (U.start y1 y2 t1 t2 (fun h => by rw [Da, ← h]; exact ⟨t1, t2⟩) ri (off _ r) (strip _ bd) fr)) (fun v e hv => absurd hv (Set.notMem_empty v)) (fun v r _ => off v r) (fun v _ _ b => strip v b) h with q | q
  · exact absurd q (Set.notMem_empty v)
  · exact q

/-- the old front is right of the new path, if the front went back (raises to 2, 3, 5) -/
theorem grow_front (U : Up B t f z c Z) {N : ℤ} (strip : ∀ v, Bd N v → advance t.g (t.Γ.p 0) ≤ advance t.g v ∧ advance t.g v ≤ advance t.g (t.Γ.p t.n)) (bo : Bd N (B.Γ.p B.o))
    (base : ∀ i, i < t.a → (∃ i', i' < B.a ∧ t.Γ.p i = B.Γ.p i') ∨ advance B.g (t.Γ.p i) < advance B.g (B.Γ.p 0)) : B.o = f + 1 → t.Right (B.Γ.p B.o) := fun o1 => by
  have a := U.af; have on := B.o_lt
  refine U.front_right o1 (fun j hj => ?_) (strip _ bo)
  rcases base j hj with ⟨i', i1, e⟩ | e
  · rw [e]; exact B.Γ.simple _ _ (by omega) (by omega)
  · intro e'; rw [e'] at e; have := B.base B.o on.le; omega

/-- the corner at the new front, in the old board -/
theorem front_corner (U : Up B t f z c Z) {j : ℕ} (e : z = j + 1) (jf : j < f) : (B.Γ.D j = B.g + 1 ∧ B.Γ.D (j + 1) ≠ B.Γ.D j) ∨ (B.Γ.D j = B.g ∧ B.o = j + 2 ∧ B.Γ.p (j + 1) + u (B.Γ.D j) = B.Γ.p (j + 2)) := by
  have fz := U.fz; have zn := U.zn; have oo := U.oo; have fo := U.fo; have lo := U.lo; have up := U.up
  have gz := U.zg z le_rfl (by omega)
  subst e
  rw [Nat.add_sub_cancel] at lo up
  by_cases h : B.Γ.D j = B.g + 1
  · exact Or.inl ⟨h, by rw [gz, h]; omega⟩
  · have d : B.Γ.D j = B.g := by omega
    have o1 : B.o ≠ j + 1 := fun o1 => by have := U.atF o1; rw [Nat.add_sub_cancel] at this; omega
    exact Or.inr ⟨d, by omega, by rw [d, ← gz]; exact (B.Γ.step (j + 1) (by omega)).symm⟩

/-- **no end is new** -/
theorem ends (U : Up B t f z c Z) {v : ℤ × ℤ} (h : (∃ k, t.a < k ∧ k ≤ t.o ∧ v = t.Γ.p k) ∨ ∃ k, t.a ≤ k ∧ k < t.o ∧ t.Γ.D (k + 1) ≠ t.Γ.D k ∧ v = t.Γ.fin k) : (∃ k, B.a < k ∧ k ≤ B.o ∧ v = B.Γ.p k) ∨ ∃ k, B.a ≤ k ∧ k < B.o ∧ B.Γ.D (k + 1) ≠ B.Γ.D k ∧ v = B.Γ.fin k := by
  have af := U.af; have fz := U.fz; have tO := U.o; have oo := U.oo; have fo := U.fo
  rcases h with ⟨k, k1, k2, rfl⟩ | ⟨k, k1, k2, ne, rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = t.a + j := ⟨k - t.a, by omega⟩
    exact Or.inl ⟨B.a + j, by omega, by omega, U.p j (by omega)⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = t.a + j := ⟨k - t.a, by omega⟩
    have e : t.Γ.fin (t.a + j) = B.Γ.fin (B.a + j) := by
      change t.Γ.p (t.a + (j + 1)) + u (t.Γ.D (t.a + j)) = B.Γ.p (B.a + (j + 1)) + u (B.Γ.D (B.a + j))
      rw [U.p (j + 1) (by omega), U.D j (by omega)]
    rw [e]
    rcases Nat.lt_or_ge (j + 1) (z - B.a) with q | q
    · rw [show t.a + j + 1 = t.a + (j + 1) by omega, U.D (j + 1) q, U.D j (by omega)] at ne
      exact Or.inr ⟨B.a + j, by omega, by omega, ne, rfl⟩
    · rcases U.front_corner (j := B.a + j) (by omega) (by omega) with ⟨-, h⟩ | ⟨-, h1, h2⟩
      · exact Or.inr ⟨B.a + j, by omega, by omega, h, rfl⟩
      · exact Or.inl ⟨B.a + j + 2, by omega, by omega, h2⟩

/-- **no edge of chain or older lines is new** -/
theorem edges (U : Up B t f z c Z) {v v' : ℤ × ℤ} (h : ∃ k, t.a ≤ k ∧ k < t.o ∧ (v = t.Γ.p k ∧ v' = t.Γ.p (k + 1) ∨ t.Γ.D (k + 1) ≠ t.Γ.D k ∧ v = t.Γ.p (k + 1) ∧ v' = t.Γ.fin k)) :
    ∃ k, B.a ≤ k ∧ k < B.o ∧ (v = B.Γ.p k ∧ v' = B.Γ.p (k + 1) ∨ B.Γ.D (k + 1) ≠ B.Γ.D k ∧ v = B.Γ.p (k + 1) ∧ v' = B.Γ.fin k) := by
  have af := U.af; have fz := U.fz; have tO := U.o; have oo := U.oo; have fo := U.fo
  obtain ⟨k, k1, k2, h⟩ := h
  obtain ⟨j, rfl⟩ : ∃ j, k = t.a + j := ⟨k - t.a, by omega⟩
  have p1 : t.Γ.p (t.a + j + 1) = B.Γ.p (B.a + j + 1) := U.p (j + 1) (by omega)
  have e : t.Γ.fin (t.a + j) = B.Γ.fin (B.a + j) := by
    change t.Γ.p (t.a + j + 1) + u (t.Γ.D (t.a + j)) = B.Γ.p (B.a + j + 1) + u (B.Γ.D (B.a + j))
    rw [p1, U.D j (by omega)]
  rw [p1, e, U.p j (by omega)] at h
  rcases h with h | ⟨ne, h1, h2⟩
  · exact ⟨B.a + j, by omega, by omega, Or.inl h⟩
  rcases Nat.lt_or_ge (j + 1) (z - B.a) with q | q
  · rw [show t.a + j + 1 = t.a + (j + 1) by omega, U.D (j + 1) q, U.D j (by omega)] at ne
    exact ⟨B.a + j, by omega, by omega, Or.inr ⟨ne, h1, h2⟩⟩
  · rcases U.front_corner (j := B.a + j) (by omega) (by omega) with ⟨-, h⟩ | ⟨-, q1, q2⟩
    · exact ⟨B.a + j, by omega, by omega, Or.inr ⟨h, h1, h2⟩⟩
    · exact ⟨B.a + j + 1, by omega, by omega, Or.inl ⟨h1, h2.trans q2⟩⟩

/-- **`GeoQ` for a raise to 1, 2, 3, 5** -/
theorem geo (U : Up B t f z c Z) {Ω : Set (ℤ × ℤ)} (gr : ∀ X ∈ Ω, B.Right X → t.Right X) (fr : B.o = f + 1 → t.Right (B.Γ.p B.o)) : GeoQ Ω B t := by
  have af := U.af; have fz := U.fz; have zn := U.zn; have hZ := U.hZ; have Zn := U.Zn; have tO := U.o; have oo := U.oo; have fo := U.fo; have lo := U.lo; have up := U.up; have a1 := t.a_pos; have on := B.o_lt
  have P : ∀ k, B.a ≤ k → k ≤ z → t.Γ.p (t.a + (k - B.a)) = B.Γ.p k := fun k k1 k2 => by rw [U.p _ (by omega), show B.a + (k - B.a) = k by omega]
  have Q : ∀ k, B.a ≤ k → k < z → t.Γ.D (t.a + (k - B.a)) = B.Γ.D k := fun k k1 k2 => by rw [U.D _ (by omega), show B.a + (k - B.a) = k by omega]
  have DZ : t.Γ.D (t.a + (z - B.a)) = B.g + 1 + c := by rw [← hZ]; exact U.D0
  have gz := U.zg z le_rfl (by omega)
  have back : B.o = f + 1 → z = f := fun h => by by_contra q; have := U.fzo (by omega); omega
  have inj : ∀ i j, i ≤ B.n → j ≤ B.n → B.Γ.p i = B.Γ.p j → i = j := fun i j hi hj e => by
    rcases lt_trichotomy i j with q | q | q
    exacts [absurd e (B.Γ.simple i j q hj), q, absurd e.symm (B.Γ.simple j i q hi)]
  have sideZ : z = f → t.OnSide (B.Γ.p z) := fun h => by
    refine Or.inr ⟨t.o, t.a_le, by rw [tO, ← h]; exact (P z (by omega) le_rfl).symm, Or.inr ⟨rfl, ?_⟩⟩
    rw [show t.o - 1 = t.a + (z - 1 - B.a) by omega, Q (z - 1) (by omega) (by omega), tO, ← h, DZ]
    rcases U.wc with ⟨e, -, d⟩ | ⟨e, d⟩
    · rw [d, e]; push_cast; omega
    · rw [d h.symm]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- chain
    rintro s ⟨k, k1, k2, h⟩
    obtain ⟨j, j1, rfl⟩ : ∃ j, B.a ≤ j ∧ k = t.a + (j - B.a) := ⟨B.a + (k - t.a), by omega, by omega⟩
    have jf : j < f := by omega
    rw [show t.a + (j - B.a) + 1 = t.a + (j + 1 - B.a) by omega, P j j1 (by omega), Q j j1 (by omega), P (j + 1) (by omega) (by omega)] at h
    rcases h with h | ⟨ne, h⟩
    · exact ⟨j, j1, by omega, Or.inl h⟩
    rcases Nat.lt_or_ge (j + 1) z with q | q
    · rw [Q (j + 1) (by omega) q] at ne; exact ⟨j, j1, by omega, Or.inr ⟨ne, h⟩⟩
    obtain rfl : z = j + 1 := by omega
    rw [Nat.add_sub_cancel] at lo up
    rcases U.wc with ⟨e, -, d⟩ | ⟨e, d⟩
    · rw [Nat.add_sub_cancel] at d
      exact ⟨j, j1, by omega, Or.inr ⟨by rw [gz, d]; omega, h⟩⟩
    · have d := d (by omega)
      have o1 : B.o ≠ j + 1 := fun o1 => by have := U.atF o1; omega
      rw [Nat.add_sub_cancel] at d
      rw [d] at h
      exact ⟨j + 1, by omega, by omega, Or.inl (by rw [gz]; exact h)⟩
  · -- only
    rintro X d d6 o1 o2 s hf (⟨k, k1, k2, h⟩ | ⟨Y, e, e6, hY, onS, rt⟩)
    · rcases Nat.lt_or_ge k f with kf | kf
      · refine Or.inl ⟨t.a + (k - B.a), by omega, by omega, ?_⟩
        rw [show t.a + (k - B.a) + 1 = t.a + (k + 1 - B.a) by omega, P k k1 (by omega), Q k k1 (by omega), P (k + 1) (by omega) (by omega)]
        refine h.imp id fun ⟨ne, h⟩ => ⟨?_, h⟩
        rcases Nat.lt_or_ge (k + 1) z with q | q
        · rw [Q (k + 1) (by omega) q]; exact ne
        · obtain rfl : z = k + 1 := by omega
          rw [DZ]
          rw [gz] at ne
          rw [Nat.add_sub_cancel] at lo up
          rcases U.wc with ⟨e, -, d⟩ | ⟨e, d⟩
          · rw [Nat.add_sub_cancel] at d; rw [d, e]; push_cast; omega
          · have d := d (by omega); rw [Nat.add_sub_cancel] at d; exact absurd d.symm ne
      · have o1' : B.o = f + 1 := by omega
        have zf := back o1'
        obtain rfl : k = z := by omega
        rcases h with h | ⟨ne, -⟩
        swap
        · exact absurd ((U.zg _ (by omega) (by omega)).trans gz.symm) ne
        rcases U.wc with ⟨e, -, d⟩ | ⟨e, d⟩
        · refine Or.inr ⟨B.Γ.p k, _, dir6_lt _, h, sideZ zf, ?_⟩
          rw [← u_dir6, ← B.Γ.step k (by omega), show k + 1 = B.o by omega]; exact fr o1'
        · have d := d zf.symm
          refine Or.inl ⟨t.a + (k - 1 - B.a), by omega, by omega, Or.inr ?_⟩
          rw [show t.a + (k - 1 - B.a) + 1 = t.a + (k - B.a) by omega, DZ, Q (k - 1) (by omega) (by omega), P k (by omega) le_rfl, d]
          rw [gz] at h
          exact ⟨by omega, h⟩
    · have M : Y ∈ Ω ∧ Y + Win.U e ∈ Ω := by
        rcases fine_ends d6 e6 hf hY with ⟨a, b⟩ | ⟨a, b⟩
        · rw [← b, ← a]; exact ⟨o1, o2⟩
        · rw [← b] at a ⊢; rw [← a]; exact ⟨o2, o1⟩
      refine Or.inr ⟨Y, e, e6, hY, ?_, gr _ M.2 rt⟩
      rcases onS with r | ⟨k, k1, rfl, q⟩
      · exact Or.inl (gr _ M.1 r)
      rcases Nat.lt_or_ge k f with kf | kf
      · exact Or.inr ⟨t.a + (k - B.a), by omega, (P k k1 (by omega)).symm, Or.inl (by omega)⟩
      rcases q with q | ⟨rfl, q⟩
      · have o1' : B.o = f + 1 := by omega
        have zf := back o1'
        obtain rfl : k = z := by omega
        exact sideZ zf
      · rcases Nat.lt_or_ge f z with h | h
        · have of := U.fzo h
          refine Or.inr ⟨t.o, t.a_le, by rw [tO, ← of]; exact (P B.o (by omega) (by omega)).symm, Or.inr ⟨rfl, ?_⟩⟩
          rw [show t.o - 1 = t.a + (B.o - 1 - B.a) by omega, Q (B.o - 1) (by omega) (by omega), tO, ← of, Q B.o (by omega) (by omega)]; exact q
        · exfalso
          rw [U.zg B.o (by omega) on] at q
          rcases Nat.lt_or_ge f B.o with h' | h'
          · rw [U.zg (B.o - 1) (by omega) (by omega)] at q; omega
          · rw [show B.o - 1 = z - 1 by omega] at q; omega
  · -- start
    intro e
    rcases Nat.lt_or_ge f z with h | h
    · have of := U.fzo h
      rw [show t.o - 1 = t.a + (B.o - 1 - B.a) by omega, Q (B.o - 1) (by omega) (by omega), tO, ← of, Q B.o (by omega) (by omega)] at e
      refine ⟨by rw [tO, ← of]; exact P B.o (by omega) (by omega), by rw [tO, ← of]; exact Q B.o (by omega) (by omega), ?_⟩
      rw [show t.o - 1 = t.a + (B.o - 1 - B.a) by omega]; exact Q (B.o - 1) (by omega) (by omega)
    · exfalso
      obtain rfl : z = f := by omega
      rw [show t.o - 1 = t.a + (z - 1 - B.a) by omega, Q (z - 1) (by omega) (by omega), tO, DZ] at e
      rcases U.wc with ⟨e1, -, d⟩ | ⟨e1, d⟩
      · rw [d, e1] at e; push_cast at e; omega
      · rw [d rfl, e1] at e; push_cast at e; omega
  · -- new
    rintro X d ⟨k, k1, k2, hd, pos⟩ - -
    have s1 := t.Γ.step k k2
    rcases Nat.lt_or_ge k Z with q | q
    · obtain ⟨i, i1, rfl⟩ : ∃ i, B.a ≤ i ∧ k = t.a + (i - B.a) := ⟨B.a + (k - t.a), by have := t.a_le; omega, by have := t.a_le; omega⟩
      have iz : i < z := by omega
      have of := U.fzo (by omega)
      have io : B.o ≤ i := by omega
      have sB := B.Γ.step i (by omega)
      rw [show t.a + (i - B.a) + 1 = t.a + (i + 1 - B.a) by omega, P i i1 iz.le, Q i i1 iz, P (i + 1) (by omega) (by omega)] at pos
      rw [Q i i1 iz] at hd
      rcases pos with rfl | ⟨k3, ne, rfl⟩
      · have e1 : B.Γ.p i + Win.U d = B.Γ.p (i + 1) := by rw [hd, ← u_dir6, ← sB]
        refine ⟨fun r => r.off (by omega) rfl, by rw [e1]; exact fun r => r.off (by omega) rfl, fun ce => ?_⟩
        obtain ⟨k', c1, c2, ⟨p1, -⟩ | ⟨p1, p2⟩⟩ := ce.endsR
        · have := inj _ _ (by omega) (by omega) p1; omega
        · have := inj _ _ (by omega) (by omega) p1
          rw [e1] at p2
          have := inj _ _ (by omega) (by omega) p2; omega
      · rcases Nat.lt_or_ge (i + 1) z with h | h
        · rw [Q (i + 1) (by omega) h] at ne
          refine ⟨fun r => r.off (by omega) rfl, ?_, fun ce => ?_⟩
          · rw [hd, ← u_dir6]
            have := B.right i io (by omega)
            exact B.left_fan io (by omega) (by rcases this with q | q <;> omega) (by omega)
          · obtain ⟨k', c1, c2, ⟨p1, -⟩ | ⟨p1, -⟩⟩ := ce.endsR <;>
            · have := inj _ _ (by omega) (by omega) p1; omega
        · exfalso
          obtain rfl : z = i + 1 := by omega
          have d := U.corner (by omega)
          rw [Nat.add_sub_cancel] at d
          rcases U.wc with ⟨-, e2, -⟩ | ⟨e2, -⟩
          · omega
          · rw [DZ, d, e2] at ne; exact ne (by push_cast; ring)
    · obtain ⟨i, rfl⟩ : ∃ i, k = Z + i := ⟨k - Z, by omega⟩
      have nr : ¬ B.Right (t.Γ.p (Z + i)) := by
        rcases Nat.eq_zero_or_pos i with rfl | h
        · rw [Nat.add_zero, U.pz]; exact fun r => r.off (by omega) rfl
        · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          exact U.new_not i' (by omega)
      rcases pos with rfl | ⟨k3, ne, rfl⟩
      · have e1 : t.Γ.p (Z + i) + Win.U d = t.Γ.p (Z + (i + 1)) := by rw [hd, ← u_dir6, ← s1]; rfl
        refine ⟨nr, by rw [e1]; exact U.new_not i (by omega), fun ce => ?_⟩
        obtain ⟨k', c1, c2, ⟨-, p1⟩ | ⟨-, p1⟩⟩ := ce.endsR <;>
        · rw [e1] at p1; exact U.new (i + 1) (by omega) (by omega) _ (by omega) p1.symm
      · rcases Nat.eq_zero_or_pos i with rfl | h
        · have D1' := U.D1 1 le_rfl (by omega)
          simp only [Nat.add_zero] at hd ne k3 ⊢
          rw [D1', U.D0] at ne
          have c1 : c = 1 := by rcases U.wc with ⟨e, -⟩ | ⟨e, -⟩ <;> [exact e; exact absurd (by rw [e]; push_cast; ring) ne]
          refine ⟨U.new_not 0 (by omega), ?_, fun ce => ?_⟩
          · rw [hd, ← u_dir6, U.D0, c1, show B.g + 1 + ((1 : ℕ) : ℤ) = B.g + 2 by push_cast; ring]; exact U.tip_not
          · obtain ⟨k', c1, c2, ⟨p1, -⟩ | ⟨p1, -⟩⟩ := ce.endsR <;>
            · exact U.new 1 le_rfl (by omega) _ (by omega) p1.symm
        · exact absurd ((U.D1 (i + 1) (by omega) (by omega)).trans (U.D1 i h (by omega)).symm) ne
  · -- other
    intro X d d6 o1 o2
    refine fun h => h.elim (fun r => Or.inl (gr X o1 r)) fun h => h.elim (fun r => Or.inr (Or.inl (gr _ o2 r))) fun ce => ?_
    obtain ⟨k, k1, k2, h⟩ := ce
    rcases Nat.lt_or_ge k f with kf | kf
    · refine Or.inr (Or.inr ⟨t.a + (k - B.a), by omega, by omega, ?_⟩)
      rw [show t.a + (k - B.a) + 1 = t.a + (k + 1 - B.a) by omega, P k k1 (by omega), Q k k1 (by omega), P (k + 1) (by omega) (by omega)]; exact h
    · have o1' : B.o = f + 1 := by omega
      have zf := back o1'
      obtain rfl : k = z := by omega
      rcases h with ⟨rfl, hd⟩ | ⟨rfl, -⟩
      · refine Or.inr (Or.inl ?_)
        rw [hd, ← u_dir6, ← B.Γ.step k (by omega), show k + 1 = B.o by omega]; exact fr o1'
      · refine Or.inl ?_
        rw [show k + 1 = B.o by omega]; exact fr o1'

end Up

end KagomeFront

#print axioms KagomeFront.Up.new_not
#print axioms KagomeFront.Up.grow
#print axioms KagomeFront.Up.geo
