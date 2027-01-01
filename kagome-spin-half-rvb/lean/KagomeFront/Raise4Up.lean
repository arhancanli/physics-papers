/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RaiseUp

/-! # The two boards of the raise 3 to 4

`Up4 B t q₀ f z c Z`: as `Up` (the text is made from it by replacement), but the new chain begins at a later node `p_(q₀)` of the old one, `B.a < q₀`: the LAST node on the column `x = 0`.  `geo`: the five clauses of `GeoQ`; new there are the erased nodes `p_k`, `B.a ≤ k < q₀`.
On the region (`x ≤ -1`) they have to lie right of the new board (`er`), and the ends of their older lines too (`ef`); then an erased edge is given up (`Given`).  This is proved in Raise4Col.lean.  The sentence "the chain enters x < 0 only once" is false and is not used. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

structure Up4 (B t : Board) (q₀ f z c Z : ℕ) : Prop where
  g : t.g = B.g + 1
  ab : B.a < q₀
  deep : ∀ i, B.a ≤ i → i ≤ B.n → advance B.g (B.Γ.p 0) + 1 ≤ advance B.g (B.Γ.p i)
  af : q₀ < f
  fo : f ≤ B.o
  oo : B.o ≤ f + 1
  fz : f ≤ z
  zn : z + 3 ≤ B.n
  fzo : f < z → B.o = f
  o : t.o = t.a + (f - q₀)
  hZ : Z = t.a + (z - q₀)
  Zn : Z + 2 ≤ t.n
  p : ∀ j, j ≤ z - q₀ → t.Γ.p (t.a + j) = B.Γ.p (q₀ + j)
  D : ∀ j, j < z - q₀ → t.Γ.D (t.a + j) = B.Γ.D (q₀ + j)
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

namespace Up4
variable {B t : Board} {q₀ f z c Z : ℕ}

theorem pz (U : Up4 B t q₀ f z c Z) : t.Γ.p Z = B.Γ.p z := by
  have a := U.af; have ab := U.ab; have b := U.fz
  rw [U.hZ, U.p _ le_rfl, show q₀ + (z - q₀) = z by omega]

theorem ray0 (U : Up4 B t q₀ f z c Z) : ¬ B.Right (B.Γ.p z + u (B.g + 1)) := by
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

theorem p1 (U : Up4 B t q₀ f z c Z) : t.Γ.p (Z + 1) = B.Γ.p z + u (B.g + 1 + c) := by
  have := U.Zn
  rw [t.Γ.step Z (by omega), U.pz, U.D0]

theorem adv_new (U : Up4 B t q₀ f z c Z) : ∀ i, Z + (i + 1) ≤ t.n → advance B.g (t.Γ.p (Z + (i + 1))) = advance B.g (B.Γ.p z) - c
  | 0, _ => by
    rw [Nat.zero_add, U.p1, advance_add]
    rcases U.wc with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · rw [show B.g + 1 + ((1 : ℕ) : ℤ) = B.g + 2 by push_cast; ring, adv_s2]; push_cast; ring
    · rw [show B.g + 1 + ((0 : ℕ) : ℤ) = B.g + 1 by push_cast; ring, adv_s0]; push_cast; ring
  | i + 1, h => by
    rw [show Z + (i + 1 + 1) = Z + (i + 1) + 1 by omega, t.Γ.step _ (by omega), U.D1 (i + 1) (by omega) (by omega), advance_add, adv_s0, add_zero]
    exact adv_new U i (by omega)

theorem strip_new (U : Up4 B t q₀ f z c Z) {i : ℕ} (hi : Z + (i + 1) ≤ t.n) : advance B.g (t.Γ.p (Z + (i + 1))) ≤ advance B.g (B.Γ.p B.n) ∧ advance B.g (B.Γ.p 0) ≤ advance B.g (t.Γ.p (Z + (i + 1))) := by
  rw [U.adv_new i hi]
  have a := U.af; have ab := U.ab; have b := U.fz; have zn := U.zn
  have h1 := U.deep z (by omega) (by omega)
  have h2 := B.target' z (by omega)
  have c1 : (c : ℤ) ≤ 1 := by rcases U.wc with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> norm_num
  constructor <;> omega

/-- **no node of the new plan is right of the old path** -/
theorem new_not (U : Up4 B t q₀ f z c Z) : ∀ i, Z + (i + 1) ≤ t.n → ¬ B.Right (t.Γ.p (Z + (i + 1)))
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
theorem tip_not (U : Up4 B t q₀ f z c Z) : ¬ B.Right (t.Γ.p (Z + 1) + u (B.g + 2)) := fun r => by
  have zn := U.Zn
  have q := r.step (B.g + 5)
  rw [u_opp (by omega)] at q
  obtain ⟨s1, s2⟩ := U.strip_new (i := 0) (by omega)
  exact U.new_not 0 (by omega) (q (U.new 1 le_rfl (by omega)) s1 s2)

/-- the path of `t` behind its base path has no node right of the old one -/
theorem off_late (U : Up4 B t q₀ f z c Z) {v : ℤ × ℤ} (r : B.Right v) {j : ℕ} (j1 : t.a ≤ j) (hj : j ≤ t.n) : t.Γ.p j ≠ v := by
  have a := U.af; have ab := U.ab; have b := U.fz; have zn := U.zn; have hZ := U.hZ
  rcases Nat.lt_or_ge Z j with q | q
  · obtain ⟨i, rfl⟩ : ∃ i, j = Z + (i + 1) := ⟨j - Z - 1, by omega⟩
    intro e; exact U.new_not i hj (by rw [e]; exact r)
  · obtain ⟨i, rfl⟩ : ∃ i, j = t.a + i := ⟨j - t.a, by omega⟩
    rw [U.p i (by omega)]; exact r.off (by omega)

/-- the old front is off the late part of `t`, if the front went back -/
theorem off_front (U : Up4 B t q₀ f z c Z) (o1 : B.o = f + 1) {j : ℕ} (j1 : t.a ≤ j) (hj : j ≤ t.n) : t.Γ.p j ≠ B.Γ.p B.o := by
  have a := U.af; have ab := U.ab; have b := U.fz; have zn := U.zn; have hZ := U.hZ
  have zf : z = f := by by_contra h; have := U.fzo (by omega); omega
  rcases Nat.lt_or_ge Z j with q | q
  · obtain ⟨i, rfl⟩ : ∃ i, j = Z + (i + 1) := ⟨j - Z - 1, by omega⟩
    exact (U.new (i + 1) (by omega) hj B.o (by omega)).symm
  · obtain ⟨i, rfl⟩ : ∃ i, j = t.a + i := ⟨j - t.a, by omega⟩
    rw [U.p i (by omega)]; exact B.Γ.simple _ _ (by omega) (by omega)

/-- **if the front went back by one node, the old front is right of the new path** -/
theorem front_right (U : Up4 B t q₀ f z c Z) (o1 : B.o = f + 1) (off : ∀ j, j < t.a → t.Γ.p j ≠ B.Γ.p B.o) (strip : advance t.g (t.Γ.p 0) ≤ advance t.g (B.Γ.p B.o) ∧ advance t.g (B.Γ.p B.o) ≤ advance t.g (t.Γ.p t.n)) : t.Right (B.Γ.p B.o) := by
  have a := U.af; have ab := U.ab; have b := U.fz; have zn := U.zn; have hZ := U.hZ; have Zn := U.Zn; have tO := U.o; have lo := U.lo; have up := U.up
  have zf : z = f := by by_contra h; have := U.fzo (by omega); omega
  have e : B.Γ.p B.o = t.Γ.p Z + u B.g := by rw [U.pz, o1, ← zf, B.Γ.step z (by omega), U.zg z le_rfl (by omega)]
  have d : t.Γ.D (Z - 1) = B.Γ.D (z - 1) := by
    rw [show Z - 1 = t.a + (z - q₀ - 1) by omega, U.D _ (by omega), show q₀ + (z - q₀ - 1) = z - 1 by omega]
  refine ⟨Z, by omega, by omega, ?_⟩
  rw [e] at strip ⊢
  refine OnRight.start t.base t.target' (by omega) (by omega) (by rw [d]; omega) (by rw [U.D0]; omega) (fun j hj => ?_) strip.1 strip.2
  rw [← e]
  rcases Nat.lt_or_ge j t.a with q | q
  · exact off j q
  · exact U.off_front o1 q hj

/-- **the first node of a way** -/
theorem start (U : Up4 B t q₀ f z c Z) {y : ℕ} {e : ℤ} (y1 : q₀ ≤ y) (y2 : y ≤ B.o) (t1 : -2 ≤ e - B.Γ.D (y - 1)) (t2 : e - B.Γ.D (y - 1) ≤ 2) (ta : y = q₀ → -2 ≤ e - t.Γ.D (t.a - 1) ∧ e - t.Γ.D (t.a - 1) ≤ 2) (ri : e < B.Γ.D y)
    (off : ∀ j, j ≤ t.n → t.Γ.p j ≠ B.Γ.p y + u e) (strip : advance t.g (t.Γ.p 0) ≤ advance t.g (B.Γ.p y + u e) ∧ advance t.g (B.Γ.p y + u e) ≤ advance t.g (t.Γ.p t.n)) (fr : B.o = f + 1 → t.Right (B.Γ.p B.o)) : t.Right (B.Γ.p y + u e) := by
  have a := U.af; have ab := U.ab; have b := U.fz; have zn := U.zn; have hZ := U.hZ; have Zn := U.Zn; have tO := U.o; have a1 := t.a_pos; have oo := U.oo
  rcases Nat.lt_or_ge f y with q | q
  · obtain rfl : y = B.o := by omega
    exact (fr (by omega)).step e off strip.2 strip.1
  have py : t.Γ.p (t.a + (y - q₀)) = B.Γ.p y := by rw [U.p _ (by omega), show q₀ + (y - q₀) = y by omega]
  refine ⟨t.a + (y - q₀), by omega, by omega, ?_⟩
  rw [← py] at off strip ⊢
  refine OnRight.start t.base t.target' (by omega) (by omega) ?_ ?_ off strip.1 strip.2
  · rcases Nat.eq_or_lt_of_le y1 with h | h
    · rw [show t.a + (y - q₀) - 1 = t.a - 1 by omega]; exact ta h.symm
    · rw [show t.a + (y - q₀) - 1 = t.a + (y - 1 - q₀) by omega, U.D _ (by omega), show q₀ + (y - 1 - q₀) = y - 1 by omega]; exact ⟨t1, t2⟩
  · rcases Nat.lt_or_ge y z with h | h
    · rw [U.D _ (by omega), show q₀ + (y - q₀) = y by omega]; exact ri
    · rw [show t.a + (y - q₀) = Z by omega, U.D0]
      rw [U.zg y h (by omega)] at ri; omega

/-- the corner at the new front, in the old board -/
theorem front_corner (U : Up4 B t q₀ f z c Z) {j : ℕ} (e : z = j + 1) (jf : j < f) : (B.Γ.D j = B.g + 1 ∧ B.Γ.D (j + 1) ≠ B.Γ.D j) ∨ (B.Γ.D j = B.g ∧ B.o = j + 2 ∧ B.Γ.p (j + 1) + u (B.Γ.D j) = B.Γ.p (j + 2)) := by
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
theorem ends (U : Up4 B t q₀ f z c Z) {v : ℤ × ℤ} (h : (∃ k, t.a < k ∧ k ≤ t.o ∧ v = t.Γ.p k) ∨ ∃ k, t.a ≤ k ∧ k < t.o ∧ t.Γ.D (k + 1) ≠ t.Γ.D k ∧ v = t.Γ.fin k) : (∃ k, q₀ < k ∧ k ≤ B.o ∧ v = B.Γ.p k) ∨ ∃ k, q₀ ≤ k ∧ k < B.o ∧ B.Γ.D (k + 1) ≠ B.Γ.D k ∧ v = B.Γ.fin k := by
  have af := U.af; have ab := U.ab; have fz := U.fz; have tO := U.o; have oo := U.oo; have fo := U.fo
  rcases h with ⟨k, k1, k2, rfl⟩ | ⟨k, k1, k2, ne, rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = t.a + j := ⟨k - t.a, by omega⟩
    exact Or.inl ⟨q₀ + j, by omega, by omega, U.p j (by omega)⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = t.a + j := ⟨k - t.a, by omega⟩
    have e : t.Γ.fin (t.a + j) = B.Γ.fin (q₀ + j) := by
      change t.Γ.p (t.a + (j + 1)) + u (t.Γ.D (t.a + j)) = B.Γ.p (q₀ + (j + 1)) + u (B.Γ.D (q₀ + j))
      rw [U.p (j + 1) (by omega), U.D j (by omega)]
    rw [e]
    rcases Nat.lt_or_ge (j + 1) (z - q₀) with q | q
    · rw [show t.a + j + 1 = t.a + (j + 1) by omega, U.D (j + 1) q, U.D j (by omega)] at ne
      exact Or.inr ⟨q₀ + j, by omega, by omega, ne, rfl⟩
    · rcases U.front_corner (j := q₀ + j) (by omega) (by omega) with ⟨-, h⟩ | ⟨-, h1, h2⟩
      · exact Or.inr ⟨q₀ + j, by omega, by omega, h, rfl⟩
      · exact Or.inl ⟨q₀ + j + 2, by omega, by omega, h2⟩

/-- **no edge of chain or older lines is new** -/
theorem edges (U : Up4 B t q₀ f z c Z) {v v' : ℤ × ℤ} (h : ∃ k, t.a ≤ k ∧ k < t.o ∧ (v = t.Γ.p k ∧ v' = t.Γ.p (k + 1) ∨ t.Γ.D (k + 1) ≠ t.Γ.D k ∧ v = t.Γ.p (k + 1) ∧ v' = t.Γ.fin k)) :
    ∃ k, q₀ ≤ k ∧ k < B.o ∧ (v = B.Γ.p k ∧ v' = B.Γ.p (k + 1) ∨ B.Γ.D (k + 1) ≠ B.Γ.D k ∧ v = B.Γ.p (k + 1) ∧ v' = B.Γ.fin k) := by
  have af := U.af; have ab := U.ab; have fz := U.fz; have tO := U.o; have oo := U.oo; have fo := U.fo
  obtain ⟨k, k1, k2, h⟩ := h
  obtain ⟨j, rfl⟩ : ∃ j, k = t.a + j := ⟨k - t.a, by omega⟩
  have p1 : t.Γ.p (t.a + j + 1) = B.Γ.p (q₀ + j + 1) := U.p (j + 1) (by omega)
  have e : t.Γ.fin (t.a + j) = B.Γ.fin (q₀ + j) := by
    change t.Γ.p (t.a + j + 1) + u (t.Γ.D (t.a + j)) = B.Γ.p (q₀ + j + 1) + u (B.Γ.D (q₀ + j))
    rw [p1, U.D j (by omega)]
  rw [p1, e, U.p j (by omega)] at h
  rcases h with h | ⟨ne, h1, h2⟩
  · exact ⟨q₀ + j, by omega, by omega, Or.inl h⟩
  rcases Nat.lt_or_ge (j + 1) (z - q₀) with q | q
  · rw [show t.a + j + 1 = t.a + (j + 1) by omega, U.D (j + 1) q, U.D j (by omega)] at ne
    exact ⟨q₀ + j, by omega, by omega, Or.inr ⟨ne, h1, h2⟩⟩
  · rcases U.front_corner (j := q₀ + j) (by omega) (by omega) with ⟨-, h⟩ | ⟨-, q1, q2⟩
    · exact ⟨q₀ + j, by omega, by omega, Or.inr ⟨h, h1, h2⟩⟩
    · exact ⟨q₀ + j + 1, by omega, by omega, Or.inl ⟨h1, h2.trans q2⟩⟩

/-- **`GeoQ` for a raise to 1, 2, 3, 5** -/
theorem geo (U : Up4 B t q₀ f z c Z) {Ω : Set (ℤ × ℤ)} (gr : ∀ X ∈ Ω, B.Right X → t.Right X) (fr : B.o = f + 1 → t.Right (B.Γ.p B.o)) (z0 : B.Γ.p q₀ ∉ Ω) (er : ∀ k, B.a ≤ k → k < q₀ → B.Γ.p k ∈ Ω → t.Right (B.Γ.p k))
    (ef : ∀ k, B.a ≤ k → k + 1 < q₀ → B.Γ.D (k + 1) ≠ B.Γ.D k → B.Γ.p (k + 1) ∈ Ω → B.Γ.fin k ∈ Ω → t.Right (B.Γ.fin k)) : GeoQ Ω B t := by
  have nx : ∀ k, k < q₀ → B.Γ.p (k + 1) ∈ Ω → k + 1 < q₀ := fun k h m => by
    rcases Nat.lt_or_ge (k + 1) q₀ with q | q
    · exact q
    · rw [show k + 1 = q₀ by omega] at m; exact absurd m z0
  have af := U.af; have ab := U.ab; have fz := U.fz; have zn := U.zn; have hZ := U.hZ; have Zn := U.Zn; have tO := U.o; have oo := U.oo; have fo := U.fo; have lo := U.lo; have up := U.up; have a1 := t.a_pos; have on := B.o_lt
  have P : ∀ k, q₀ ≤ k → k ≤ z → t.Γ.p (t.a + (k - q₀)) = B.Γ.p k := fun k k1 k2 => by rw [U.p _ (by omega), show q₀ + (k - q₀) = k by omega]
  have Q : ∀ k, q₀ ≤ k → k < z → t.Γ.D (t.a + (k - q₀)) = B.Γ.D k := fun k k1 k2 => by rw [U.D _ (by omega), show q₀ + (k - q₀) = k by omega]
  have DZ : t.Γ.D (t.a + (z - q₀)) = B.g + 1 + c := by rw [← hZ]; exact U.D0
  have gz := U.zg z le_rfl (by omega)
  have back : B.o = f + 1 → z = f := fun h => by by_contra q; have := U.fzo (by omega); omega
  have inj : ∀ i j, i ≤ B.n → j ≤ B.n → B.Γ.p i = B.Γ.p j → i = j := fun i j hi hj e => by
    rcases lt_trichotomy i j with q | q | q
    exacts [absurd e (B.Γ.simple i j q hj), q, absurd e.symm (B.Γ.simple j i q hi)]
  have sideZ : z = f → t.OnSide (B.Γ.p z) := fun h => by
    refine Or.inr ⟨t.o, t.a_le, by rw [tO, ← h]; exact (P z (by omega) le_rfl).symm, Or.inr ⟨rfl, ?_⟩⟩
    rw [show t.o - 1 = t.a + (z - 1 - q₀) by omega, Q (z - 1) (by omega) (by omega), tO, ← h, DZ]
    rcases U.wc with ⟨e, -, d⟩ | ⟨e, d⟩
    · rw [d, e]; push_cast; omega
    · rw [d h.symm]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- chain
    rintro s ⟨k, k1, k2, h⟩
    obtain ⟨j, j1, rfl⟩ : ∃ j, q₀ ≤ j ∧ k = t.a + (j - q₀) := ⟨q₀ + (k - t.a), by omega, by omega⟩
    have jf : j < f := by omega
    rw [show t.a + (j - q₀) + 1 = t.a + (j + 1 - q₀) by omega, P j j1 (by omega), Q j j1 (by omega), P (j + 1) (by omega) (by omega)] at h
    rcases h with h | ⟨ne, h⟩
    · exact ⟨j, by omega, by omega, Or.inl h⟩
    rcases Nat.lt_or_ge (j + 1) z with q | q
    · rw [Q (j + 1) (by omega) q] at ne; exact ⟨j, by omega, by omega, Or.inr ⟨ne, h⟩⟩
    obtain rfl : z = j + 1 := by omega
    rw [Nat.add_sub_cancel] at lo up
    rcases U.wc with ⟨e, -, d⟩ | ⟨e, d⟩
    · rw [Nat.add_sub_cancel] at d
      exact ⟨j, by omega, by omega, Or.inr ⟨by rw [gz, d]; omega, h⟩⟩
    · have d := d (by omega)
      have o1 : B.o ≠ j + 1 := fun o1 => by have := U.atF o1; omega
      rw [Nat.add_sub_cancel] at d
      rw [d] at h
      exact ⟨j + 1, by omega, by omega, Or.inl (by rw [gz]; exact h)⟩
  · -- only
    rintro X d d6 o1 o2 s hf (⟨k, k0, k2, h⟩ | ⟨Y, e, e6, hY, onS, rt⟩)
    · rcases Nat.lt_or_ge k q₀ with ke | k1
      · -- the erased piece: both ends are right of the new board
        refine Or.inr ⟨X, d, d6, hf, ?_⟩
        suffices h2 : t.Right X ∧ t.Right (X + Win.U d) from ⟨Or.inl h2.1, h2.2⟩
        have sk := B.Γ.step k (by omega)
        rcases h with h | ⟨ne, h⟩
        · have e1 : B.Γ.p k + Win.U (dir6 (B.Γ.D k)) = B.Γ.p (k + 1) := by rw [← u_dir6, ← sk]
          have two : B.Γ.p k ∈ Ω → B.Γ.p (k + 1) ∈ Ω → t.Right (B.Γ.p k) ∧ t.Right (B.Γ.p (k + 1)) := fun a b => ⟨er k k0 ke a, er (k + 1) (by omega) (nx k ke b) b⟩
          rcases fine_ends d6 (dir6_lt _) hf h with ⟨a, b⟩ | ⟨a, b⟩
          · rw [e1] at b; rw [b] at o2 ⊢; rw [a] at o1 ⊢; exact two o1 o2
          · rw [e1] at a; rw [b] at o2 ⊢; rw [a] at o1 ⊢; exact (two o2 o1).symm
        · have e1 : B.Γ.p (k + 1) + Win.U (dir6 (B.Γ.D k)) = B.Γ.fin k := by rw [← u_dir6]; rfl
          have two : B.Γ.p (k + 1) ∈ Ω → B.Γ.fin k ∈ Ω → t.Right (B.Γ.p (k + 1)) ∧ t.Right (B.Γ.fin k) := fun a b => ⟨er (k + 1) (by omega) (nx k ke a) a, ef k k0 (nx k ke a) ne a b⟩
          rcases fine_ends d6 (dir6_lt _) hf h with ⟨a, b⟩ | ⟨a, b⟩
          · rw [e1] at b; rw [b] at o2 ⊢; rw [a] at o1 ⊢; exact two o1 o2
          · rw [e1] at a; rw [b] at o2 ⊢; rw [a] at o1 ⊢; exact (two o2 o1).symm
      rcases Nat.lt_or_ge k f with kf | kf
      · refine Or.inl ⟨t.a + (k - q₀), by omega, by omega, ?_⟩
        rw [show t.a + (k - q₀) + 1 = t.a + (k + 1 - q₀) by omega, P k k1 (by omega), Q k k1 (by omega), P (k + 1) (by omega) (by omega)]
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
          refine Or.inl ⟨t.a + (k - 1 - q₀), by omega, by omega, Or.inr ?_⟩
          rw [show t.a + (k - 1 - q₀) + 1 = t.a + (k - q₀) by omega, DZ, Q (k - 1) (by omega) (by omega), P k (by omega) le_rfl, d]
          rw [gz] at h
          exact ⟨by omega, h⟩
    · have M : Y ∈ Ω ∧ Y + Win.U e ∈ Ω := by
        rcases fine_ends d6 e6 hf hY with ⟨a, b⟩ | ⟨a, b⟩
        · rw [← b, ← a]; exact ⟨o1, o2⟩
        · rw [← b] at a ⊢; rw [← a]; exact ⟨o2, o1⟩
      refine Or.inr ⟨Y, e, e6, hY, ?_, gr _ M.2 rt⟩
      rcases onS with r | ⟨k, k0, rfl, q⟩
      · exact Or.inl (gr _ M.1 r)
      rcases Nat.lt_or_ge k q₀ with ke | k1
      · exact Or.inl (er k k0 ke M.1)
      rcases Nat.lt_or_ge k f with kf | kf
      · exact Or.inr ⟨t.a + (k - q₀), by omega, (P k k1 (by omega)).symm, Or.inl (by omega)⟩
      rcases q with q | ⟨rfl, q⟩
      · have o1' : B.o = f + 1 := by omega
        have zf := back o1'
        obtain rfl : k = z := by omega
        exact sideZ zf
      · rcases Nat.lt_or_ge f z with h | h
        · have of := U.fzo h
          refine Or.inr ⟨t.o, t.a_le, by rw [tO, ← of]; exact (P B.o (by omega) (by omega)).symm, Or.inr ⟨rfl, ?_⟩⟩
          rw [show t.o - 1 = t.a + (B.o - 1 - q₀) by omega, Q (B.o - 1) (by omega) (by omega), tO, ← of, Q B.o (by omega) (by omega)]; exact q
        · exfalso
          rw [U.zg B.o (by omega) on] at q
          rcases Nat.lt_or_ge f B.o with h' | h'
          · rw [U.zg (B.o - 1) (by omega) (by omega)] at q; omega
          · rw [show B.o - 1 = z - 1 by omega] at q; omega
  · -- start
    intro e
    rcases Nat.lt_or_ge f z with h | h
    · have of := U.fzo h
      rw [show t.o - 1 = t.a + (B.o - 1 - q₀) by omega, Q (B.o - 1) (by omega) (by omega), tO, ← of, Q B.o (by omega) (by omega)] at e
      refine ⟨by rw [tO, ← of]; exact P B.o (by omega) (by omega), by rw [tO, ← of]; exact Q B.o (by omega) (by omega), ?_⟩
      rw [show t.o - 1 = t.a + (B.o - 1 - q₀) by omega]; exact Q (B.o - 1) (by omega) (by omega)
    · exfalso
      obtain rfl : z = f := by omega
      rw [show t.o - 1 = t.a + (z - 1 - q₀) by omega, Q (z - 1) (by omega) (by omega), tO, DZ] at e
      rcases U.wc with ⟨e1, -, d⟩ | ⟨e1, d⟩
      · rw [d, e1] at e; push_cast at e; omega
      · rw [d rfl, e1] at e; push_cast at e; omega
  · -- new
    rintro X d ⟨k, k1, k2, hd, pos⟩ - -
    have s1 := t.Γ.step k k2
    rcases Nat.lt_or_ge k Z with q | q
    · obtain ⟨i, i1, rfl⟩ : ∃ i, q₀ ≤ i ∧ k = t.a + (i - q₀) := ⟨q₀ + (k - t.a), by have := t.a_le; omega, by have := t.a_le; omega⟩
      have iz : i < z := by omega
      have of := U.fzo (by omega)
      have io : B.o ≤ i := by omega
      have sB := B.Γ.step i (by omega)
      rw [show t.a + (i - q₀) + 1 = t.a + (i + 1 - q₀) by omega, P i i1 iz.le, Q i i1 iz, P (i + 1) (by omega) (by omega)] at pos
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
    obtain ⟨k, k0, k2, h⟩ := ce
    rcases Nat.lt_or_ge k q₀ with ke | k1
    · rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl (er k k0 ke o1)
      · exact Or.inl (er (k + 1) (by omega) (nx k ke o1) o1)
    rcases Nat.lt_or_ge k f with kf | kf
    · refine Or.inr (Or.inr ⟨t.a + (k - q₀), by omega, by omega, ?_⟩)
      rw [show t.a + (k - q₀) + 1 = t.a + (k + 1 - q₀) by omega, P k k1 (by omega), Q k k1 (by omega), P (k + 1) (by omega) (by omega)]; exact h
    · have o1' : B.o = f + 1 := by omega
      have zf := back o1'
      obtain rfl : k = z := by omega
      rcases h with ⟨rfl, hd⟩ | ⟨rfl, -⟩
      · refine Or.inr (Or.inl ?_)
        rw [hd, ← u_dir6, ← B.Γ.step k (by omega), show k + 1 = B.o by omega]; exact fr o1'
      · refine Or.inl ?_
        rw [show k + 1 = B.o by omega]; exact fr o1'

end Up4

end KagomeFront

#print axioms KagomeFront.Up4.new_not
#print axioms KagomeFront.Up4.geo
