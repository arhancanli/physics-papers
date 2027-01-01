/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RaiseUp

/-! # The raise 0 to 1 with the column `x = x_A` below `A` as base path

PAPER PROOF.  `A = p_a = (x_A, y_A)`.  Old base path: the row of `A` on its left (direction 0); all nodes of chain and plan lie in rows `≥ y_A` (`rows`).  New base path: the column below `A`.  `L = {row below A, x ≤ x_A}` (`colL`).
`col_right`: the nodes of the column `x_A + 1` below the row of `A` are right of the new board: the first one is `A + u(-1)`, a legal first step (the path arrives at `A` in the direction 1), the others follow in the direction `-2`; nothing of the new path lies there.
`first`: the heart with this `L`.  A way that leaves `L` goes either to the column `x_A + 1` below the row of `A` (`col_right`), or to the row of `A` at a node with `x ≤ x_A`; that one lies on the old base path (`row`), which the way avoids.
A first step that is not allowed on the new board (direction -2 at `A`) ends in `L`. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

theorem uOne : u 1 = (0, 1) := by rw [u_dir6]; decide
theorem uTwo : u 2 = (-1, 1) := by rw [u_dir6]; decide
theorem uN1 : u (-1) = (1, -1) := by rw [u_dir6]; decide
theorem uN2 : u (-2) = (0, -1) := by rw [u_dir6]; decide

theorem uBox (e : ℤ) : u e = (1, 0) ∨ u e = (0, 1) ∨ u e = (-1, 1) ∨ u e = (-1, 0) ∨ u e = (0, -1) ∨ u e = (1, -1) := by
  rw [u_dir6]
  have h := dir6_lt e
  generalize dir6 e = d at h ⊢
  interval_cases d <;> decide

/-- what is left of the column and on it, below the row of `A` -/
def Board.colL (B : Board) : Set (ℤ × ℤ) := {v | v.2 < (B.Γ.p B.a).2 ∧ v.1 ≤ (B.Γ.p B.a).1}

structure Col (B t : Board) : Prop where
  g0 : B.g = 0
  q : ∀ i, i ≤ t.a → t.Γ.p i = ((B.Γ.p B.a).1, (B.Γ.p B.a).2 - ((t.a : ℤ) - i))
  Da : t.Γ.D (t.a - 1) = 1
  D0 : B.Γ.D (B.a - 1) = 0
  Dp : 0 ≤ B.Γ.D B.a
  rows : ∀ i, B.a ≤ i → i ≤ B.n → (B.Γ.p B.a).2 ≤ (B.Γ.p i).2
  row : ∀ v : ℤ × ℤ, v.2 = (B.Γ.p B.a).2 → advance 0 (B.Γ.p 0) ≤ advance 0 v → v.1 ≤ (B.Γ.p B.a).1 → ∃ i, i ≤ B.a ∧ B.Γ.p i = v

namespace Up
variable {B t : Board} {f z c Z : ℕ}

theorem rows_late (U : Up B t f z c Z) (C : Col B t) {j : ℕ} (j1 : t.a ≤ j) (hj : j ≤ t.n) : (B.Γ.p B.a).2 ≤ (t.Γ.p j).2 := by
  have a := U.af; have b := U.fz; have zn := U.zn; have hZ := U.hZ
  rcases Nat.lt_or_ge Z j with q | q
  · have key : ∀ i, Z + i ≤ t.n → (B.Γ.p B.a).2 ≤ (t.Γ.p (Z + i)).2 := by
      intro i
      induction i with
      | zero => intro _; rw [Nat.add_zero, U.pz]; exact C.rows z (by omega) (by omega)
      | succ i ih =>
        intro hi
        have ih := ih (by omega)
        rw [show Z + (i + 1) = Z + i + 1 by omega, t.Γ.step (Z + i) (by omega), Prod.snd_add]
        have : 0 ≤ (u (t.Γ.D (Z + i))).2 := by
          rcases Nat.eq_zero_or_pos i with rfl | h
          · rw [Nat.add_zero, U.D0, C.g0]
            rcases U.wc with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
            · rw [show (0 : ℤ) + 1 + ((1 : ℕ) : ℤ) = 2 by norm_num, uTwo]; norm_num
            · rw [show (0 : ℤ) + 1 + ((0 : ℕ) : ℤ) = 1 by norm_num, uOne]; norm_num
          · rw [U.D1 i h (by omega), C.g0, show (0 : ℤ) + 1 = 1 by norm_num, uOne]; norm_num
        omega
    have := key (j - Z) (by omega)
    rwa [show Z + (j - Z) = j by omega] at this
  · obtain ⟨i, rfl⟩ : ∃ i, j = t.a + i := ⟨j - t.a, by omega⟩
    rw [U.p i (by omega)]; exact C.rows _ (by omega) (by omega)

/-- **the column `x_A + 1` below the row of `A` is right of the new board** -/
theorem col_right (U : Up B t f z c Z) (C : Col B t) : ∀ s : ℕ, advance 1 (t.Γ.p 0) ≤ (B.Γ.p B.a).1 + (B.Γ.p B.a).2 - s → t.Right ((B.Γ.p B.a).1 + 1, (B.Γ.p B.a).2 - 1 - s) := by
  have a := U.af; have b := U.fz; have a1 := t.a_pos; have al := t.a_le; have ol := t.o_lt
  have tg : t.g = 1 := by rw [U.g, C.g0]; norm_num
  have pa : t.Γ.p t.a = B.Γ.p B.a := by rw [C.q t.a le_rfl]; exact Prod.ext rfl (by simp)
  have top : (B.Γ.p B.a).1 + (B.Γ.p B.a).2 ≤ advance 1 (t.Γ.p t.n) := by
    have := t.target' t.a (by omega)
    rwa [tg, pa, (adv_xy (B.Γ.p B.a)).2.1] at this
  have off : ∀ s : ℕ, ∀ j, j ≤ t.n → t.Γ.p j ≠ ((B.Γ.p B.a).1 + 1, (B.Γ.p B.a).2 - 1 - s) := fun s j hj e => by
    rcases Nat.lt_or_ge j t.a with q | q
    · rw [C.q j q.le] at e; have := congrArg Prod.fst e; dsimp only at this; omega
    · have := U.rows_late C q hj
      have e := congrArg Prod.snd e; dsimp only at e; omega
  intro s
  induction s with
  | zero =>
    intro lo
    have e : (((B.Γ.p B.a).1 + 1, (B.Γ.p B.a).2 - 1 - ((0 : ℕ) : ℤ)) : ℤ × ℤ) = t.Γ.p t.a + u (-1) := by
      rw [pa, uN1]; exact Prod.ext (by simp) (by simp; ring)
    have o0 := off 0
    have adv1 : advance 1 (((B.Γ.p B.a).1 + 1, (B.Γ.p B.a).2 - 1 - ((0 : ℕ) : ℤ)) : ℤ × ℤ) = (B.Γ.p B.a).1 + (B.Γ.p B.a).2 := by rw [(adv_xy _).2.1]; push_cast; ring
    refine ⟨t.a, le_rfl, al, ?_⟩
    rw [tg]
    have Dt : t.Γ.D t.a = B.Γ.D B.a := by have := U.D 0 (by omega); rwa [Nat.add_zero, Nat.add_zero] at this
    have d0 := C.Dp
    rw [e] at o0 adv1 ⊢
    push_cast at lo
    refine OnRight.start (fun i hi => by have := t.base i hi; rwa [tg] at this) (fun i hi => by have := t.target' i hi; rwa [tg] at this) a1 (by omega) (by rw [C.Da]; norm_num) (by rw [Dt]; omega) o0 ?_ ?_
    · rw [adv1]; omega
    · rw [adv1]; exact top
  | succ s ih =>
    intro lo
    push_cast at lo
    have r := (ih (by omega)).step (-2)
    have e : (((B.Γ.p B.a).1 + 1, (B.Γ.p B.a).2 - 1 - (s : ℤ)) : ℤ × ℤ) + u (-2) = ((B.Γ.p B.a).1 + 1, (B.Γ.p B.a).2 - 1 - ((s + 1 : ℕ) : ℤ)) := by
      rw [uN2]; exact Prod.ext (by simp) (by push_cast; simp; ring)
    have adv1 : advance 1 (((B.Γ.p B.a).1 + 1, (B.Γ.p B.a).2 - 1 - ((s + 1 : ℕ) : ℤ)) : ℤ × ℤ) = (B.Γ.p B.a).1 + (B.Γ.p B.a).2 - s - 1 := by rw [(adv_xy _).2.1]; push_cast; ring
    rw [e] at r
    refine r (off (s + 1)) ?_ ?_
    · rw [tg, adv1]; omega
    · rw [tg, adv1]; omega

/-- **raise 0 to 1: what was right is right, or lies below the row of `A` and not right of the column** -/
theorem first (U : Up B t f z c Z) (C : Col B t) {N : ℤ} (strip : ∀ v, Bd N v → advance t.g (t.Γ.p 0) ≤ advance t.g v ∧ advance t.g v ≤ advance t.g (t.Γ.p t.n)) (bo : Bd N (B.Γ.p B.o)) {v : ℤ × ℤ} (h : B.RightN N v) : v ∈ B.colL ∨ t.Right v := by
  have a := U.af; have on := B.o_lt; have fo := U.fo; have a1 := t.a_pos
  have tg : t.g = 1 := by rw [U.g, C.g0]; norm_num
  have off : ∀ v, B.Right v → v ∉ B.colL → ∀ j, j ≤ t.n → t.Γ.p j ≠ v := fun v r nl j hj => by
    rcases Nat.lt_or_ge j t.a with q | q
    · rintro rfl
      refine nl ?_
      rw [C.q j q.le]
      have : (j : ℤ) < t.a := by exact_mod_cast q
      exact ⟨by dsimp only; omega, le_rfl⟩
    · exact U.off_late r q hj
  have fr : B.o = f + 1 → t.Right (B.Γ.p B.o) := fun o1 => U.front_right o1 (fun j hj e => by
    rw [C.q j hj.le] at e
    have e := congrArg Prod.snd e
    have := C.rows B.o (by omega) on.le
    have : (j : ℤ) < t.a := by exact_mod_cast hj
    dsimp only at e; omega) (strip _ bo)
  refine Board.carry (N := N) B.colL (fun y e y1 y2 t1 t2 ri bd r => ?_) (fun v e hv r r' bd => ?_) off (fun v _ _ b => strip v b) h
  · by_cases w : B.Γ.p y + u e ∈ B.colL
    · exact Or.inl w
    refine Or.inr (U.start y1 y2 t1 t2 (fun h => ?_) ri (off _ r w) (strip _ bd) fr)
    subst h
    rw [C.D0] at t1 t2
    rw [C.Da]
    refine ⟨?_, by omega⟩
    by_contra q
    obtain rfl : e = -2 := by omega
    refine w ?_
    rw [uN2]
    exact ⟨by rw [Prod.snd_add]; dsimp only; omega, by rw [Prod.fst_add]; dsimp only; omega⟩
  · by_cases w : v + u e ∈ B.colL
    · exact Or.inl w
    have nr : (v + u e).1 ≤ v.1 + 1 ∧ (v + u e).2 ≤ v.2 + 1 ∧ (v + u e).1 + (v + u e).2 ≤ v.1 + v.2 + 1 := by
      rcases uBox e with h | h | h | h | h | h <;> rw [h, Prod.fst_add, Prod.snd_add] <;> dsimp only <;> omega
    have lo := (strip _ bd).1
    rw [tg, (adv_xy (v + u e)).2.1] at lo
    generalize v + u e = v' at *
    obtain ⟨h1, h2⟩ := hv
    rcases lt_or_ge v'.2 (B.Γ.p B.a).2 with q | q
    · have q1 : ¬ v'.1 ≤ (B.Γ.p B.a).1 := fun h => w ⟨q, h⟩
      have s0 : (((B.Γ.p B.a).2 - 1 - v'.2).toNat : ℤ) = (B.Γ.p B.a).2 - 1 - v'.2 := Int.toNat_of_nonneg (by omega)
      have c := U.col_right C ((B.Γ.p B.a).2 - 1 - v'.2).toNat (by rw [s0]; omega)
      rw [s0] at c
      have e : (((B.Γ.p B.a).1 + 1, (B.Γ.p B.a).2 - 1 - ((B.Γ.p B.a).2 - 1 - v'.2)) : ℤ × ℤ) = v' := Prod.ext (by dsimp only; omega) (by dsimp only; omega)
      rw [e] at c
      exact Or.inr c
    · exfalso
      have l := r'.low
      rw [C.g0] at l
      obtain ⟨i, i1, e⟩ := C.row v' (by omega) l (by omega)
      exact r'.off (show i ≤ B.n by omega) e

/-- the old front is right of the new path, if the front went back (raise to 1) -/
theorem first_front (U : Up B t f z c Z) (C : Col B t) {N : ℤ} (strip : ∀ v, Bd N v → advance t.g (t.Γ.p 0) ≤ advance t.g v ∧ advance t.g v ≤ advance t.g (t.Γ.p t.n)) (bo : Bd N (B.Γ.p B.o)) : B.o = f + 1 → t.Right (B.Γ.p B.o) := fun o1 => by
  have a := U.af; have on := B.o_lt
  refine U.front_right o1 (fun j hj e => ?_) (strip _ bo)
  rw [C.q j hj.le] at e
  have e := congrArg Prod.snd e
  have := C.rows B.o (by omega) on.le
  have : (j : ℤ) < t.a := by exact_mod_cast hj
  dsimp only at e; omega

end Up

end KagomeFront

#print axioms KagomeFront.Up.col_right
#print axioms KagomeFront.Up.first
