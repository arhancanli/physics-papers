/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WholeLost
import KagomeFront.LegalPicture

/-! # Section 7 for whole plans: the pieces

The joined path of `Board.join_fits` as a list of rays, its cost, and the dead nodes near the front.  The cut at the last contact with the chain costs nothing: `Rel` allows it, and Section 7 pays its allowance
once, at the end. -/

namespace KagomeFront

open Cost Pic

/-- a dead node of the pictures that is on none of the sides of the three exceptions is dead for whole plans -/
theorem deadW_zone {A : ℕ → ℤ} {M r K i : ℕ} {q : ℤ × ℤ} (d : Pic.dead 3 i q = true) (h1 : 0 ≤ q.1) (h2 : 0 ≤ q.1 + q.2) (h3 : q.2 ≤ 1) (h4 : q.1 - ((i / 3 : ℕ) : ℤ) + q.2 ≤ 2) : DeadW A M r K i q := by
  refine ⟨d, ?_, fun c => ?_, fun c => ?_⟩
  · unfold Behind; split_ifs <;> dsimp only <;> omega
  · have := c.1; omega
  · have := c.2.1; omega

/-- a plan without its first `s` edges, as a list of rays -/
theorem drop_dirs {l : List ℕ} {d : ℤ} {s : ℕ} (hs : s < l.sum) :
    ∃ pre q l' b, l = pre ++ q :: l' ∧ 1 ≤ b ∧ b ≤ q ∧ pre.sum + q = s + b ∧ (dirs d l).drop s = dirs (d - (pre.length : ℕ)) (b :: l') := by
  obtain ⟨pre, q, l', b, e, b1, b2, b3, h⟩ := dirs_drop l d s hs
  have e2 : l.sum = pre.sum + (q + l'.sum) := by rw [e, List.sum_append, List.sum_cons]
  have ls : (dirs d l).length = l.sum := dirs_sum l d
  have len : ((dirs d l).drop s).length = (dirs (d - (pre.length : ℕ)) (b :: l')).length := by
    rw [List.length_drop, ls, dirs_sum, List.sum_cons]; omega
  refine ⟨pre, q, l', b, e, b1, b2, b3, List.ext_getElem len fun t t1 t2 => ?_⟩
  have h := h t
  have t3 : s + t < (dirs d l).length := by have := t1; rw [List.length_drop] at this; omega
  rw [List.getD_eq_getElem _ _ t3, List.getD_eq_getElem _ _ t2] at h
  rw [List.getElem_drop]
  exact h

theorem tail_split {R pre l' : List ℕ} {q : ℕ} (e : R = pre ++ q :: l') : ∀ x ∈ l', x ∈ R.tail := by
  intro x hx
  rw [e]
  cases pre with
  | nil => exact hx
  | cons p pre =>
    show x ∈ pre ++ q :: l'
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)

/-- the last direction of the new plan is that of the last ray of the beginning, so the rest begins one direction lower -/
theorem join_dir {a R : List ℕ} {P : ℤ × ℤ} {d : ℤ} (h : Fits false (dirs 0 a) P (dirs d R)) (a0 : a ≠ []) (R0 : R ≠ []) (ha : ∀ x ∈ a, 1 ≤ x) (hR : ∀ x ∈ R, 1 ≤ x) : d - (R.length : ℕ) = -(a.length : ℤ) := by
  have h1 := h.same
  rw [dirs_last R d R0 hR, dirs_last a 0 a0 ha] at h1
  omega

/-- the cost of the new plan followed by the rest -/
theorem join_cost {kd y q₀ : ℕ} {r X : List ℕ} (hX : X ≠ []) (c : newCost kd false 0 (q₀ :: r) = y) (z : Fin 6) (hz : kd ≠ 1 ∧ z = 0 ∨ kd = 1 ∧ 2 ≤ z.val) :
    Cost.plan wA z q₀ (r ++ X) ≤ y + restCost true 0 X := by
  have hr : (r ++ X).isEmpty = false := by simp [hX]
  have c' : firstCost kd false q₀ + restCost false 0 r = y := by
    rw [← c, new_cons, b0, run_false, Bool.false_and, Nat.zero_sub]
  rw [plan_as, hr, rest_split true hX r, ← c', Nat.add_assoc]
  refine Nat.add_le_add_right ?_ _
  rcases hz with ⟨h, rfl⟩ | ⟨rfl, h⟩
  · rw [first_other h]
  · exact first_tip false q₀ z h

theorem short_arith {y rc cost Rs Xs : ℕ} {an aa : ℤ} (c1 : 616177 * Rs ≤ cost + 14 * 616177) (c2 : cost = y) (c3 : 616177 * Xs ≤ rc + 7 * 616177)
    (ch : ((y + rc + 26 * 616177 : ℕ) : ℤ) ≤ 616177 * (an - aa)) : (Rs : ℤ) + Xs + 5 ≤ an - aa := by
  have f1 : (616177 : ℤ) * Rs ≤ cost + 14 * 616177 := by exact_mod_cast c1
  have f3 : (616177 : ℤ) * Xs ≤ rc + 7 * 616177 := by exact_mod_cast c3
  have f2 : (cost : ℤ) = y := by exact_mod_cast c2
  push_cast at ch
  linarith

/-- a plan that starts at the front itself: the front is a right corner, and its dead neighbours are on the chain or on the right side -/
theorem Board.rim_front {B : Board} {b : Beg} {m T N i x kd : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} (K : B.Kind T N) (ao : B.a < B.o) (i6 : i < 6) (hm : m ≤ B.o - B.a) (pl : Plan b B.back m T N i x kd P d R)
    (hP : P = (0, 0)) : B.turned.D B.o = B.turned.D (B.o - 1) - 1 ∧ ∀ e, Pic.dead (if T = 1 then N else 3) i (B.turned.p B.o + u e) = true →
      (∃ k, k ≤ B.o ∧ B.turned.p k = B.turned.p B.o + u e) ∨ ∃ e', u e' = u e ∧ -2 ≤ e' - B.turned.D (B.o - 1) ∧ e' ≤ B.turned.D (B.o - 1) := by
  have on := B.o_lt
  obtain ⟨hT, hN⟩ := K.small
  have c4 : (if T = 1 then N else 3) < 4 := by split_ifs <;> omega
  have z0 := dead_front _ c4 i i6
  have F0 : B.turned.p B.o = (0, 0) := B.turned_front
  have D0 : B.turned.D B.o = 0 := sub_self _
  have k2 : kd = 2 := by
    by_contra h
    have := pl.alive.2 h
    rw [hP, z0] at this; exact absurd this (by decide)
  rcases pl.start with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, T1, -, h1, h2, -⟩
  · omega
  · omega
  have N0 : N = 0 := by
    have e := B.turned.index_eq (i := B.o - N) (j := B.o) (by omega) (by omega) (by rw [← nd_turned B N (by omega), ← h2, hP, F0])
    omega
  have b1 := K.front ao T1 N0
  have d1 : B.turned.D (B.o - 1) = 1 := (back_turned B (j := 0) (by omega)).symm.trans b1
  refine ⟨by rw [D0, d1]; rfl, fun e he => ?_⟩
  have he : Pic.dead (if T = 1 then N else 3) i (B.turned.p B.o + u e) = true := he
  change (∃ k, k ≤ B.o ∧ B.turned.p k = B.turned.p B.o + u e) ∨ ∃ e', u e' = u e ∧ -2 ≤ e' - B.turned.D (B.o - 1) ∧ e' ≤ B.turned.D (B.o - 1)
  rw [if_pos T1, N0, F0] at he
  rw [F0, d1]
  have per : ∀ e', e % 6 = e' % 6 → u e = u e' := fun e' h => Prod.ext (ux_mod h) (uy_mod h)
  obtain ⟨r2, r3⟩ := dead_rim i i6
  rcases (show e % 6 = 0 ∨ e % 6 = 1 ∨ e % 6 = 2 ∨ e % 6 = 3 ∨ e % 6 = 4 ∨ e % 6 = 5 by omega) with h | h | h | h | h | h
  · exact Or.inr ⟨0, (per 0 (by omega)).symm, by omega, by omega⟩
  · exact Or.inr ⟨1, (per 1 (by omega)).symm, by omega, by omega⟩
  · rw [per 2 (by omega), r2] at he; exact absurd he (by decide)
  · rw [per 3 (by omega), r3] at he; exact absurd he (by decide)
  · refine Or.inl ⟨B.o - 1, by omega, ?_⟩
    rw [← nd_turned B 1 (by omega), per 4 (by omega)]
    change (0, 0) - u (B.back 0) = _
    rw [b1]; decide
  · exact Or.inr ⟨-1, (per (-1) (by omega)).symm, by omega, by omega⟩

/-- the class of a board of `whole_w` is a class in the sense of Section 7 -/
theorem Board.Cls.kind {B : Board} {r T N : ℕ} (C : B.Cls r T N) : B.Kind T N := by
  rcases C with ⟨h, C⟩ | ⟨rfl, h1, h2, h3⟩
  · exact Or.inl ⟨r, h, C⟩
  · exact Or.inr ⟨h1, h2, h3⟩

end KagomeFront
