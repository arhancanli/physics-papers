/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.OverSix
import KagomeFront.OverSeven

/-! # The crossings of an arm that ends on `K'` add up to 0

**`close_sum`**: the arm is the chain and the plan up to `p m`, `m = o` or `o + 1`, and one more edge in the direction `D o` that ends on `K'`.  Case 1: this edge belongs to the plan; the rest of the plan stays on the right of `K'` (`rest_path`).
Case 2, not in the text: `p m` is a right corner of the plan and the edge is the OVERSHOOT; its end on `K'` is no node of the plan.  Then `D o` is 6 or 7.  Smallest picture (relative): `K'` through (0,0), (1,-1); `p m = (-1,0)`, overshoot to (0,0), the plan goes on to (0,-1), (1,-2), ..
along `K'` at distance 1.  A point between plan and `K'` is an inner point of an edge whose ends are nodes of the plan or direct left neighbours of it; neither is on the right (`Board.left_fan`), so it is no `Hinge`. -/

set_option maxHeartbeats 3200000

namespace KagomeFront

open Finset Win

variable {x : ℕ → ℤ} {w : ℤ} {B : Board} {y : ℤ × ℤ}

/-- **the sum for the closing by the first or the second edge of a unit** -/
theorem close_sum (k : KLine x w) (g5 : B.g = 5) (F : B.Fine) (b4 : ∀ i, i < B.a → B.Γ.D i = 4) (col : (B.Γ.p B.a).1 = 0 ∧ 0 ≤ (B.Γ.p B.a).2) (endr : ∀ j : ℕ, (B.Γ.p B.n).2 = -(j : ℤ) → x j ≤ (B.Γ.p B.n).1) (hy : PtL x y) (hh : Hinge B y)
    {m : ℕ} (hm : m = B.o ∨ m = B.o + 1) (mn : m < B.n) (lm : LeftK x (B.Γ.p m)) (dm : (B.Γ.p m).2 ≤ -5) {b : ℕ} (vb : B.Γ.p m + u (B.Γ.D B.o) = kn x b) (st : m = B.o + 1 → B.Γ.D (B.o + 1) = B.Γ.D B.o ∨ B.Γ.D (B.o + 1) = B.Γ.D B.o - 1) (d7 : B.Γ.D B.o ≤ 7) :
    ∑ i ∈ range (m - B.a), eg y (B.Γ.p (B.a + i)) (B.Γ.p (B.a + i + 1)) + eg y (B.Γ.p m) (kn x b) = 0 := by
  have H := Board.hung F g5 b4
  obtain ⟨v, off⟩ := hh.zero H g5
  have al := F.a_lt
  have ol := B.o_lt
  have up := base_up b4 col.2
  have k2 : (kn x b).2 = -(b : ℤ) := rfl
  have k1 : (kn x b).1 = x b := rfl
  have c0 : ∀ i, i ≤ B.a → (B.Γ.p i).1 = 0 := by
    have q : ∀ i, i ≤ B.a → (B.Γ.p i).1 = (B.Γ.p 0).1 := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih => 
        intro hi
        have s := congrArg Prod.fst (B.Γ.step i (by omega))
        rw [b4 i hi, uu4, Prod.fst_add, ih (by omega)] at s
        simpa using s
    intro i hi; rw [q i hi, ← q B.a le_rfl]; exact col.1
  have base : ∀ i, i < B.a → eg y (B.Γ.p i) (B.Γ.p (i + 1)) = 0 := fun i hi => by
    rcases hy with ⟨l, -⟩ | ⟨l1, l2⟩
    · have a := up i hi.le; have b := up (i + 1) hi
      exact eg_high (by omega) (by omega)
    · exact eg_pos (by omega) (c0 i hi.le).ge (c0 (i + 1) hi).ge
  by_cases top : 3 * (B.Γ.p 0).2 ≤ y.2
  · have r : ∀ i, i ≤ B.n → 3 * (B.Γ.p i).2 ≤ y.2 := fun i hi => by
      rcases Nat.eq_zero_or_pos i with rfl | q
      · exact top
      · have := H.top i q hi; omega
    have u0 := up 0 (Nat.zero_le _)
    have z1 : ∑ i ∈ range (m - B.a), eg y (B.Γ.p (B.a + i)) (B.Γ.p (B.a + i + 1)) = 0 := sum_eq_zero fun i hi => by
      have := mem_range.1 hi
      exact eg_low (r _ (by omega)) (r _ (by omega))
    have z2 : eg y (B.Γ.p m) (kn x b) = 0 := eg_low (r m mn.le) (by rw [k2]; omega)
    rw [z1, z2, add_zero]
  rw [val_sum (not_le.1 top)] at v
  have fall : ∀ i, B.o ≤ i → i < B.n → B.Γ.D i ≤ B.Γ.D B.o := fun i i1 i2 => by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le i1
    exact plan_fall le_rfl t i2
  have five : ∀ i, B.o ≤ i → i < B.n → 5 ≤ B.Γ.D i := fun i i1 i2 => plan_dir g5 (B.n - i - 1) i i1 (by omega)
  have oj : B.o ≤ m := by omega
  by_cases pv : B.Γ.p (m + 1) = kn x b
  · have s := sum_mid (f := fun i => eg y (B.Γ.p i) (B.Γ.p (i + 1))) (a := B.a) (m := m + 1) (n := B.n) (by omega) (by omega) base (rest_path k g5 hy (by omega) (by rw [pv]; exact rk_kn x b) fun i i1 i2 => (fall i (by omega) i2).trans d7) v
    rw [show m + 1 - B.a = m - B.a + 1 by omega, sum_range_succ] at s
    simp only [show B.a + (m - B.a) = m by omega, pv] at s
    exact s
  -- the overshoot
  have sm := B.Γ.step m mn
  obtain ⟨rfl, hD⟩ : m = B.o + 1 ∧ B.Γ.D (B.o + 1) = B.Γ.D B.o - 1 := by
    rcases hm with h | h
    · rw [h] at sm vb pv; exact absurd (sm.trans vb) pv
    · refine ⟨h, (st h).resolve_left fun q => ?_⟩
      rw [h, q] at sm; rw [h] at vb pv; exact pv (sm.trans vb)
  have d5 := five (B.o + 1) (by omega) mn
  obtain ⟨X, e, hr, -, -, ye⟩ := hh
  have v1 := congrArg Prod.fst vb
  have v2 := congrArg Prod.snd vb
  rw [Prod.fst_add, k1] at v1; rw [Prod.snd_add, k2] at v2
  have ly : LeftY x y ∨ -3 < y.2 := hy.imp id fun h => h.1
  rcases (show B.Γ.D B.o = 6 ∨ B.Γ.D B.o = 7 by omega) with h6 | h7
  · rw [h6, uu6] at v1 v2
    dsimp only at v1 v2
    have rest := over_six k g5 endr ly hr ye mn hD h6 (by omega) (by omega) dm
    have s := sum_mid (f := fun i => eg y (B.Γ.p i) (B.Γ.p (i + 1))) (a := B.a) (m := B.o + 1) (n := B.n) (by omega) (by omega) base rest v
    rw [show (∑ i ∈ range (B.o + 1 - B.a), eg y (B.Γ.p (B.a + i)) (B.Γ.p (B.a + i + 1))) = 0 from s, zero_add]
    exact eg_flat (by rw [k2]; omega)
  · rw [h7, uu7] at v1 v2
    dsimp only at v1 v2
    have l := lm (b + 1) (by push_cast; omega)
    have sb := k.step b
    have sb1 : x (b + 1) = x b + 1 := by omega
    rw [hD, h7, show (7 : ℤ) - 1 = 6 by norm_num, uu6] at sm
    have s1 := congrArg Prod.fst sm
    have s2 := congrArg Prod.snd sm
    rw [Prod.fst_add] at s1; rw [Prod.snd_add] at s2
    dsimp only at s1 s2
    have on : B.Γ.p (B.o + 1 + 1) = kn x (b + 1) := Prod.ext (by unfold kn; dsimp only; omega) (by unfold kn; dsimp only; push_cast; omega)
    have rp := rest_path k g5 hy (j₀ := B.o + 1 + 1) (by omega) (by rw [on]; exact rk_kn x _) fun i i1 i2 => (fall i (by omega) i2).trans d7
    have s := sum_mid (f := fun i => eg y (B.Γ.p i) (B.Γ.p (i + 1))) (a := B.a) (m := B.o + 1) (n := B.n) (by omega) (by omega) base (fun i i1 i2 => by
      rcases Nat.eq_or_lt_of_le i1 with q | q
      · subst q; exact eg_flat (by omega)
      · exact rp i q i2) v
    rw [show (∑ i ∈ range (B.o + 1 - B.a), eg y (B.Γ.p (B.a + i)) (B.Γ.p (B.a + i + 1))) = 0 from s, zero_add]
    exact over_seven ly ye mn off (by omega) (by omega) sb1 (by omega) (by omega) dm

end KagomeFront

#print axioms KagomeFront.close_sum
