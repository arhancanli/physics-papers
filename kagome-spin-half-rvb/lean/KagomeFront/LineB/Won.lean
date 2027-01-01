/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Success
import KagomeFront.LineB.Fall

/-! # A completed unit, for every line

`Board.Sound.successG`: as `Board.Sound.success` (line A), with the weights of the line `ℓ`; the geometry is that of Success.lean. -/

namespace KagomeFront

open Pic Cost

variable {ℓ : Gen.Line}

namespace Board

variable {B : Board}

theorem old_oneG (L T N : ℕ) : Gen.oldCost ℓ ⟨true, [L], 0⟩ T N = if N = 0 then lray ℓ.w T L else ltail ℓ.w T L N := by simp [Gen.oldCost, Beg.lone, Gen.restCost]
theorem old_moreG (L L' T N : ℕ) (l : List ℕ) : Gen.oldCost ℓ ⟨true, L :: L' :: l, 0⟩ T N = (if N = 0 then ray ℓ.w T L else tip ℓ.w T N L) + Gen.restCost ℓ true 0 (L' :: l) := by simp [Gen.oldCost, Beg.lone]

/-- the next ray, from its right corner -/
theorem old_nextG (L : ℕ) (l : List ℕ) : Gen.oldCost ℓ ⟨true, L :: l, 0⟩ 1 0 = Gen.restCost ℓ true 0 (L :: l) := by
  cases l with
  | nil => rw [old_oneG, if_pos rfl]; rfl
  | cons L' l => rw [old_moreG, if_pos rfl]; rfl

/-- **A completed unit**: the board is again `Sound`, and the cost of the plan has fallen by the cost of the unit. -/
theorem Sound.successG {l : List ℕ} {T N : ℕ} (S : B.Sound l T N) (rm : 9 ≤ B.rr) : ∃ (m : ℕ) (h : B.o + m < B.n) (l' : List ℕ) (T' N' : ℕ), 1 ≤ m ∧ m ≤ 2 ∧ (B.go m h).Sound l' T' N' ∧
    Gen.oldCost ℓ ⟨true, l', 0⟩ T' N' + H ℓ.w (unitK ⟨true, l, 0⟩ N) T N (if Beg.lone ⟨true, l, 0⟩ then 4 else l.headD 0 - 1) = Gen.oldCost ℓ ⟨true, l, 0⟩ T N ∧ (N ≠ 0 → l.tail = [] → m = 2) := by
  obtain ⟨F, hl, h1, h2, K, od⟩ := S
  have N3 := K.small.2
  -- `m` edges of the same ray
  have same : ∀ (m q : ℕ) (r : List ℕ), l = (m + q) :: r → 1 ≤ q → 1 ≤ m → m ≤ 2 → (min (N + m) 3 = 1 → r ≠ [] → q % 2 = 1) → ∃ h : B.o + m < B.n, (B.go m h).Sound (q :: r) T (min (N + m) 3) := by
    rintro m q r rfl hq m1 m2 od'
    have h := go_lt rm m2
    obtain ⟨R, e⟩ := rays_go hq h hl
    refine ⟨h, F.go rm m2 h, R, fun x hx => ?_, h2, kind_go h (fun t ht => ?_) K, od'⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact hq
      · exact h1 x (List.mem_cons_of_mem _ hx)
    · have h' : B.o + t < B.n := by omega
      exact (rays_go (m := t) (q := m - t + q) (by omega) h' (by rw [show t + (m - t + q) = m + q by omega]; exact hl)).2
  rcases l with _ | ⟨L, _ | ⟨L', r⟩⟩
  · have a := hl.1
    rw [dirs_sum, List.sum_nil] at a
    have := B.o_lt; omega
  · -- the last and only ray
    have L8 : 9 ≤ L := by
      obtain ⟨z, z1, z2, -, z4, -⟩ := B.corner
      have := hl.1; rw [dirs_sum, List.sum_cons, List.sum_nil] at this; omega
    rcases Nat.eq_zero_or_pos N with rfl | n0
    · obtain ⟨q, rfl⟩ : ∃ q, L = 1 + q := ⟨L - 1, by omega⟩
      obtain ⟨h, S'⟩ := same 1 q [] rfl (by omega) le_rfl (by omega) (fun _ k => absurd rfl k)
      refine ⟨1, h, _, _, _, le_rfl, by omega, S', ?_, fun k => absurd rfl k⟩
      rw [old_oneG, old_oneG, unit_one, if_pos rfl, if_pos rfl, if_neg (by omega)]
      change ltail ℓ.w T q 1 + H ℓ.w 0 T 0 4 = H ℓ.w 0 T 0 4 + ltail ℓ.w T (1 + q - 1) 1
      rw [Nat.add_sub_cancel_left, Nat.add_comm]
    · obtain ⟨q, rfl⟩ : ∃ q, L = 2 + q := ⟨L - 2, by omega⟩
      obtain ⟨h, S'⟩ := same 2 q [] rfl (by omega) (by omega) le_rfl (fun _ k => absurd rfl k)
      refine ⟨2, h, _, _, _, by omega, le_rfl, S', ?_, fun _ _ => rfl⟩
      rw [old_oneG, old_oneG, unit_one, if_neg (show ¬ min (N + 2) 3 = 0 by omega), if_neg (show ¬ N = 0 by omega), if_neg (show ¬ N = 0 by omega), Nat.add_comm 2 q]
      change ltail ℓ.w T q (min (N + 2) 3) + H ℓ.w 2 T N 4 = H ℓ.w 2 T N 4 + ltail ℓ.w T q (N + 2)
      rw [ltail_n T q (min (N + 2) 3) (N + 2) (by omega) (by omega), Nat.add_comm]
  · have L1 := h1 L List.mem_cons_self
    have hd : (L :: L' :: r).headD 0 - 1 = L - 1 := rfl
    rw [old_moreG, unit_more, lone_more, hd]
    simp only [Bool.false_eq_true, if_false]
    by_cases one : L = 1
    · -- the ray is completed, with the overshoot
      subst one
      have h := go_lt rm (show 1 ≤ 2 by omega)
      have hq : 1 ≤ (L' :: r).headD 0 := h1 L' (by simp)
      obtain ⟨R, e⟩ := rays_next hq h hl
      refine ⟨1, h, L' :: r, 1, 0, le_rfl, by omega, ⟨F.go rm (by omega) h, R, fun x hx => h1 x (List.mem_cons_of_mem _ hx), fun x hx => h2 x (List.mem_of_mem_tail hx), kind_next h e, fun k => absurd k (by omega)⟩, ?_, fun _ k => absurd k (by simp)⟩
      rw [old_nextG, Nat.add_comm]
      congr 1
      rcases Nat.eq_zero_or_pos N with rfl | n0
      · simp [ray, tail]
      · rw [if_neg (show ¬ N = 0 by omega), if_neg (show ¬ N = 0 by omega)]; simp [tip, tail]
    · rcases Nat.mod_two_eq_zero_or_one L with ev | ev
      · obtain ⟨q, rfl⟩ : ∃ q, L = 1 + q := ⟨L - 1, by omega⟩
        obtain ⟨h, S'⟩ := same 1 q (L' :: r) rfl (by omega) le_rfl (by omega) (fun _ _ => by omega)
        refine ⟨1, h, _, _, _, le_rfl, by omega, S', ?_, fun _ k => absurd k (by simp)⟩
        have t1 : ∀ n, tip ℓ.w T n q = tail ℓ.w T (q + 1) n := fun n => by unfold tip; rw [if_neg (by omega)]
        rw [old_moreG, if_neg (show ¬ min (N + 1) 3 = 0 by omega), t1, if_neg (show ¬ (1 + q) % 2 = 1 by omega), if_neg (show ¬ (1 + q) % 2 = 1 by omega), Nat.add_comm 1 q]
        rcases Nat.eq_zero_or_pos N with rfl | n0
        · rw [if_pos rfl, if_pos rfl]
          unfold ray
          rw [if_pos (by omega)]
          change tail ℓ.w T (q + 1) 1 + _ + _ = _
          ring
        · have n1 : N ≠ 1 := fun k => by have := od k (by simp); simp at this; omega
          rw [if_neg (show ¬ N = 0 by omega), if_neg (show ¬ N = 0 by omega)]
          unfold tip
          rw [if_pos (by omega), tail_n T (q + 1) (min (N + 1) 3) (N + 1) (by omega) (by omega)]
          ring
      · obtain ⟨q, rfl⟩ : ∃ q, L = 2 + q := ⟨L - 2, by omega⟩
        obtain ⟨h, S'⟩ := same 2 q (L' :: r) rfl (by omega) (by omega) le_rfl (fun _ _ => by omega)
        refine ⟨2, h, _, _, _, by omega, le_rfl, S', ?_, fun _ k => absurd k (by simp)⟩
        have t1 : ∀ n, tip ℓ.w T n q = tail ℓ.w T (q + 1) n := fun n => by unfold tip; rw [if_neg (by omega)]
        rw [old_moreG, if_neg (show ¬ min (N + 2) 3 = 0 by omega), t1, if_pos ev, if_pos ev, Nat.add_comm 2 q]
        rcases Nat.eq_zero_or_pos N with rfl | n0
        · rw [if_pos rfl, if_pos rfl]
          unfold ray
          rw [if_neg (by omega)]
          change tail ℓ.w T (q + 1) 2 + _ + _ = H ℓ.w 1 T 0 (q + 2 - 1) + tail ℓ.w T (q + 1) 2 + _
          ring
        · rw [if_neg (show ¬ N = 0 by omega), if_neg (show ¬ N = 0 by omega)]
          unfold tip
          rw [if_neg (by omega)]
          change _ = H ℓ.w 2 T N (q + 1) + tail ℓ.w T (q + 1) (N + 2) + _
          rw [tail_n T (q + 1) (min (N + 2) 3) (N + 2) (by omega) (by omega)]
          change _ + _ + H ℓ.w 2 T N (q + 1) = _
          ring

end Board

end KagomeFront
