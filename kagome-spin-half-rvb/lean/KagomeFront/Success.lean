/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LegalPicture

/-! # A completed unit (line A)

`Board.go`: the front goes on by `m` edges of its plan; nothing else changes.  `Board.Fine.go`: the invariant is kept (statement `AheadFine`).  `Board.Sound`: a board that keeps the invariant, the rays `l` of its plan
and the class `(T, N)` of the present ray, with the parity that Section 8 uses without saying it: if exactly one edge of the present ray is cut, an odd number of its edges is left.  `Board.Sound.success`: after a
completed unit the board is again `Sound`, and the cost of the plan has fallen by exactly `H`, the cost of the unit.

| ray, `L` edges left | `N` | unit | edges cut | then |
|---|---|---|---|---|
| last and only ray | 0 | `K_0` | 1 | `N = 1` |
| last and only ray | 1, 2, 3 | `K_2` | 2 | `N = 3` |
| `L = 1` | 0 or more | `K_1` or `K_2` | 1 and the overshoot | next ray, `T = 1`, `N = 0` |
| `L` even | 0 | `K_0` | 1 | `N = 1`, `L - 1` odd |
| `L` even | 1 | none | | excluded by the parity |
| `L` even | 2, 3 | `K_3` | 1 | `N = 3` |
| `L >= 3` odd | 0 | `K_1` | 2 | `N = 2` |
| `L >= 3` odd | 1, 2, 3 | `K_2` | 2 | `N = 3` | -/

namespace KagomeFront

open Pic Cost

namespace Board

/-- the front goes on by `m` edges of the plan -/
def go (B : Board) (m : ℕ) (h : B.o + m < B.n) : Board :=
  { B with o := B.o + m, a_le := B.a_le.trans (Nat.le_add_right _ _), o_lt := h, right := fun k hk => B.right k ((Nat.le_add_right _ _).trans hk) }

variable {B : Board} {m : ℕ}

theorem go_lt (rm : 9 ≤ B.rr) (m2 : m ≤ 2) : B.o + m < B.n := by
  obtain ⟨z, z1, z2, -, z4, -⟩ := B.corner
  omega

theorem go_ahead (m1 : 1 ≤ m) (m2 : m ≤ 2) (h : B.o + m < B.n) : Ahead B (B.go m h) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, (by change B.o < B.o + m; omega), (by change B.o + m ≤ _; omega)⟩

/-- **(U3)** -/
theorem Fine.go (F : B.Fine) (rm : 9 ≤ B.rr) (m2 : m ≤ 2) (h : B.o + m < B.n) : (B.go m h).Fine where
  a_lt := by have := F.a_lt; change B.a < B.o + m; omega
  deep := F.deep
  far i hi := by
    have hi : i < B.o + m := hi
    change advance B.g (B.Γ.p i) + 8 ≤ advance B.g (B.Γ.p B.n)
    have tp := B.le_top B.a_le le_rfl
    have rr : B.rr = advance B.g (B.Γ.p B.n) - B.top := rfl
    rcases Nat.lt_or_ge i B.o with c | c
    · exact F.far i c
    · obtain rfl | rfl : i = B.o ∨ i = B.o + 1 := by omega
      · omega
      · have a1 := VirtualPlan.advance_step' B.Γ B.g B.o_lt
        have a2 := adv_le_one B.g (B.Γ.D B.o)
        omega
  turns k h1 h2 := by
    have h2 : k + 1 ≤ B.o + m := h2
    change B.Γ.D (k + 1) = B.Γ.D k ∨ B.Γ.D (k + 1) = B.Γ.D k - 1 ∨ B.Γ.D (k + 1) = B.Γ.D k + 1 ∨ B.Γ.D (k + 1) = B.Γ.D k + 2
    rcases Nat.lt_or_ge k B.o with c | c
    · exact F.turns k h1 c
    · rcases B.right k c (by omega) with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
  two := F.two
  ends_ := F.ends_
  ends_ne := F.ends_ne

/-! ## The rays that are left -/

theorem cut_dirs (m q : ℕ) (l : List ℕ) (t : ℕ) : (dirs 0 ((m + q) :: l)).getD (m + t) 0 = (dirs 0 (q :: l)).getD t 0 := by
  change (List.replicate (m + q) 0 ++ dirs (0 - 1) l).getD (m + t) 0 = (List.replicate q 0 ++ dirs (0 - 1) l).getD t 0
  rw [List.replicate_add, List.append_assoc, List.getD_append_right _ _ _ _ (by rw [List.length_replicate]; omega), List.length_replicate, Nat.add_sub_cancel_left]

theorem next_dirs (l : List ℕ) {t : ℕ} (h : t < l.sum) : (dirs 0 (1 :: l)).getD (1 + t) 0 = -1 + (dirs 0 l).getD t 0 := by
  change (List.replicate 1 0 ++ dirs (0 - 1) l).getD (1 + t) 0 = _
  rw [List.getD_append_right _ _ _ _ (by rw [List.length_replicate]; omega), List.length_replicate, Nat.add_sub_cancel_left, show (0 : ℤ) - 1 = -1 + 0 by ring, dirs_off l (-1) 0 t h]

/-- the same ray goes on -/
theorem rays_go {q : ℕ} {l : List ℕ} (hq : 1 ≤ q) (h : B.o + m < B.n) (hl : B.Rays ((m + q) :: l)) : (B.go m h).Rays (q :: l) ∧ B.Γ.D (B.o + m) = B.Γ.D B.o := by
  have ln := hl.1
  rw [dirs_sum, List.sum_cons] at ln
  have h0 := hl.2 m (by omega)
  have c := cut_dirs m q l 0
  rw [Nat.add_zero, (head_dirs (l := q :: l) hq 0).2] at c
  rw [c, add_zero] at h0
  refine ⟨⟨?_, fun t ht => ?_⟩, h0⟩
  · rw [dirs_sum, List.sum_cons]; change _ = B.n - (B.o + m); omega
  · have ht : t < B.n - (B.o + m) := ht
    change B.Γ.D (B.o + m + t) = B.Γ.D (B.o + m) + _
    rw [Nat.add_assoc, hl.2 (m + t) (by omega), cut_dirs, h0]

/-- the next ray begins -/
theorem rays_next {l : List ℕ} (hq : 1 ≤ l.headD 0) (h : B.o + 1 < B.n) (hl : B.Rays (1 :: l)) : (B.go 1 h).Rays l ∧ B.Γ.D (B.o + 1) = B.Γ.D B.o - 1 := by
  have ln := hl.1
  rw [dirs_sum, List.sum_cons] at ln
  have h0 := hl.2 1 (by omega)
  have c := next_dirs l (t := 0) (by omega)
  rw [Nat.add_zero, (head_dirs hq 0).2] at c
  rw [c] at h0
  refine ⟨⟨?_, fun t ht => ?_⟩, by omega⟩
  · rw [dirs_sum]; change _ = B.n - (B.o + 1); omega
  · have ht : t < B.n - (B.o + 1) := ht
    change B.Γ.D (B.o + 1 + t) = B.Γ.D (B.o + 1) + _
    rw [Nat.add_assoc, hl.2 (1 + t) (by omega), next_dirs l (by omega), h0]; ring

/-! ## The class of the present ray -/

theorem back_go (h : B.o + m < B.n) (st : ∀ t, t ≤ m → B.Γ.D (B.o + t) = B.Γ.D B.o) (j : ℕ) : (B.go m h).back j = if j < m then 0 else B.back (j - m) := by
  change B.Γ.D (B.o + m - 1 - j) - B.Γ.D (B.o + m) = _
  rw [st m le_rfl]
  split_ifs with c
  · rw [show B.o + m - 1 - j = B.o + (m - 1 - j) by omega, st _ (by omega)]; ring
  · change _ = B.Γ.D (B.o - 1 - (j - m)) - B.Γ.D B.o
    rw [show B.o + m - 1 - j = B.o - 1 - (j - m) by omega]

theorem kind_go {T N : ℕ} (h : B.o + m < B.n) (st : ∀ t, t ≤ m → B.Γ.D (B.o + t) = B.Γ.D B.o) (K : B.Kind T N) : (B.go m h).Kind T (min (N + m) 3) := by
  have ao := B.a_le
  rcases K with ⟨r, hr, C⟩ | ⟨h1, h2, h3⟩
  · left
    have e : (B.go m h).back (r + m) = B.back r := by rw [back_go h st, if_neg (by omega), Nat.add_sub_cancel]
    refine ⟨r + m, (by change r + m < B.o + m - B.a; omega), ⟨fun j hj => ?_, by rw [e]; exact C.corner, by have := C.N; omega, by rw [e]; exact C.T⟩⟩
    rw [back_go h st]
    split_ifs with c
    · rfl
    · exact C.straight _ (by omega)
  · right
    refine ⟨fun j hj => ?_, h2, (by change _ = min (B.o + m - B.a) 3; omega)⟩
    have hj : j < B.o + m - B.a := hj
    rw [back_go h st]
    split_ifs with c
    · rfl
    · exact h1 _ (by omega)

theorem kind_next (h : B.o + 1 < B.n) (st : B.Γ.D (B.o + 1) = B.Γ.D B.o - 1) : (B.go 1 h).Kind 1 0 := by
  have ao := B.a_le
  have e : (B.go 1 h).back 0 = 1 := by
    change B.Γ.D (B.o + 1 - 1 - 0) - B.Γ.D (B.o + 1) = 1
    rw [show B.o + 1 - 1 - 0 = B.o by omega, st]; ring
  exact Or.inl ⟨0, (by change 0 < B.o + 1 - B.a; omega), ⟨fun j h => absurd h (by omega), by rw [e]; decide, rfl, by rw [e]; rfl⟩⟩

/-- the invariant of the walk between two units, with its plan and its class -/
structure Sound (B : Board) (l : List ℕ) (T N : ℕ) : Prop where
  fine : B.Fine
  rays : B.Rays l
  pos : ∀ q ∈ l, 1 ≤ q
  pos' : ∀ q ∈ l.tail, 2 ≤ q
  kind : B.Kind T N
  /-- parity: a ray of which one edge is cut has an odd number of edges left, if it is not the last one -/
  odd : N = 1 → l.tail ≠ [] → l.headD 0 % 2 = 1

/-! ## The costs -/

theorem old_one (L T N : ℕ) : oldCost ⟨true, [L], 0⟩ T N = if N = 0 then lray wA T L else ltail wA T L N := by simp [oldCost, Beg.lone, restCost]
theorem old_more (L L' T N : ℕ) (l : List ℕ) : oldCost ⟨true, L :: L' :: l, 0⟩ T N = (if N = 0 then ray wA T L else tip wA T N L) + restCost true 0 (L' :: l) := by simp [oldCost, Beg.lone]
theorem unit_one (L N : ℕ) : unitK ⟨true, [L], 0⟩ N = if N = 0 then 0 else 2 := by simp [unitK, Beg.lone]
theorem unit_more (L L' N : ℕ) (l : List ℕ) : unitK ⟨true, L :: L' :: l, 0⟩ N = if N = 0 then (if L % 2 = 1 then 1 else 0) else if L % 2 = 1 then 2 else 3 := by simp [unitK, Beg.lone]
theorem lone_more (L L' : ℕ) (l : List ℕ) : Beg.lone ⟨true, L :: L' :: l, 0⟩ = false := by simp [Beg.lone]

/-- the next ray, from its right corner -/
theorem old_next (L : ℕ) (l : List ℕ) : oldCost ⟨true, L :: l, 0⟩ 1 0 = restCost true 0 (L :: l) := by
  cases l with
  | nil => rw [old_one, if_pos rfl]; rfl
  | cons L' l => rw [old_more, if_pos rfl]; rfl

/-- **A completed unit**: the board is again `Sound`, and the cost of the plan has fallen by the cost of the unit. -/
theorem Sound.success {l : List ℕ} {T N : ℕ} (S : B.Sound l T N) (rm : 9 ≤ B.rr) : ∃ (m : ℕ) (h : B.o + m < B.n) (l' : List ℕ) (T' N' : ℕ), 1 ≤ m ∧ m ≤ 2 ∧ (B.go m h).Sound l' T' N' ∧
    oldCost ⟨true, l', 0⟩ T' N' + H wA (unitK ⟨true, l, 0⟩ N) T N (if Beg.lone ⟨true, l, 0⟩ then 4 else l.headD 0 - 1) = oldCost ⟨true, l, 0⟩ T N ∧ (N ≠ 0 → l.tail = [] → m = 2) := by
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
      rw [old_one, old_one, unit_one, if_pos rfl, if_pos rfl, if_neg (by omega)]
      change ltail wA T q 1 + H wA 0 T 0 4 = H wA 0 T 0 4 + ltail wA T (1 + q - 1) 1
      rw [Nat.add_sub_cancel_left, Nat.add_comm]
    · obtain ⟨q, rfl⟩ : ∃ q, L = 2 + q := ⟨L - 2, by omega⟩
      obtain ⟨h, S'⟩ := same 2 q [] rfl (by omega) (by omega) le_rfl (fun _ k => absurd rfl k)
      refine ⟨2, h, _, _, _, by omega, le_rfl, S', ?_, fun _ _ => rfl⟩
      rw [old_one, old_one, unit_one, if_neg (show ¬ min (N + 2) 3 = 0 by omega), if_neg (show ¬ N = 0 by omega), if_neg (show ¬ N = 0 by omega), Nat.add_comm 2 q]
      change ltail wA T q (min (N + 2) 3) + H wA 2 T N 4 = H wA 2 T N 4 + ltail wA T q (N + 2)
      rw [ltail_n T q (min (N + 2) 3) (N + 2) (by omega) (by omega), Nat.add_comm]
  · have L1 := h1 L List.mem_cons_self
    have hd : (L :: L' :: r).headD 0 - 1 = L - 1 := rfl
    rw [old_more, unit_more, lone_more, hd]
    simp only [Bool.false_eq_true, if_false]
    by_cases one : L = 1
    · -- the ray is completed, with the overshoot
      subst one
      have h := go_lt rm (show 1 ≤ 2 by omega)
      have hq : 1 ≤ (L' :: r).headD 0 := h1 L' (by simp)
      obtain ⟨R, e⟩ := rays_next hq h hl
      refine ⟨1, h, L' :: r, 1, 0, le_rfl, by omega, ⟨F.go rm (by omega) h, R, fun x hx => h1 x (List.mem_cons_of_mem _ hx), fun x hx => h2 x (List.mem_of_mem_tail hx), kind_next h e, fun k => absurd k (by omega)⟩, ?_, fun _ k => absurd k (by simp)⟩
      rw [old_next, Nat.add_comm]
      congr 1
      rcases Nat.eq_zero_or_pos N with rfl | n0
      · simp [ray, tail]
      · rw [if_neg (show ¬ N = 0 by omega), if_neg (show ¬ N = 0 by omega)]; simp [tip, tail]
    · rcases Nat.mod_two_eq_zero_or_one L with ev | ev
      · obtain ⟨q, rfl⟩ : ∃ q, L = 1 + q := ⟨L - 1, by omega⟩
        obtain ⟨h, S'⟩ := same 1 q (L' :: r) rfl (by omega) le_rfl (by omega) (fun _ _ => by omega)
        refine ⟨1, h, _, _, _, le_rfl, by omega, S', ?_, fun _ k => absurd k (by simp)⟩
        have t1 : ∀ n, tip wA T n q = tail wA T (q + 1) n := fun n => by unfold tip; rw [if_neg (by omega)]
        rw [old_more, if_neg (show ¬ min (N + 1) 3 = 0 by omega), t1, if_neg (show ¬ (1 + q) % 2 = 1 by omega), if_neg (show ¬ (1 + q) % 2 = 1 by omega), Nat.add_comm 1 q]
        rcases Nat.eq_zero_or_pos N with rfl | n0
        · rw [if_pos rfl, if_pos rfl]
          unfold ray
          rw [if_pos (by omega)]
          change tail wA T (q + 1) 1 + _ + _ = _
          ring
        · have n1 : N ≠ 1 := fun k => by have := od k (by simp); simp at this; omega
          rw [if_neg (show ¬ N = 0 by omega), if_neg (show ¬ N = 0 by omega)]
          unfold tip
          rw [if_pos (by omega), tail_n T (q + 1) (min (N + 1) 3) (N + 1) (by omega) (by omega)]
          ring
      · obtain ⟨q, rfl⟩ : ∃ q, L = 2 + q := ⟨L - 2, by omega⟩
        obtain ⟨h, S'⟩ := same 2 q (L' :: r) rfl (by omega) (by omega) le_rfl (fun _ _ => by omega)
        refine ⟨2, h, _, _, _, by omega, le_rfl, S', ?_, fun _ k => absurd k (by simp)⟩
        have t1 : ∀ n, tip wA T n q = tail wA T (q + 1) n := fun n => by unfold tip; rw [if_neg (by omega)]
        rw [old_more, if_neg (show ¬ min (N + 2) 3 = 0 by omega), t1, if_pos ev, if_pos ev, Nat.add_comm 2 q]
        rcases Nat.eq_zero_or_pos N with rfl | n0
        · rw [if_pos rfl, if_pos rfl]
          unfold ray
          rw [if_neg (by omega)]
          change tail wA T (q + 1) 2 + _ + _ = H wA 1 T 0 (q + 2 - 1) + tail wA T (q + 1) 2 + _
          ring
        · rw [if_neg (show ¬ N = 0 by omega), if_neg (show ¬ N = 0 by omega)]
          unfold tip
          rw [if_neg (by omega)]
          change _ = H wA 2 T N (q + 1) + tail wA T (q + 1) (N + 2) + _
          rw [tail_n T (q + 1) (min (N + 2) 3) (N + 2) (by omega) (by omega)]
          change _ + _ + H wA 2 T N (q + 1) = _
          ring

end Board

end KagomeFront
