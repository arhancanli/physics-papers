/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.TurnedSound
import KagomeFront.LeftA

/-! # Step (b) for the law of line A, the cost included

`old_le`: a plan costs at most `616177` for every edge and six such units more for every ray.  So after a raise the plan `l'` of `ready_sound` costs at most `616177 (n' - o') + 6 * 616177 e + K`: it has at most `e` rays, or one.
`turned_law`: in every state of the law `lawS` in which the raise is due there is a next state with `TurnMove`; this is `TurnedA` (LeftA). -/

namespace KagomeFront

open Pic Cost

/-! ## Upper bounds of the costs -/

theorem H2_up : ∀ T < 2, ∀ n < 4, H wA 2 T n 4 + (3 - min (n + 2) 3) * 100000 ≤ 1232354 + (3 - n) * 100000 ∧ H wA 2 T n 2 ≤ 1517360 := by decide +kernel

theorem H2_far {T : ℕ} (hT : T < 2) (n : ℕ) {k : ℕ} (hk : 4 ≤ k) : H wA 2 T n k + (3 - min (n + 2) 3) * 100000 ≤ 1232354 + (3 - min n 3) * 100000 := by
  have a := (H2_up T hT (min n 3) (by omega)).1
  have e : H wA 2 T (min n 3) 4 = H wA 2 T n k := by
    unfold H
    rw [show min (min n 3) 3 = min n 3 by omega, show min 4 4 / 2 = min k 4 / 2 by omega]
  rwa [e, show min (min n 3 + 2) 3 = min (n + 2) 3 by omega] at a

theorem H2_mid {T : ℕ} (hT : T < 2) (n : ℕ) {k : ℕ} (h2 : 2 ≤ k) (h4 : k < 4) : H wA 2 T n k ≤ 1517360 := by
  have a := (H2_up T hT (min n 3) (by omega)).2
  have e : H wA 2 T (min n 3) 2 = H wA 2 T n k := by
    unfold H
    rw [show min (min n 3) 3 = min n 3 by omega, show min 2 4 / 2 = min k 4 / 2 by omega]
  rwa [e] at a

theorem tail_up {T : ℕ} (hT : T < 2) : ∀ (r n : ℕ), tail wA T r n ≤ 616177 * r + 2 * 616177 + (3 - min n 3) * 100000
  | 0, n => by simp [tail]
  | 1, n => by simp [tail]
  | 2, n => by
    have a := H_small 2 T n 0
    simp only [tail]; omega
  | 3, n => by
    have a := H_small 2 T n 1
    simp only [tail]; omega
  | 4, n => by
    have a := H2_mid hT n (k := 2) (by omega) (by omega)
    have b := H_small 2 T (n + 2) 0
    simp only [tail]; omega
  | 5, n => by
    have a := H2_mid hT n (k := 3) (by omega) (by omega)
    have b := H_small 2 T (n + 2) 1
    simp only [tail]; omega
  | r + 6, n => by
    have a := H2_far hT n (k := r + 4) (by omega)
    have b := tail_up hT (r + 4) (n + 2)
    change H wA 2 T n (r + 4) + tail wA T (r + 4) (n + 2) ≤ _
    omega

theorem ltail_up {T : ℕ} (hT : T < 2) : ∀ (r n : ℕ), ltail wA T r n ≤ 616177 * r + 616177 + (3 - min n 3) * 100000
  | 0, n => by simp [ltail]
  | 1, n => by
    have a := H2_far hT n (k := 4) le_rfl
    simp only [ltail]; omega
  | r + 2, n => by
    have a := H2_far hT n (k := 4) le_rfl
    have b := ltail_up hT r (n + 2)
    change H wA 2 T n 4 + ltail wA T r (n + 2) ≤ _
    omega

theorem ray_up {T : ℕ} (hT : T < 2) (L : ℕ) : ray wA T L ≤ 616177 * L + 6 * 616177 := by
  unfold ray
  split_ifs with h
  · have a := H_small 0 T 0 (L - 1); have b := tail_up hT L 1; omega
  · have a := H_small 1 T 0 (L - 1); have b := tail_up hT (L - 1) 2; omega

theorem tip_up {T : ℕ} (hT : T < 2) (N L : ℕ) : tip wA T N L ≤ 616177 * L + 6 * 616177 := by
  unfold tip
  split_ifs with h
  · have a := H_small 3 T N (L - 1); have b := tail_up hT L (N + 1); omega
  · have b := tail_up hT (L + 1) N; omega

theorem lray_up {T : ℕ} (hT : T < 2) (L : ℕ) : lray wA T L ≤ 616177 * L + 6 * 616177 := by
  have a := H_small 0 T 0 4; have b := ltail_up hT (L - 1) 1
  unfold lray; omega

theorem rest_up : ∀ l : List ℕ, restCost true 0 l ≤ 616177 * l.sum + 6 * 616177 * l.length
  | [] => by simp [restCost]
  | L :: R => by
    by_cases hR : R = []
    · subst hR
      rw [rest_one, b0, run_false]
      have a : X wA true 1 L ≤ 616177 * L + 6 * 616177 := lray_up (T := 1) (by omega) L
      simpa using a
    · have a : X wA false 1 L ≤ 616177 * L + 6 * 616177 := ray_up (T := 1) (by omega) L
      have b := rest_up R
      rw [rest_cons hR, b0, run_false, Nat.zero_sub, List.sum_cons, List.length_cons]
      omega

/-- **A plan costs at most `616177` for every edge and six units more for every ray.** -/
theorem old_le {l : List ℕ} {T : ℕ} (hT : T < 2) (N : ℕ) : oldCost ⟨true, l, 0⟩ T N ≤ 616177 * l.sum + 6 * 616177 * l.length := by
  rcases l with _ | ⟨L, _ | ⟨L', r⟩⟩
  · simp [oldCost]
  · rw [Board.old_one, List.sum_singleton, List.length_singleton]
    split_ifs with h
    · have := lray_up hT L; omega
    · have := ltail_up hT L N; omega
  · rw [Board.old_more, List.sum_cons, List.length_cons]
    have b := rest_up (L' :: r)
    split_ifs with h
    · have := ray_up hT L; omega
    · have := tip_up hT N L; omega

/-! ## The plan of the new board -/

/-- at most two rays if all edges behind the first one have the final direction -/
theorem Board.two_rays {B : Board} {l : List ℕ} (Ry : B.Rays l) (pos : ∀ q ∈ l, 1 ≤ q) (h : ∀ k, B.o + 1 ≤ k → k < B.n → B.Γ.D k = B.g) : l.length ≤ 2 := by
  have ln := Ry.1
  have on := B.o_lt
  have ls := List.length_le_sum_of_one_le l pos
  have ds := dirs_sum l 0
  rcases Nat.lt_or_ge (B.o + 1) B.n with n2 | n2
  · have ne : l ≠ [] := by rintro rfl; rw [List.sum_nil] at ds; omega
    have f := dirs_last l 0 ne pos
    rw [ln] at f
    have e := Ry.2 (B.n - B.o - 1) (by omega)
    rw [show B.o + (B.n - B.o - 1) = B.n - 1 by omega, B.last (B.n - 1) (by omega), f] at e
    have g := h (B.o + 1) le_rfl n2
    rcases B.right B.o le_rfl n2 with r | r <;> omega
  · omega

/-- the chain read backwards: equal directions give equal nodes -/
theorem Walk.back_nodes {n n' : ℕ} {P : Walk n} {P' : Walk n'} {y y' m : ℕ} (hy : y ≤ n) (hy' : y' ≤ n') (m1 : m ≤ y) (m2 : m ≤ y') (h : P'.p y' = P.p y) (D : ∀ j, j < m → P'.D (y' - 1 - j) = P.D (y - 1 - j)) :
    ∀ j, j ≤ m → P'.p (y' - j) = P.p (y - j)
  | 0, _ => h
  | j + 1, hj => by
    have a := Walk.back_nodes hy hy' m1 m2 h D j (by omega)
    have s := P.step (y - 1 - j) (by omega)
    have s' := P'.step (y' - 1 - j) (by omega)
    rw [show y - 1 - j + 1 = y - j by omega] at s
    rw [show y' - 1 - j + 1 = y' - j by omega, D j (by omega)] at s'
    rw [show y - (j + 1) = y - 1 - j by omega, show y' - (j + 1) = y' - 1 - j by omega]
    exact add_right_cancel ((s'.symm.trans a).trans s)

/-- **Step (b) for the law of line A**: if the raise is due there is a next state. -/
theorem turned_law {c : Params} {K Kf : ℝ} (Rm : Room c K Kf) (hη : c.η = 616177) (hK : 14 * 616177 ≤ K) (K3 : 0 ≤ c.K₃) (hf : K ≤ c.η * Kf) (h2 : 8 + K ≤ c.K₂) {ι : Type*} [Fintype ι]
    (C : Coins (State c K Kf (lawS c.n)) ι) {s : State c K Kf (lawS c.n)} (h4 : s.ph ≤ 4) (ns : ¬ s.start) (tn : s.turn) (sf : (ruleOf C).safe c s) (R : Round s) (S : (ruleOf C).Sector c s) (d : Due s) :
    ∃ t : State c K Kf (lawS c.n), TurnMove s t := by
  obtain ⟨E, U, Sm, tu, l, T, N, So, -⟩ := s.legal.2 ns (by omega)
  have rd := (tu.1 tn).2.2
  obtain ⟨B', tag', e, y, F', g', en, last', tg, BB, ⟨o1, o2, yn, dn, last, he, fr, m, m0, m1, m2, mD⟩, H⟩ :=
    ready_move Rm K3 hf (K' := 6 * 616177) (by norm_num) (by rw [hη]; norm_num; linarith) h4 tn ns sf S R d E U So.fine rd
  obtain ⟨l', T', N', a1, a2, a3, a4, a5, a6, a7⟩ := Board.turn_rays So.rays So.pos So.pos' So.kind So.odd g' en last' dn yn last he m0 m1 m2 mD
  have nl : ¬ 2 * av (B'.g - 1) (B'.Γ.p B'.o) ≤ av B'.g (B'.Γ.p B'.o) := by
    rw [fr, g', show s.B.g + 1 - 1 = s.B.g by ring]; exact not_late Rm (by omega) S o1 o2
  have on := B'.o_lt
  have so := s.B.o_lt
  have am := F'.a_lt
  have hT : T' < 2 := by have := a4.small.1; omega
  have ln := a1.1
  rw [dirs_sum] at ln
  have cn : ((B'.n - B'.o : ℕ) : ℝ) = (B'.n : ℝ) - B'.o := by rw [Nat.cast_sub on.le]
  -- the cost
  have up := old_le (l := l') hT N'
  rw [ln] at up
  have few : l'.length ≤ e + 1 := by
    rcases Nat.eq_zero_or_pos e with e0 | e0
    · rw [a6 e0]; simp
    · obtain ⟨r, L, q, r1, r2, r3⟩ := a7 e0
      have := List.length_le_sum_of_one_le (r ++ [L]) (fun x hx => So.pos x (by rw [r1]; exact List.mem_append_left _ hx))
      rw [List.length_append, List.sum_append, List.length_singleton, List.sum_singleton] at this
      rw [r2, List.length_append, List.length_singleton]; omega
  clear a7
  have up1 : (oldCost ⟨true, l', 0⟩ T' N' : ℕ) ≤ 616177 * (B'.n - B'.o) + 6 * 616177 * (e + 1) := le_trans up (Nat.add_le_add_left (Nat.mul_le_mul_left _ few) _)
  have up1 : ((oldCost ⟨true, l', 0⟩ T' N' : ℕ) : ℝ) ≤ 616177 * ((B'.n - B'.o : ℕ) : ℝ) + 6 * 616177 * ((e : ℝ) + 1) := by exact_mod_cast up1
  -- the chain
  have nodes := Walk.back_nodes (P := s.B.Γ) (P' := B'.Γ) (y := y) (y' := B'.o) (m := m) (by omega) on.le (by omega) (by omega) fr mD
  have Sm' : B'.Small c.n := by
    refine ⟨fun i i1 i2 j => ?_, fun j => ?_⟩
    · have := nodes (B'.o - i) (by omega)
      rw [show B'.o - (B'.o - i) = i by omega] at this
      rw [this]; exact Sm.chain _ (by omega) (by omega) j
    · rw [fr]
      rcases Nat.lt_or_ge y s.B.o with q | q
      · have := Sm.chain y (by omega) q j; linarith
      · rw [show y = s.B.o by omega]; exact Sm.front j
  have v1 : c.η * ((B'.n : ℝ) - B'.o) ≤ ((oldCost ⟨true, l', 0⟩ T' N' : ℕ) : ℝ) + K := by
    have a := old_ge ⟨true, l', 0⟩ (T := T') (N := N') a4.small.1 a3
    have a : (616177 : ℝ) * (l'.sum : ℕ) ≤ (oldCost ⟨true, l', 0⟩ T' N' : ℕ) + 14 * 616177 := by exact_mod_cast a
    rw [hη, ← cn, ← ln]; linarith
  have v2 : ((oldCost ⟨true, l', 0⟩ T' N' : ℕ) : ℝ) ≤ c.η * ((B'.n : ℝ) - B'.o) + K + 6 * 616177 * e := by rw [hη, ← cn]; linarith
  have v3 : (∀ k, B'.o + 1 ≤ k → k < B'.n → B'.Γ.D k = B'.g) → ((oldCost ⟨true, l', 0⟩ T' N' : ℕ) : ℝ) ≤ c.η * ((B'.n : ℝ) - B'.o) + K := fun h => by
    have two := Board.two_rays a1 a2 h
    have a := le_trans up (Nat.add_le_add_left (Nat.mul_le_mul_left (6 * 616177) two) _)
    have a : ((oldCost ⟨true, l', 0⟩ T' N' : ℕ) : ℝ) ≤ 616177 * ((B'.n - B'.o : ℕ) : ℝ) + 6 * 616177 * 2 := by exact_mod_cast a
    rw [hη, ← cn]; linarith
  have leg : (lawS c.n).legal (s.ph + 1) (s.clock + 1) False False False ((oldCost ⟨true, l', 0⟩ T' N' : ℕ) : ℝ) B' tag' () :=
    ⟨fun h => by first | exact h.elim | exact h.elim False.elim (fun h => absurd h (Nat.succ_ne_zero _)), fun _ _ => ⟨tg, BB, Sm', ⟨fun h => h.elim, fun h => h.1⟩, l', T', N', ⟨F', a1, a2, a3, a4, a5⟩, rfl⟩⟩
  obtain ⟨t, M, -⟩ := H _ False () v1 v2 v3 (iff_of_false id nl) leg
  exact ⟨t, M⟩

/-- **`TurnedA`** (LeftA): the constants are those of `Room`, `K` at least fourteen edges, `K <= η Kf`, `8 + K <= K_2` -/
theorem turned_a {c : Params} {K Kf : ℝ} (Rm : Room c K Kf) (hη : c.η = 616177) (hK : 14 * 616177 ≤ K) (K3 : 0 ≤ c.K₃) (hf : K ≤ c.η * Kf) (h2 : 8 + K ≤ c.K₂) (ι : Type) [Fintype ι] : TurnedA c K Kf ι :=
  fun C s h4 ns _ tn sf R S d => by
    obtain ⟨t, M⟩ := turned_law Rm hη hK K3 hf h2 C h4 ns tn sf R S d
    exact ⟨{ C with next := fun _ _ => t }, fun _ => M⟩

end KagomeFront
