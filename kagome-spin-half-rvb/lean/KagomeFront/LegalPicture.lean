/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LegalLost
import KagomeFront.LegalMotion

/-! # From the plan of a picture to a legal plan on the board

`Board.Loss.first`: the plan of the picture (`Pic.Plan`), moved to the board, gives a legal plan at the front `o + i / 3`, for all six steps.  `legalise`: **Lemmas 7.3 and 7.4 between boards**, without a
hypothesis besides `Board.Loss`.

The table of all cases.  Start: `kd = 0` a node of the chain; `kd = 1` straight on at a tip; `kd = 2` the corner of the shield.  A plan can start at the front itself only with `kd = 2`, `N = 0`, since the front is
dead for every step (`dead_front`): then the dead nodes next to the front are the last node of the chain or in the directions `1, 0, -1` (`dead_rim`).  Steps `i ≥ 3`: the picture has its front one edge back; all that
is needed at the board's front follows since the nodes `(1, 0)` and `(2, 0)` are dead (`dead_ahead`, `Full.front`), also if the first ray has one edge only and `(2, 0)` is the end of its overshoot. -/

namespace KagomeFront

open Cost Pic

/-! ## The dead nodes near the front -/

theorem dead_front : ∀ c < 4, ∀ i < 6, Pic.dead c i (0, 0) = true := by decide
theorem dead_ahead : ∀ c < 4, ∀ i < 6, Pic.dead c i ((0, 0) + u 0) = true ∧ Pic.dead c i ((0, 0) + u (0 + 1)) = true ∧ (3 ≤ i → Pic.dead c i ((0, 0) + u 0 + u 0) = true) := by decide
theorem dead_rim : ∀ i < 6, Pic.dead 0 i ((0, 0) + u 2) = false ∧ Pic.dead 0 i ((0, 0) + u 3) = false := by decide

/-! ## Nodes and costs of the plan -/

theorem node_tail : ∀ (ds : List ℤ) (P : ℤ × ℤ) (t : ℕ), 1 ≤ t → t ≤ ds.length → node P ds t ∈ (nodes P ds).tail
  | [], _, t, h1, h2 => by rw [List.length_nil] at h2; omega
  | _ :: _, _, 0, h1, _ => absurd h1 (by omega)
  | d :: ds, P, t + 1, _, h2 => mem_nodes ds (P + u d) t (by rw [List.length_cons] at h2; omega)

theorem new_eq (kd L : ℕ) (r : List ℕ) : newCost kd true 0 (L :: r) = firstCost kd r.isEmpty L + restCost true 0 r := by
  change runCost ((0 : ℕ) == 1) (firstCost kd (true && r.isEmpty)) L + restCost true (0 - 1) r = _
  rw [b0, run_false, Bool.true_and, Nat.zero_sub]

theorem plan_as (z : Fin 6) (L : ℕ) : ∀ r : List ℕ, plan wA z L r = X wA r.isEmpty z L + restCost true 0 r
  | [] => rfl
  | p :: r => by change X wA false z L + rest wA (p :: r) = X wA false z L + restCost true 0 (p :: r); rw [rest_old]

theorem first_other {kd : ℕ} (h : kd ≠ 1) (l : Bool) (L : ℕ) : firstCost kd l L = X wA l 0 L := by unfold firstCost; rw [if_neg h]

theorem first_tip (l : Bool) (L : ℕ) (z : Fin 6) (hz : 2 ≤ z.val) : X wA l z L ≤ firstCost 1 l L := by
  have h : ∀ z : Fin 6, 2 ≤ z.val → z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by decide
  unfold firstCost
  rw [if_pos rfl]
  rcases h z hz with rfl | rfl | rfl | rfl
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem new_ge (kd L : ℕ) {r : List ℕ} (h : ∀ q ∈ r, 2 ≤ q) : 616177 * (L + r.sum) ≤ firstCost kd r.isEmpty L + restCost true 0 r + 14 * 616177 := by
  have h1 := restCost_ge true r h
  have h2 : 616177 * L ≤ firstCost kd r.isEmpty L + 7 * 616177 := by
    by_cases hk : kd = 1
    · subst hk
      have a1 := first_tip r.isEmpty L 2 (by decide)
      have a2 := per_ge (f := X wA r.isEmpty 2) (fun L hL => per perA r.isEmpty 2 hL) L
      omega
    · rw [first_other hk]
      exact per_ge (f := X wA r.isEmpty 0) (fun L hL => per perA r.isEmpty 0 hL) L
  omega

/-! ## The chain, seen from the front -/

namespace Board

theorem fin_back (B : Board) {j : ℕ} (h : j < B.o) : B.turned.fin (B.o - (j + 1)) = nd B.back j + u (B.back j) := by
  unfold Walk.fin
  rw [show B.o - (j + 1) + 1 = B.o - j by omega, ← nd_turned B j (by omega), ← back_turned B h]

/-- a ray that began with a right corner at the front itself -/
theorem Kind.front {B : Board} {T N : ℕ} (K : B.Kind T N) (ao : B.a < B.o) (hT : T = 1) (hN : N = 0) : B.back 0 = 1 := by
  rcases K with ⟨r, -, K⟩ | ⟨-, -, h⟩
  · have h1 := K.N
    obtain rfl : r = 0 := by omega
    have h2 := K.T
    by_contra h
    rw [if_neg h] at h2; omega
  · omega

/-- **The plan of the picture leads to a legal plan on the board.** -/
theorem Loss.first {B : Board} {l : List ℕ} {T N i x : ℕ} (H : B.Loss (20 * 616177) l T N i x) : Done1 B.Γ B.g B.a (B.o + i / 3) (B.dead T N i) 1 wA (x + allow) := by
  have L1 := H.lost
  have F := H.fine
  have i6 := H.step
  have ao := F.a_lt
  have on := B.o_lt
  obtain ⟨m, kd, P, d, R, K, hm, pl⟩ := H.picture
  obtain ⟨hT, hN⟩ := K.small
  have c4 : (if T = 1 then N else 3) < 4 := by split_ifs <;> omega
  obtain ⟨q₀, r, rfl⟩ : ∃ q₀ r, R = q₀ :: r := by
    cases R with
    | nil => exact absurd pl.first (by simp)
    | cons q r => exact ⟨q, r, rfl⟩
  have q1 : 1 ≤ q₀ := pl.first
  have big : ∀ q ∈ r, 2 ≤ q := pl.two
  have cost : firstCost kd r.isEmpty q₀ + restCost true 0 r = x := by rw [← new_eq]; exact pl.cost_eq
  have fits : Fits true (dirs 0 l) P (dirs d (q₀ :: r)) := pl.fits
  -- the frame of the pictures
  have M := motion (B.Γ.D B.o) (B.Γ.p B.o) 0
  have C : Carried (fun q => turnV (B.Γ.D B.o) (q - B.Γ.p B.o) + 0) (-(B.Γ.D B.o)) B.Γ B.turned := ⟨fun j => (add_zero _).symm, fun j => sub_eq_add_neg _ _⟩
  have F0 : B.turned.p B.o = (0, 0) := B.turned_front
  have D0 : B.turned.D B.o = 0 := sub_self _
  have pl1 := H.plan.1
  have l0 : 0 < (dirs 0 l).length := by omega
  have L₁ : Lost B.turned B.gt B.a (B.o + i / 3) (fun q => Pic.dead (if T = 1 then N else 3) i q = true) := by
    rw [show B.gt = B.g + -(B.Γ.D B.o) from sub_eq_add_neg _ _]
    exact L1.carry M C (fun q => by change Pic.dead _ i (turnV _ _ + 0) = true ↔ _; rw [add_zero]; rfl)
  obtain ⟨z1, z2, z3⟩ := dead_ahead _ c4 i i6
  have z0 := dead_front _ c4 i i6
  have L₀ : Lost B.turned B.gt B.a B.o (fun q => Pic.dead (if T = 1 then N else 3) i q = true) := by
    rcases (show i / 3 = 0 ∨ i / 3 = 1 by omega) with h | h
    · rw [h] at L₁; exact L₁
    · rw [h] at L₁
      exact L₁.back ao (by rw [F0, D0]; exact z1) (by rw [F0, D0]; exact z2)
  have tip1 : i / 3 = 1 → Pic.dead (if T = 1 then N else 3) i (B.turned.fin B.o) = true := fun h => by
    unfold Walk.fin
    rw [B.turned.step B.o on, F0, D0]; exact z3 (by omega)
  -- where the plan starts, and its cost
  obtain ⟨ex, st, c0, c1⟩ : ∃ ex, (setting H.plan (List.prefix_refl _) l0).Begins (fun q => Pic.dead (if T = 1 then N else 3) i q = true) P d ex ∧ (ex = 0 → Cost.plan wA 0 q₀ r ≤ x) ∧
      (ex = 1 → ∀ z : Fin 6, 2 ≤ z.val → Cost.plan wA z q₀ r ≤ x) := by
    have start : ∀ j, j ≤ m → P = nd B.back j → ∃ k, B.a ≤ k ∧ k ≤ B.o ∧ B.turned.p k = P := fun j j1 j2 => ⟨B.o - j, by omega, by omega, by rw [j2, nd_turned B j (by omega)]⟩
    have co : kd ≠ 1 → Cost.plan wA 0 q₀ r ≤ x := fun h => by rw [plan_as, ← cost, first_other h]
    rcases pl.start with ⟨h, j, j1, j2, -⟩ | ⟨h, j, j1, j2, j3, j4, j5⟩ | ⟨h, -, -, h1, h2, -⟩
    · exact ⟨0, Or.inl ⟨rfl, start j j1 j2⟩, fun _ => co (by omega), fun h => absurd h (by omega)⟩
    · subst h
      have ho : j < B.o := by omega
      have e1 : B.turned.D (B.o - (j + 1) + 1) = out B.back j := by rw [show B.o - (j + 1) + 1 = B.o - j by omega, out_turned B (by omega)]
      have e2 : B.turned.D (B.o - (j + 1)) = B.back j := (back_turned B ho).symm
      refine ⟨1, Or.inr ⟨rfl, fun h => ?_, B.o - (j + 1), by omega, by omega, ?_, ?_, ?_, fun k' k1 k2 k3 h => ?_⟩, fun h => absurd h (by omega), fun _ z hz => ?_⟩
      · have := pl.alive.2 (by omega)
        rw [h] at this; exact absurd this (by decide)
      · change B.turned.D (B.o - (j + 1) + 1) = B.turned.D (B.o - (j + 1)) - 1
        rw [e1, e2]; omega
      · change d = B.turned.D (B.o - (j + 1)); rw [e2]; exact j3
      · change P = B.turned.fin (B.o - (j + 1)); rw [fin_back B ho]; exact j4
      · refine j5 (Or.inr (Or.inr ⟨B.o - (k' + 1), by omega, fun e => ?_, ?_⟩))
        · have k3 : B.turned.D (k' + 1) = B.turned.D k' - 1 := k3
          rw [back_turned B (by omega), out_turned B (by omega), show B.o - (B.o - (k' + 1) + 1) = k' by omega, show B.o - (B.o - (k' + 1)) = k' + 1 by omega] at e
          omega
        · rw [← fin_back B (by omega), show B.o - (B.o - (k' + 1) + 1) = k' by omega]; exact h
      · rw [plan_as, ← cost]; exact Nat.add_le_add_right (first_tip _ _ z hz) _
    · exact ⟨0, Or.inl ⟨rfl, start N h1 h2⟩, fun _ => co (by omega), fun h => absurd h (by omega)⟩
  -- the dead nodes next to the front
  have rim : (setting H.plan (List.prefix_refl _) l0).Rim (fun q => Pic.dead (if T = 1 then N else 3) i q = true) P := by
    by_cases hP : P = (0, 0)
    · left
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
      refine ⟨by change B.turned.D B.o = B.turned.D (B.o - 1) - 1; rw [D0, d1]; rfl, fun e he => ?_⟩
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
    · exact Or.inr ⟨by change Pic.dead _ i (B.turned.p B.o) = true; rw [F0]; exact z0, fun h => hP (h.symm.trans F0)⟩
  -- the plan is short
  have short : ((q₀ + r.sum : ℕ) : ℤ) + 1 + advance B.gt (B.turned.p B.a) + ((0 + 1 : ℕ) : ℤ) < advance B.gt (B.turned.p B.n) := by
    have h1 := new_ge kd q₀ big
    rw [cost] at h1
    have h2 := H.cheap'
    rw [turned_adv, turned_adv]
    generalize r.sum = ρ at h1 ⊢
    push_cast at h2 ⊢
    omega
  have res := (setting H.plan (List.prefix_refl _) l0).done (κ := i / 3) (σ := 0) (by omega) L₀ L₁ tip1 (by omega)
    (fun k k1 k2 k3 j hj h => F.ends_ k k1 (by omega) (fun e => k3 (by change B.Γ.D (k + 1) - _ = B.Γ.D k - _; rw [e])) j hj (M.inj _ _ ((C.p j).symm.trans (h.trans (C.fin M k)))))
    fits q1 big st rim short
    (fun t t1 t2 h => by
      have := pl.alive.1 _ (List.mem_append_left _ (node_tail _ P t t1 (by rw [dirs_sum, List.sum_cons]; exact t2)))
      rw [h] at this; exact absurd this (by decide))
    loopA monoA c0 c1
  -- back to the board
  have C' : Carried (fun q => turnV (-(B.Γ.D B.o)) (q - 0) + B.Γ.p B.o) (- -(B.Γ.D B.o)) B.turned B.Γ :=
    ⟨fun j => by change B.Γ.p j = turnV (-(B.Γ.D B.o)) (turnV (B.Γ.D B.o) (B.Γ.p j - B.Γ.p B.o) - 0) + B.Γ.p B.o; rw [sub_zero, turnV_back, sub_add_cancel],
      fun j => by change B.Γ.D j = B.Γ.D j - B.Γ.D B.o + - -(B.Γ.D B.o); ring⟩
  have res' := Done1.carry (Dead' := B.dead T N i) res (motion (-(B.Γ.D B.o)) 0 (B.Γ.p B.o)) C'
    (fun q => by change Pic.dead _ i (turnV (B.Γ.D B.o) (turnV (-(B.Γ.D B.o)) (q - 0) + B.Γ.p B.o - B.Γ.p B.o)) = true ↔ _; rw [add_sub_cancel_right, sub_zero, turnV_back'])
  rw [show B.gt + - -(B.Γ.D B.o) = B.g by unfold gt; ring] at res'
  exact res'

end Board

theorem first_plan : FirstPlan := ⟨20 * 616177, fun _ _ _ _ _ _ H => ⟨1, H.first⟩⟩

/-- **Lemmas 7.3 and 7.4 between boards.** -/
theorem legalise : Legalise := legalise_of_first first_plan

end KagomeFront
