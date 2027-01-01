/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LeftLoops
import KagomeFront.NewEnds

/-! # No node of the new plan on the old right side (Lemma `left`, part (3)), for the lines A, B, C

`Lf.*`: NewPath.lean once more with `Lf.Full`.  **`legalisesG_left : LegalisesG ℓ QLeft`**: Lemmas 7.3, 7.4 with all that is known of the new plan AND the field `left` of `GeoRest`; no hypothesis but `Full`, `Mono` of the line.
**`legalisesG_five`**: `LegalisesG ℓ QGeo` from five statements. -/

namespace KagomeFront.Lf

open Cost Pic KagomeFront.Board

variable {ℓ : Gen.Line}

namespace Board

/-- **The plan of the picture leads to a legal plan on the board**, for every line. -/
theorem LossG.firstG (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) {B : Board} {l : List ℕ} {T N i x : ℕ} (H : B.LossG ℓ (20 * ℓ.eta) l T N i x) : Done1 B.Γ B.g B.a (B.o + i / 3) (B.dead T N i) 1 ℓ.w (x + ℓ.allow) := by
  have L1 := H.lostG Fl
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
  have cost : Gen.firstCost ℓ kd r.isEmpty q₀ + Gen.restCost ℓ true 0 r = x := by rw [← new_eqG]; exact pl.cost_eq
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
  obtain ⟨ex, st, c0, c1⟩ : ∃ ex, (setting H.plan (List.prefix_refl _) l0).Begins (fun q => Pic.dead (if T = 1 then N else 3) i q = true) P d ex ∧ (ex = 0 → Priced.planP ℓ.w (Gen.price ℓ) 0 q₀ r ≤ x + ℓ.allow) ∧
      (ex = 1 → ∀ z : Fin 6, 2 ≤ z.val → Priced.planP ℓ.w (Gen.price ℓ) z q₀ r ≤ x + ℓ.allow) := by
    have start : ∀ j, j ≤ m → P = nd B.back j → ∃ k, B.a ≤ k ∧ k ≤ B.o ∧ B.turned.p k = P := fun j j1 j2 => ⟨B.o - j, by omega, by omega, by rw [j2, nd_turned B j (by omega)]⟩
    have co : kd ≠ 1 → Priced.planP ℓ.w (Gen.price ℓ) 0 q₀ r ≤ x + ℓ.allow := fun h => price_left h cost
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
      · exact price_tip z hz cost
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
    have h1 := Gen.new_big Fl kd true (R := q₀ :: r) big
    rw [new_eqG, cost, List.sum_cons] at h1
    have h3 := Gen.slack Fl (k := 6) h1 H.cheap'
    rw [turned_adv, turned_adv]
    generalize r.sum = ρ at h3 ⊢
    push_cast at h3 ⊢
    omega
  have res := Setting.doneP (setting H.plan (List.prefix_refl _) l0) (κ := i / 3) (σ := 0) (by omega) L₀ L₁ tip1 (by omega)
    (fun k k1 k2 k3 j hj h => F.ends_ k k1 (by omega) (fun e => k3 (by change B.Γ.D (k + 1) - _ = B.Γ.D k - _; rw [e])) j hj (M.inj _ _ ((C.p j).symm.trans (h.trans (C.fin M k)))))
    fits q1 big st rim short
    (fun t t1 t2 h => by
      have := pl.alive.1 _ (List.mem_append_left _ (node_tail _ P t t1 (by rw [dirs_sum, List.sum_cons]; exact t2)))
      rw [h] at this; exact absurd this (by decide))
    Fl.loop Mo c0 c1
  -- back to the board
  have C' : Carried (fun q => turnV (-(B.Γ.D B.o)) (q - 0) + B.Γ.p B.o) (- -(B.Γ.D B.o)) B.turned B.Γ :=
    ⟨fun j => by change B.Γ.p j = turnV (-(B.Γ.D B.o)) (turnV (B.Γ.D B.o) (B.Γ.p j - B.Γ.p B.o) - 0) + B.Γ.p B.o; rw [sub_zero, turnV_back, sub_add_cancel],
      fun j => by change B.Γ.D j = B.Γ.D j - B.Γ.D B.o + - -(B.Γ.D B.o); ring⟩
  have res' := Done1.carry (Dead' := B.dead T N i) res (motion (-(B.Γ.D B.o)) 0 (B.Γ.p B.o)) C'
    (fun q => by change Pic.dead _ i (turnV (B.Γ.D B.o) (turnV (-(B.Γ.D B.o)) (q - 0) + B.Γ.p B.o - B.Γ.p B.o)) = true ↔ _; rw [add_sub_cancel_right, sub_zero, turnV_back'])
  rw [show B.gt + - -(B.Γ.D B.o) = B.g by unfold gt; ring] at res'
  exact res'

end Board

/-- **The new board of a loss**, `o'`: the front (one edge farther for the second edge of a unit), `Dead`: the dead nodes -/
structure NewPath (B t : Board) (o' σ : ℕ) (Dead : ℤ × ℤ → Prop) (y : ℕ) : Prop where
  lost : Lost B.Γ B.g B.a o' Dead
  g : t.g = B.g
  full : Full B.Γ B.g B.a o' Dead σ t.Γ y
  clean : Clean B.Γ B.a o' t.Γ y
  renew : RenewAt B t y
  /-- to the left at a node, or straight on at a tip and then one more edge straight on -/
  start : (t.o = y ∧ B.Γ.D (y - 1) < t.Γ.D y) ∨ (t.o = y + 1 ∧ B.Γ.D (y - 1) = t.Γ.D y ∧ t.Γ.D (y + 1) = t.Γ.D y)

theorem NewPath.of {B t : Board} {o' σ y m : ℕ} {Dead : ℤ × ℤ → Prop} {w : Walk m} (L : Lost B.Γ B.g B.a o' Dead) (g1 : t.g = B.g) (n1 : t.n = m) (p1 : ∀ i, t.Γ.p i = w.p i) (D1 : ∀ i, t.Γ.D i = w.D i) (F : Full B.Γ B.g B.a o' Dead σ w y)
    (cl : Clean B.Γ B.a o' w y) (R : RenewAt B t y) (s : (t.o = y ∧ B.Γ.D (y - 1) < w.D y) ∨ (t.o = y + 1 ∧ B.Γ.D (y - 1) = w.D y ∧ w.D (y + 1) = w.D y)) : NewPath B t o' σ Dead y := by
  subst n1
  obtain rfl : t.Γ = w := walk_eq p1 D1
  exact ⟨L, g1, F, cl, R, s⟩

theorem Board.Fine.doneQG {Q : Board → List ℕ → Prop} {B : Board} (hB : B.Fine) {o' σ c : ℕ} {Dead : ℤ × ℤ → Prop} (L : Lost B.Γ B.g B.a o' Dead) (o2 : o' ≤ B.o + 1) (H : Done1 B.Γ B.g B.a o' Dead σ ℓ.w c) (hq : ∀ (t : Board) (y : ℕ) (l' : List ℕ), NewPath B t o' σ Dead y → Q t l') : B.NextQG ℓ c Q := by
  obtain ⟨m, w, y, F, cl, ⟨lf, b, l, A, big, co⟩ | ⟨e, q, l, A, q1, big, co⟩⟩ := H
  · obtain ⟨t, g1, n1, a1, o1, p1, D1, R, Ft⟩ := F.old.board hB L o2 cl A (by simpa using big) (ex := 0) (Or.inl ⟨rfl, lf⟩)
    have ay := F.a_lt
    have A1 : Strokes t.Γ t.o (w.D y) (b :: l) := A.move (by omega) (fun k _ => by rw [o1, D1, Nat.add_zero])
    have A2 : Strokes t.Γ t.o (t.Γ.D t.o) (b :: l) := by rw [D1 t.o, o1, Nat.add_zero]; rwa [o1, Nat.add_zero] at A1
    have bk : t.back 0 < 0 := by
      change t.Γ.D (t.o - 1 - 0) - t.Γ.D t.o < 0
      rw [D1, D1, o1, show y + 0 - 1 - 0 = y - 1 by omega, Nat.add_zero, F.same_D (y - 1) (by omega)]; omega
    exact ⟨t, ⟨y, R⟩, g1, Ft, b :: l, 0, 0, A2.rays, A.pos, by simpa using big,
      Or.inl ⟨0, by omega, ⟨fun j h => absurd h (by omega), bk.ne, rfl, by rw [if_neg (by omega)]⟩⟩, by omega, by rw [old_zeroG]; exact co, hq t y _ (NewPath.of L g1 n1 p1 D1 F cl R (Or.inl ⟨by omega, lf⟩))⟩
  · have hm := A.sum
    rw [List.sum_cons] at hm
    have d1 := A.2.1 (y + 1) (by omega) (by omega)
    obtain ⟨t, g1, n1, a1, o1, p1, D1, R, Ft⟩ := F.old.board hB L o2 cl A (by simpa using big) (ex := 1) (Or.inr ⟨rfl, e, by omega, d1⟩)
    have ay := F.a_lt
    have A1 : Strokes t.Γ t.o (w.D y) (q :: l) := (A.next q1).move (by omega) (fun k _ => by rw [o1, D1])
    have A2 : Strokes t.Γ t.o (t.Γ.D t.o) (q :: l) := by rw [D1 t.o, o1, d1]; rwa [o1] at A1
    have b0 : t.back 0 = 0 := by
      change t.Γ.D (t.o - 1 - 0) - t.Γ.D t.o = 0
      rw [D1, D1, o1, show y + 1 - 1 - 0 = y by omega, d1]; ring
    have b1 : t.back 1 = 0 := by
      change t.Γ.D (t.o - 1 - 1) - t.Γ.D t.o = 0
      rw [D1, D1, o1, show y + 1 - 1 - 1 = y - 1 by omega, d1, F.same_D (y - 1) (by omega), e]; ring
    have fin : ∀ T N, t.Kind T N → (T = 0 ∨ T = 1) → (N = 2 ∨ N = 3) → B.NextQG ℓ c Q := fun T N K hT hN => by
      obtain ⟨z, hz, hc⟩ := old_tipG (ℓ := ℓ) hT hN
      exact ⟨t, ⟨y, R⟩, g1, Ft, q :: l, T, N, A2.rays, A2.pos, by simpa using big, K, by omega, by rw [hc]; exact co z hz, hq t y _ (NewPath.of L g1 n1 p1 D1 F cl R (Or.inr ⟨o1, e, d1⟩))⟩
    classical
    by_cases h : ∀ j, j < t.o - t.a → t.back j = 0
    · exact fin 0 (min (t.o - t.a) 3) (Or.inr ⟨h, by omega, rfl⟩) (Or.inl rfl) (by omega)
    · push_neg at h
      have h1 := Nat.find_spec h
      have h2 : ∀ j, j < Nat.find h → t.back j = 0 := fun j hj => by
        by_contra h'
        exact Nat.find_min h hj ⟨by omega, h'⟩
      have h3 : 2 ≤ Nat.find h := by
        by_contra h'
        rcases (show Nat.find h = 0 ∨ Nat.find h = 1 by omega) with h'' | h''
        · exact h1.2 (by rw [h'']; exact b0)
        · exact h1.2 (by rw [h'']; exact b1)
      refine fin (if t.back (Nat.find h) = 1 then 1 else 0) (min (Nat.find h) 3) (Or.inl ⟨_, h1.1, ⟨h2, h1.2, rfl, rfl⟩⟩) ?_ (by omega)
      split_ifs <;> simp

theorem Board.next_of_turnedQG {Q : Board → List ℕ → Prop} {B : Board} (F : B.Fine) {i σ c : ℕ} (i6 : i < 6) {D : ℤ × ℤ → Prop} (L : Lost B.turned B.gt B.a (B.o + i / 3) D) (H : Done1 B.turned B.gt B.a (B.o + i / 3) D σ ℓ.w c) (hq : ∀ (t : Board) (y : ℕ) (l' : List ℕ), NewPath B t (B.o + i / 3) σ (fun q => D (turnV (B.Γ.D B.o) (q - B.Γ.p B.o))) y → Q t l') : B.NextQG ℓ c Q := by
  have C' : Carried (fun q => turnV (-(B.Γ.D B.o)) (q - 0) + B.Γ.p B.o) (- -(B.Γ.D B.o)) B.turned B.Γ :=
    ⟨fun j => by change B.Γ.p j = turnV (-(B.Γ.D B.o)) (turnV (B.Γ.D B.o) (B.Γ.p j - B.Γ.p B.o) - 0) + B.Γ.p B.o; rw [sub_zero, turnV_back, sub_add_cancel],
      fun j => by change B.Γ.D j = B.Γ.D j - B.Γ.D B.o + - -(B.Γ.D B.o); ring⟩
  have hD : ∀ q, (fun q => D (turnV (B.Γ.D B.o) (q - B.Γ.p B.o))) (turnV (-(B.Γ.D B.o)) (q - 0) + B.Γ.p B.o) ↔ D q := fun q => by
    change D (turnV (B.Γ.D B.o) (turnV (-(B.Γ.D B.o)) (q - 0) + B.Γ.p B.o - B.Γ.p B.o)) ↔ _
    rw [add_sub_cancel_right, sub_zero, turnV_back']
  have H' := Done1.carry (Dead' := fun q => D (turnV (B.Γ.D B.o) (q - B.Γ.p B.o))) H (motion (-(B.Γ.D B.o)) 0 (B.Γ.p B.o)) C' hD
  have L' := Lost.carry (Dead' := fun q => D (turnV (B.Γ.D B.o) (q - B.Γ.p B.o))) L (motion (-(B.Γ.D B.o)) 0 (B.Γ.p B.o)) C' hD
  rw [show B.gt + - -(B.Γ.D B.o) = B.g by unfold Board.gt; ring] at H' L'
  exact Board.Fine.doneQG F L' (by omega) H' hq

theorem Board.join_nextQG {Q : Board → List ℕ → Prop} (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) {B : Board} {l : List ℕ} {r T N J₀ : ℕ} (F : B.Fine) (room : 9 ≤ B.rr) (h : B.GoodL ℓ l r T N J₀) (hJ : 26 * ℓ.eta ≤ J₀) {k m i y kd : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} (i6 : i < 6)
    (k1 : 1 ≤ k) (kl : k < l.length) (hm : m ≤ B.o - B.a) (p : Gen.Plan ℓ ⟨false, l.take k, 0⟩ B.back m T N i y kd P d R)
    (us : ∀ q ∈ (nodes (lastNode (0, 0) (dirs 0 (l.take k))) (dirs (-k) (l.drop k))).tail ++ tips (lastNode (0, 0) (dirs 0 (l.take k))) (dirs (-k) (l.drop k) ++ [-(l.length : ℤ)]),
      ¬ DeadW B.back (B.o - B.a) r (l.headD 0) i q)
    (cheap' : ((y + Gen.restCost ℓ true 0 (l.drop k) + 26 * ℓ.eta : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a))) (hq : ∀ (t : Board) (σ y : ℕ) (l' : List ℕ), NewPath B t (B.o + i / 3) σ (B.deadB r (l.headD 0) i) y → Q t l') : B.NextQG ℓ (y + Gen.restCost ℓ true 0 (l.drop k) + ℓ.allow) Q := by
  have hl := h.rays
  have hL := h.lengths
  have ao := F.a_lt
  have on := B.o_lt
  have K := h.cls.kind
  obtain ⟨hT, hN⟩ := K.small
  have c4 : (if T = 1 then N else 3) < 4 := by split_ifs <;> omega
  have old : ((Gen.oldCost ℓ ⟨true, l, 0⟩ T N + 20 * ℓ.eta : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) :=
    le_trans (Int.ofNat_le.2 (Nat.add_le_add_left (le_trans (Nat.mul_le_mul_right _ (by norm_num)) hJ) _)) h.cheap
  have dd : ∀ q, DeadW B.back (B.o - B.a) r (l.headD 0) i q → Pic.dead (if T = 1 then N else 3) i q = true := fun q hq => deadW_dead h.cls h.far i6 hq
  obtain ⟨L₁, L₀⟩ := Board.lost_whole (r := r) (K := l.headD 0) i6 hT hN dd (Board.lost_ofG Fl F i6 room hl (Board.lengths_two hL) K old) ao
  obtain ⟨ltk, s1, s2, sn, two⟩ := Board.parts hl hL k1 kl
  have a4 : (R.sum : ℤ) + (l.drop k).sum + 5 ≤ advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a) := by
    have a2 := p.cost_eq
    have pl : Beg.place ⟨false, l.take k, 0⟩ d = 0 := rfl
    rw [pl] at a2
    exact Gen.short_arith Fl (Gen.new_big Fl kd false p.two) a2 (Gen.restCost_ge Fl true (l.drop k) two) cheap'
  have hX : l.drop k ≠ [] := by rw [← List.length_pos_iff, List.length_drop]; omega
  have l0 : 0 < (dirs 0 l).length := by have := hl.1; omega
  obtain ⟨S, hS⟩ : ∃ S : Setting B.n B.a B.o B.gt (dirs 0 l), S.Γ = B.turned := ⟨Board.setting hl (List.prefix_refl _) l0, rfl⟩
  obtain ⟨v, hv, con, fit⟩ := Board.join_fitsR (h.room Fl hJ) k1 kl hm p.toPic a4
  have con' : 0 < v → ∃ k, B.a ≤ k ∧ k ≤ B.o ∧ B.turned.p k = node P (dirs d R) v := fun v0 => by
    rcases con with ⟨A, a1, a2, a3, -⟩ | ⟨v1, -⟩
    · exact ⟨A + 1, a1, a2, a3⟩
    · omega
  clear con
  have al : ∀ t, 1 ≤ t → t ≤ ((dirs d R).drop v ++ dirs (-k) (l.drop k)).length → ¬ DeadW B.back (B.o - B.a) r (l.headD 0) i (node (node P (dirs d R) v) ((dirs d R).drop v ++ dirs (-k) (l.drop k)) t) :=
    fun t t1 t2 => Board.join_aliveR (h.room Fl hJ) i6 p.toPic us hv t1 t2
  -- the joined path as a list of rays
  obtain ⟨pre, q, l', b₀, e, b1, b2, b3, e5⟩ := drop_dirs (l := R) (d := d) (s := v) (by rwa [dirs_sum] at hv)
  obtain ⟨ex, st, c0, c1⟩ := Board.join_beginsG Fl (l := l) S hS ao hm i6 p rfl rfl hX two dd hv con' e b1 b2 b3 rfl
  clear con'
  have R0 : R ≠ [] := by rw [e]; simp
  have pos := lengths_pos hL
  have posR := pos_of_two p.first p.two
  have dk := join_dir (a := l.take k) p.fits (by rw [← List.length_pos_iff, ltk]; omega) R0 (fun x hx => pos.2 x (List.mem_of_mem_take hx)) posR
  rw [ltk] at dk
  have joined : (dirs d R).drop v ++ dirs (-k) (l.drop k) = dirs (d - (pre.length : ℕ)) (b₀ :: (l' ++ l.drop k)) := by
    have e6 : d - (pre.length : ℕ) - ((b₀ :: l').length : ℕ) = -(k : ℤ) := by
      rw [← dk, e, List.length_append, List.length_cons, List.length_cons]; push_cast; ring
    rw [e5, ← List.cons_append, dirs_append, e6]
  rw [joined] at fit al
  have big : ∀ x ∈ l' ++ l.drop k, 2 ≤ x := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact p.two x (tail_split e x hx)
    · exact two x hx
  -- the dead nodes next to the front
  have F0 : B.turned.p B.o = (0, 0) := B.turned_front
  have D0 : B.turned.D B.o = 0 := sub_self _
  have rim : S.Rim (DeadW B.back (B.o - B.a) r (l.headD 0) i) (node P (dirs d R) v) := by
    unfold Setting.Rim
    rw [hS]
    by_cases hP : node P (dirs d R) v = (0, 0)
    · left
      have v0 : v = 0 := by
        by_contra v0
        have := p.alive.1 _ (List.mem_append_left _ (node_tail _ P v (by omega) hv.le))
        rw [hP, dead_front _ c4 i i6] at this; exact absurd this (by decide)
      rw [v0, node_zero] at hP
      obtain ⟨r1, r2⟩ := Board.rim_front K ao i6 hm p.toPic hP
      exact ⟨r1, fun e he => r2 e (dd _ he)⟩
    · exact Or.inr ⟨by rw [F0]; exact deadW_zone (dead_front 3 (by omega) i i6) (by decide) (by decide) (by decide) (by dsimp only; omega), fun h => hP (h.symm.trans F0)⟩
  have tip1 : i / 3 = 1 → DeadW B.back (B.o - B.a) r (l.headD 0) i (S.Γ.fin B.o) := fun h3 => by
    unfold Walk.fin
    rw [hS, B.turned.step B.o on, F0, D0]
    exact deadW_zone ((dead_ahead 3 (by omega) i i6).2.2 (by omega)) (by decide) (by decide) (by decide) (by rw [h3]; decide)
  -- the joined path is short
  have short : ((b₀ + (l' ++ l.drop k).sum : ℕ) : ℤ) + 1 + advance B.gt (S.Γ.p B.a) + ((0 + 1 : ℕ) : ℤ) < advance B.gt (S.Γ.p B.n) := by
    have a5 : b₀ + l'.sum ≤ R.sum := by rw [e, List.sum_append, List.sum_cons]; omega
    have a6 : ((b₀ + (l' ++ l.drop k).sum : ℕ) : ℤ) ≤ (R.sum : ℤ) + (l.drop k).sum := by
      rw [List.sum_append, ← Nat.cast_add]; exact Int.ofNat_le.2 (by omega)
    rw [hS, Board.turned_adv, Board.turned_adv]
    rw [show ((0 + 1 : ℕ) : ℤ) = 1 from rfl]
    linarith
  rw [← hS] at L₁ L₀
  have res := Setting.done_relP S (κ := i / 3) (σ := 0) (by omega) L₀ L₁ tip1 (by have := hl.1; omega) (fun k' k1 k2 k3 j hj => by rw [hS] at k3 ⊢; exact Board.ends_turned F k1 (by omega) k3 j hj)
    fit b1 big st rim short (fun t t1 t2 => al t t1 (by rw [dirs_sum, List.sum_cons]; exact t2)) Fl.loop Mo c0 c1
  rw [hS] at L₁ res
  exact Board.next_of_turnedQG (hq := fun t y l' h => hq t _ y l' h) F i6 L₁ res

theorem legaliseQG {Q : Board → List ℕ → Prop} (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) (B : Board) (l : List ℕ) (T N i x : ℕ) (H : B.LossG ℓ (20 * ℓ.eta) l T N i x) (hq : ∀ (t : Board) (σ y : ℕ) (l' : List ℕ), NewPath B t (B.o + i / 3) σ (B.dead T N i) y → Q t l') : B.NextQG ℓ (x + ℓ.allow) Q := by
  have := H.step
  exact Board.Fine.doneQG H.fine (H.lostG Fl) (by omega) (Board.LossG.firstG Fl Mo H) fun t y l' h => hq t _ y l' h

/-- the new board with everything that is known of it; `Dead`: the table of dead nodes for the class of the chain, or the dead nodes behind the first ray (WholeNext.lean) -/
def QNew (B : Board) (l : List ℕ) (N i : ℕ) (t : Board) (_ : List ℕ) : Prop := ∃ r T σ y, B.Cls r T N ∧ ∃ Dead, (Dead = B.dead T N i ∨ Dead = B.deadB r (l.headD 0) i) ∧ NewPath B t (B.o + i / 3) σ Dead y

/-- **Lemmas 7.3 and 7.4 for every line, with all that is known of the new plan** -/
theorem legalisesG_new (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) : LegalisesG ℓ QNew := by
  refine ⟨46 * ℓ.eta, fun B l r T N i x F room h i6 cheap' p => ?_⟩
  have m1 : ∀ z : ℕ, ((z + 20 * ℓ.eta : ℕ) : ℤ) ≤ ((z + 46 * ℓ.eta : ℕ) : ℤ) := fun z => Int.ofNat_le.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by norm_num)) _)
  have m2 : ∀ z : ℕ, ((z + 26 * ℓ.eta : ℕ) : ℤ) ≤ ((z + 46 * ℓ.eta : ℕ) : ℤ) := fun z => Int.ofNat_le.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by norm_num)) _)
  rcases p with ⟨m, kd, P, d, R, hm, p⟩ | ⟨k, m, y, kd, P, d, R, k1, kl, -, hm, p, rfl, us⟩
  · exact legaliseQG (hq := fun t σ y l' q => ⟨r, T, σ, y, h.cls, _, Or.inl rfl, q⟩) Fl Mo B l T N i x { fine := F, room := room, plan := h.rays, pos := (lengths_pos h.lengths).2, pos' := Board.lengths_two h.lengths, cheap := (m1 _).trans h.cheap, cheap' := (m1 _).trans cheap', step := i6, picture := ⟨m, kd, P, d, R, h.cls.kind, hm, p⟩ }
  · exact Board.join_nextQG (hq := fun t σ y l' q => ⟨r, T, σ, y, h.cls, _, Or.inr rfl, q⟩) Fl Mo F room h (Nat.mul_le_mul_right _ (by norm_num)) i6 k1 kl hm p us ((m2 _).trans cheap')

theorem NewPath.old {B t : Board} {o' σ y : ℕ} {Dead : ℤ × ℤ → Prop} (h : NewPath B t o' σ Dead y) : KagomeFront.NewPath B t o' σ Dead y := ⟨h.lost, h.g, h.full.old, h.clean, h.renew, h.start⟩

/-- **field `left`** -/
theorem NewPath.left {B t : Board} {i σ y : ℕ} {Dead : ℤ × ℤ → Prop} (h : NewPath B t (B.o + i / 3) σ Dead y) : ∀ j, t.o ≤ j → j ≤ t.n → ¬ B.Right (t.Γ.p j) := by
  rintro j j1 j2 ⟨z, z1, z2, r⟩
  have R := h.renew
  have oy := R.o_ge
  rcases Nat.lt_or_ge y j with c | c
  · exact h.full.alive j c j2 (Reach.side z _ z1 (by omega) r)
  · obtain ⟨m, W, F⟩ := r
    exact F.off m F.lt le_rfl j (by have := R.y_lt; omega) (by rw [F.ends, R.p j c])

end KagomeFront.Lf

namespace KagomeFront

/-- what is known of the new plan, and the field `left` of `GeoRest` -/
def QLeft (B : Board) (l : List ℕ) (N i : ℕ) (t : Board) (l' : List ℕ) : Prop := QNew B l N i t l' ∧ ∀ j, t.o ≤ j → j ≤ t.n → ¬ B.Right (t.Γ.p j)

/-- **Lemmas 7.3, 7.4 for every line, and no node of the new plan lies on the old right side** -/
theorem legalisesG_left {ℓ : Pic.Gen.Line} (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) : LegalisesG ℓ QLeft := by
  obtain ⟨J, H⟩ := Lf.legalisesG_new (ℓ := ℓ) Fl Mo
  refine ⟨J, fun B l r T N i x F room h i6 ch p => ?_⟩
  obtain ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, q⟩ := H B l r T N i x F room h i6 ch p
  obtain ⟨r', T', σ, y, K, Dead, D, n⟩ := q
  exact ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, ⟨r', T', σ, y, K, Dead, D, n.old⟩, n.left⟩

/-- **What is left of `Geo`**: five statements about boards -/
structure GeoFive (B t : Board) (i : ℕ) : Prop where
  front : ∀ y, RenewAt B t y → y < B.o ∨ y = B.o ∧ B.Γ.D B.o ≠ B.Γ.D (B.o - 1)
  kept : ∀ s ∈ t.chainCut, (B.bare i).Kept (B.stepAt i) s
  whole : t.Γ.D t.o = t.Γ.D (t.o - 1) + 2 → (∀ s ∈ Win.fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∈ B.chainCut ∧ (B.bare i).Kept (B.stepAt i) s) ∨
    ∀ s ∈ Win.fine (t.Γ.p t.o) (dir6 (t.Γ.D t.o - 1)), s ∉ B.chainCut ∧ ¬ B.Given s ∧ ∀ v ∈ B.steps i, s ≠ Win.stp v.1 v.2
  new : ∀ X d, t.Plans X d → ¬ B.Right (X + Win.U d) ∧ ∀ j, j < 3 → (B.bare i).Apart (B.stepAt i) (own X d j) (Win.org X d j, d)
  other : ∀ X d, d < 6 → ¬ t.Right X → ¬ t.Right (X + Win.U d) → ¬ t.ChainEdge X d → ∀ j, j < 3 → (B.bare i).Apart (B.stepAt i) (own X d j) (Win.org X d j, d)

/-- **`LegalisesG ℓ QGeo` from five statements**, for every line -/
theorem legalisesG_five {ℓ : Pic.Gen.Line} (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) (five : ∃ J : ℕ, ∀ (B : Board) (l : List ℕ) (r T N i x : ℕ), B.Fine → 9 ≤ B.rr → B.GoodL ℓ l r T N J → i < 6 →
    ((x + J : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) → ∀ (t : Board) (l' : List ℕ), QLeft B l N i t l' → GeoFive B t i) : LegalisesG ℓ QGeo := by
  obtain ⟨J₁, H⟩ := legalisesG_left (ℓ := ℓ) Fl Mo
  obtain ⟨J₂, L⟩ := five
  refine ⟨J₁ + J₂, fun B l r T N i x F room h i6 ch p => ?_⟩
  have c1 : ((x + J₁ : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) := le_trans (by push_cast; omega) ch
  have c2 : ((x + J₂ : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) := le_trans (by push_cast; omega) ch
  obtain ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, q⟩ := H B l r T N i x F room (h.mono (by omega)) i6 c1 p
  refine ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, ?_⟩
  have G := L B l r T N i x F room (h.mono (by omega)) i6 c2 t l₁ q
  obtain ⟨⟨r', T', σ, y, -, Dead, -, n⟩, lf⟩ := q
  exact n.geo i6 (n.core ⟨G.front, G.kept, n.ends F, G.whole, lf, G.new, G.other⟩)

end KagomeFront

#print axioms KagomeFront.legalisesG_left
#print axioms KagomeFront.legalisesG_five
