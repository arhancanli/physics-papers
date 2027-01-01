/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LineB.Loops
import KagomeFront.LineB.Rest
import KagomeFront.LineB.Arith
import KagomeFront.LegalPicture

/-! # Lemmas 7.3 and 7.4 between boards, for every line

`Board.LossG`, `Board.NextG`: `Loss` and `Next` with the line as a parameter (`η`, weights, allowance table).  `legaliseG`: **Legalise for every line** with `Line.Full` and `Mono`.  Of the line only three things enter:
`Gen.slack` (cost to length, with `η`), the price of the first run (`price_left`, `price_tip`) and Lemma 7.4 (`Full.loop`). -/

namespace KagomeFront

open Cost Pic

section
variable {ℓ : Gen.Line}

theorem rest_oldG : ∀ t : List ℕ, Gen.restCost ℓ true 0 t = rest ℓ.w t
  | [] => rfl
  | [_] => rfl
  | L :: L' :: Ls => by
    change Gen.runCost ℓ (0 == 1) (X ℓ.w false 1) L + Gen.restCost ℓ true (0 - 1) (L' :: Ls) = X ℓ.w false 1 L + rest ℓ.w (L' :: Ls)
    rw [Nat.zero_sub, rest_oldG (L' :: Ls)]; rfl

theorem old_zeroG (b : ℕ) (t : List ℕ) : Gen.oldCost ℓ ⟨true, b :: t, 0⟩ 0 0 = plan ℓ.w 0 b t := by
  cases t with
  | nil => rfl
  | cons p t => change _ + Gen.restCost ℓ true 0 (p :: t) = X ℓ.w false 0 b + rest ℓ.w (p :: t); rw [rest_oldG]; rfl

theorem old_tipG {T N : ℕ} (hT : T = 0 ∨ T = 1) (hN : N = 2 ∨ N = 3) : ∃ z : Fin 6, 2 ≤ z.val ∧ ∀ q t, Gen.oldCost ℓ ⟨true, q :: t, 0⟩ T N = plan ℓ.w z q t := by
  rcases hT with rfl | rfl <;> rcases hN with rfl | rfl
  · refine ⟨2, by decide, fun q t => ?_⟩
    cases t with
    | nil => rfl
    | cons p t => change _ + Gen.restCost ℓ true 0 (p :: t) = X ℓ.w false 2 q + rest ℓ.w (p :: t); rw [rest_oldG]; rfl
  · refine ⟨3, by decide, fun q t => ?_⟩
    cases t with
    | nil => rfl
    | cons p t => change _ + Gen.restCost ℓ true 0 (p :: t) = X ℓ.w false 3 q + rest ℓ.w (p :: t); rw [rest_oldG]; rfl
  · refine ⟨4, by decide, fun q t => ?_⟩
    cases t with
    | nil => rfl
    | cons p t => change _ + Gen.restCost ℓ true 0 (p :: t) = X ℓ.w false 4 q + rest ℓ.w (p :: t); rw [rest_oldG]; rfl
  · refine ⟨5, by decide, fun q t => ?_⟩
    cases t with
    | nil => rfl
    | cons p t => change _ + Gen.restCost ℓ true 0 (p :: t) = X ℓ.w false 5 q + rest ℓ.w (p :: t); rw [rest_oldG]; rfl

theorem new_eqG (kd L : ℕ) (r : List ℕ) : Gen.newCost ℓ kd true 0 (L :: r) = Gen.firstCost ℓ kd r.isEmpty L + Gen.restCost ℓ true 0 r := by
  rw [Gen.new_cons, b0, Gen.run_false, Bool.true_and, Nat.zero_sub]

/-- the price of the first run is its cost in the picture and the constant allowance: a left start -/
theorem first_left {kd : ℕ} (h : kd ≠ 1) (l : Bool) (q : ℕ) : Gen.price ℓ l 0 q = Gen.firstCost ℓ kd l q + ℓ.allow := by
  unfold Gen.price Gen.firstCost Gen.Line.al
  rw [if_neg h, if_neg h, if_neg (show ¬ (2 ≤ (0 : Fin 6).val) by decide), if_neg (show ¬ ((0 : ℕ) = 1) by decide)]

/-- the same for a start straight on at a tip -/
theorem first_tipG (l : Bool) (q : ℕ) (z : Fin 6) (hz : 2 ≤ z.val) : Gen.price ℓ l z q ≤ Gen.firstCost ℓ 1 l q + ℓ.allow := by
  have h : ∀ z : Fin 6, 2 ≤ z.val → z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by decide
  unfold Gen.price Gen.firstCost
  rw [if_pos hz, if_pos rfl]
  refine Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _
  rcases h z hz with rfl | rfl | rfl | rfl
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem price_left {kd q x : ℕ} {r : List ℕ} (h : kd ≠ 1) (c : Gen.firstCost ℓ kd r.isEmpty q + Gen.restCost ℓ true 0 r = x) : Priced.planP ℓ.w (Gen.price ℓ) 0 q r ≤ x + ℓ.allow := by
  unfold Priced.planP
  rw [← rest_oldG, first_left h, ← c]; omega

theorem price_tip {q x : ℕ} {r : List ℕ} (z : Fin 6) (hz : 2 ≤ z.val) (c : Gen.firstCost ℓ 1 r.isEmpty q + Gen.restCost ℓ true 0 r = x) : Priced.planP ℓ.w (Gen.price ℓ) z q r ≤ x + ℓ.allow := by
  have := first_tipG (ℓ := ℓ) r.isEmpty q z hz
  unfold Priced.planP
  rw [← rest_oldG]; omega

end

/-- the good result of a loss (`Board.Next`), for every line -/
def Board.NextG (ℓ : Gen.Line) (B : Board) (v : ℕ) : Prop := ∃ t : Board, Renew B t ∧ t.g = B.g ∧ t.Fine ∧
  ∃ l T N, t.Rays l ∧ (∀ q ∈ l, 1 ≤ q) ∧ (∀ q ∈ l.tail, 2 ≤ q) ∧ t.Kind T N ∧ N ≠ 1 ∧ Gen.oldCost ℓ ⟨true, l, 0⟩ T N ≤ v

variable {ℓ : Gen.Line}

theorem Board.Fine.doneG {B : Board} (hB : B.Fine) {o' σ c : ℕ} {Dead : ℤ × ℤ → Prop} (L : Lost B.Γ B.g B.a o' Dead) (o2 : o' ≤ B.o + 1) (H : Done1 B.Γ B.g B.a o' Dead σ ℓ.w c) : B.NextG ℓ c := by
  obtain ⟨m, w, y, F, cl, ⟨lf, b, l, A, big, co⟩ | ⟨e, q, l, A, q1, big, co⟩⟩ := H
  · obtain ⟨t, g1, n1, a1, o1, p1, D1, R, Ft⟩ := F.board hB L o2 cl A (by simpa using big) (ex := 0) (Or.inl ⟨rfl, lf⟩)
    have ay := F.a_lt
    have A1 : Strokes t.Γ t.o (w.D y) (b :: l) := A.move (by omega) (fun k _ => by rw [o1, D1, Nat.add_zero])
    have A2 : Strokes t.Γ t.o (t.Γ.D t.o) (b :: l) := by rw [D1 t.o, o1, Nat.add_zero]; rwa [o1, Nat.add_zero] at A1
    have bk : t.back 0 < 0 := by
      change t.Γ.D (t.o - 1 - 0) - t.Γ.D t.o < 0
      rw [D1, D1, o1, show y + 0 - 1 - 0 = y - 1 by omega, Nat.add_zero, F.same_D (y - 1) (by omega)]; omega
    exact ⟨t, ⟨y, R⟩, g1, Ft, b :: l, 0, 0, A2.rays, A.pos, by simpa using big,
      Or.inl ⟨0, by omega, ⟨fun j h => absurd h (by omega), bk.ne, rfl, by rw [if_neg (by omega)]⟩⟩, by omega, by rw [old_zeroG]; exact co⟩
  · have hm := A.sum
    rw [List.sum_cons] at hm
    have d1 := A.2.1 (y + 1) (by omega) (by omega)
    obtain ⟨t, g1, n1, a1, o1, p1, D1, R, Ft⟩ := F.board hB L o2 cl A (by simpa using big) (ex := 1) (Or.inr ⟨rfl, e, by omega, d1⟩)
    have ay := F.a_lt
    have A1 : Strokes t.Γ t.o (w.D y) (q :: l) := (A.next q1).move (by omega) (fun k _ => by rw [o1, D1])
    have A2 : Strokes t.Γ t.o (t.Γ.D t.o) (q :: l) := by rw [D1 t.o, o1, d1]; rwa [o1] at A1
    have b0 : t.back 0 = 0 := by
      change t.Γ.D (t.o - 1 - 0) - t.Γ.D t.o = 0
      rw [D1, D1, o1, show y + 1 - 1 - 0 = y by omega, d1]; ring
    have b1 : t.back 1 = 0 := by
      change t.Γ.D (t.o - 1 - 1) - t.Γ.D t.o = 0
      rw [D1, D1, o1, show y + 1 - 1 - 1 = y - 1 by omega, d1, F.same_D (y - 1) (by omega), e]; ring
    have fin : ∀ T N, t.Kind T N → (T = 0 ∨ T = 1) → (N = 2 ∨ N = 3) → B.NextG ℓ c := fun T N K hT hN => by
      obtain ⟨z, hz, hc⟩ := old_tipG (ℓ := ℓ) hT hN
      exact ⟨t, ⟨y, R⟩, g1, Ft, q :: l, T, N, A2.rays, A2.pos, by simpa using big, K, by omega, by rw [hc]; exact co z hz⟩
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

/-- **A loss on a board** (`Board.Loss`), for every line -/
structure Board.LossG (ℓ : Gen.Line) (B : Board) (J : ℕ) (l : List ℕ) (T N i x : ℕ) : Prop where
  fine : B.Fine
  room : 9 ≤ B.rr
  plan : B.Rays l
  pos : ∀ q ∈ l, 1 ≤ q
  pos' : ∀ q ∈ l.tail, 2 ≤ q
  cheap : ((Gen.oldCost ℓ ⟨true, l, 0⟩ T N + J : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a))
  cheap' : ((x + J : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a))
  step : i < 6
  picture : ∃ m kd P d R, B.Kind T N ∧ m ≤ B.o - B.a ∧ Gen.Plan ℓ ⟨true, l, 0⟩ B.back m T N i x kd P d R

/-- `Board.lost_of` without a cost: the front is six steps before the last node of the base path -/
theorem Board.lost_room {B : Board} {T N i : ℕ} (F : B.Fine) (i6 : i < 6) (rm : 9 ≤ B.rr) (K : B.Kind T N) (front : advance B.g (B.Γ.p B.a) + 6 ≤ advance B.g (B.Γ.p B.o)) :
    Lost B.Γ B.g B.a (B.o + i / 3) (B.dead T N i) := by
  have ao := F.a_lt
  obtain ⟨hT, hN⟩ := K.small
  have hc : (if T = 1 then N else 3) < 4 := by split_ifs <;> omega
  have e : B.rr = advance B.g (B.Γ.p B.n) - B.top := rfl
  have t1 := B.le_top B.a_le le_rfl
  have n9 : B.o + 9 ≤ B.n := by obtain ⟨z, z1, z2, z3, z4, -⟩ := B.corner; omega
  have dp := F.deep B.a le_rfl (by omega)
  have near : ∀ q, B.dead T N i q → advance B.g (B.Γ.p B.o) - 4 ≤ advance B.g q ∧ advance B.g q ≤ advance B.g (B.Γ.p B.o) + 4 := fun q hq => by
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := dead_box i6 hq
    have h1 := turnV_adv B.g (B.Γ.D B.o) (q - B.Γ.p B.o)
    have h2 : advance B.g q = advance B.g (B.Γ.p B.o) + advance B.g (q - B.Γ.p B.o) := by rw [← advance_add]; congr 1; abel
    have h3 : advance (B.g - B.Γ.D B.o) (turnV (B.Γ.D B.o) (q - B.Γ.p B.o)) = adv (B.g - B.Γ.D B.o) (turnV (B.Γ.D B.o) (q - B.Γ.p B.o)).1 (turnV (B.Γ.D B.o) (q - B.Γ.p B.o)).2 := rfl
    rcases adv_cases (B.g - B.Γ.D B.o) (turnV (B.Γ.D B.o) (q - B.Γ.p B.o)).1 (turnV (B.Γ.D B.o) (q - B.Γ.p B.o)).2 with k | k | k | k | k | k <;> omega
  have st := B.Γ.step B.o B.o_lt
  have rt := B.right B.o le_rfl (by omega)
  -- the end of the lost edge and its neighbour on the left
  have ends2 : ∀ ε : ℤ, ε = 0 ∨ ε = 1 → B.dead T N i (B.Γ.p (B.o + i / 3) + u (B.Γ.D (B.o + i / 3) + ε)) := fun ε hε => by
    unfold Board.dead
    rcases (show i / 3 = 0 ∨ i / 3 = 1 by omega) with h | h
    · have d1 := dead_one _ hc i (by omega)
      rw [h, Nat.add_zero, add_sub_cancel_left, turnV_u, add_sub_cancel_left]
      rcases hε with rfl | rfl
      · exact d1.1
      · exact d1.2
    · have d2 := dead_two _ hc i i6 (by omega)
      rw [h, st, show B.Γ.p B.o + u (B.Γ.D B.o) + u (B.Γ.D (B.o + 1) + ε) - B.Γ.p B.o = u (B.Γ.D B.o) + u (B.Γ.D (B.o + 1) + ε) by abel, turnV_add, turnV_u, turnV_u, sub_self]
      rcases rt with r1 | r1 <;> rcases hε with rfl | rfl <;> rw [r1]
      · rw [show B.Γ.D B.o + 0 - B.Γ.D B.o = 0 by ring]; exact d2.1
      · rw [show B.Γ.D B.o + 1 - B.Γ.D B.o = 1 by ring]; exact d2.2.1
      · rw [show B.Γ.D B.o - 1 + 0 - B.Γ.D B.o = -1 by ring]; exact d2.2.2
      · rw [show B.Γ.D B.o - 1 + 1 - B.Γ.D B.o = 0 by ring]; exact d2.1
  refine { a_pos := B.a_pos, a_lt := by omega, o_lt := by omega, base := B.base, target := B.target', slit := B.slit, far := fun j hj => ?_, deep := F.deep
           lastP := B.last _ (by omega), turns := fun k k1 k2 => ?_, ends_ := fun k k1 k2 k3 j hj => F.ends_ k k1 (by omega) k3 j (by omega)
           ends_ne := fun k k' k1 k2 k3 c1 c2 => F.ends_ne k k' k1 k2 (by omega) c1 c2, two := fun k k1 k2 => F.two k k1 (by omega)
           low := fun q hq => ?_, high := fun q hq => ?_, one := by have := ends2 0 (Or.inl rfl); rwa [add_zero] at this, left_ := ends2 1 (Or.inr rfl) }
  · rcases (show j < B.o ∨ j = B.o ∨ j = B.o + 1 by omega) with h | rfl | rfl
    · exact F.far j h
    · omega
    · have := (B.Γ.lip B.g B.o 1 (by omega)).2; push_cast at this; omega
  · rcases (show k + 1 ≤ B.o ∨ k = B.o by omega) with h | rfl
    · exact F.turns k k1 h
    · rcases rt with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · have := near q hq; omega
  · have := near q hq; omega

theorem Board.lost_ofG (Fl : ℓ.Full) {B : Board} {l : List ℕ} {T N i : ℕ} (F : B.Fine) (i6 : i < 6) (rm : 9 ≤ B.rr) (plan : B.Rays l) (pos' : ∀ q ∈ l.tail, 2 ≤ q) (K : B.Kind T N)
    (cheap : ((Gen.oldCost ℓ ⟨true, l, 0⟩ T N + 20 * ℓ.eta : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a))) : Lost B.Γ B.g B.a (B.o + i / 3) (B.dead T N i) := by
  refine Board.lost_room F i6 rm K ?_
  have h1 := Gen.slack Fl (k := 6) (Gen.old_ge Fl ⟨true, l, 0⟩ K.small.1 (N := N) pos') cheap
  have h2 : l.sum = B.n - B.o := by have := plan.1; rwa [dirs_sum] at this
  have on := B.o_lt
  have h3 := (B.Γ.lip B.g B.o (B.n - B.o) (by omega)).2
  rw [show B.o + (B.n - B.o) = B.n by omega, ← h2] at h3
  have h1 : (l.sum : ℤ) + 6 ≤ advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a) := by exact_mod_cast h1
  omega

namespace Board

theorem LossG.lostG (Fl : ℓ.Full) {B : Board} {l : List ℕ} {T N i x : ℕ} (H : B.LossG ℓ (20 * ℓ.eta) l T N i x) : Lost B.Γ B.g B.a (B.o + i / 3) (B.dead T N i) := by
  obtain ⟨m, kd, P, d, R, K, -⟩ := H.picture
  exact Board.lost_ofG Fl H.fine H.step H.room H.plan H.pos' K H.cheap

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
  have res := (setting H.plan (List.prefix_refl _) l0).doneP (κ := i / 3) (σ := 0) (by omega) L₀ L₁ tip1 (by omega)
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

/-- **Lemmas 7.3 and 7.4 between boards, for every line** (`20 η` of reserve) -/
theorem legaliseG (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) (B : Board) (l : List ℕ) (T N i x : ℕ) (H : B.LossG ℓ (20 * ℓ.eta) l T N i x) : B.NextG ℓ (x + ℓ.allow) := by
  have := H.step
  exact H.fine.doneG (H.lostG Fl) (by omega) (H.firstG Fl Mo)

end KagomeFront
