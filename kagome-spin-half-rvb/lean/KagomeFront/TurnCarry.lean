/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.SixField

/-! # THE FIELD `turn`: the invariant goes over.  NOT the field itself: `turn` follows from ONE named open premise about boards, `RaiseB`

PAPER (l. 566, 568).
* Raises to 1, 2, 3 (`inv_raise_low`): the chain keeps its first node and edge, `g` grows, so I3a gets weaker; no node and no end is new (`ends`); the base path comes from below along `K'` (`base`); a recorded point that is not far hangs on a node of the old right side at most `n + 1` away, and it hangs on the new board too (`hang`); for the raises to 2 and 3 because the right side grows.
* **The base path of the raise 0 to 1 must not be `K'` itself** (`base_line_bad`): the edge from p_(a+1) down to the next node of `K'` would have both ends on the new path, and its inner points, which `startL` records, would hang nowhere.  The column `x = x_A` below `A` satisfies `base` (`column_base`) and leaves that node of `K'` on the right.  The column `x_A + 1` of section 22, item 3, does not satisfy `base` if `x_(a+1) = x_a`
* Raise to 5 (`inv_raise_four`): memory and chain stay, so the edges of later circuits stay (`cut`); hanging points as before; the new target line lies `n + 2` below `e_0` and the base path begins `n + 2` above it, so the two rows of `HangR` hold by themselves.
* Raise to 4: the invariant is made anew (memory cut off at the column 0); it stands as a whole in the premise (`RaiseTo.three`), OPEN.
`RaiseTo` = what the raised board and its memory have to satisfy; `RaiseB`: there is such a board.  The new state `t` is built with its record by `turned_K2` (TurnCut.lean) from `TurnMove` alone, without `I`. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

/-- what a raise to 1, 2, 3 asks of the two boards, for the invariant -/
structure RaisedLow (x : ℕ → ℤ) (n : ℝ) (B t : Board) : Prop where
  g : t.g = B.g + 1
  dir : t.Γ.D t.a ≤ B.Γ.D B.a
  ends : ∀ v, t.Ends v → B.Ends v
  base : ∀ i, i ≤ t.a → ∀ j : ℕ, (t.Γ.p i).2 = -(j : ℤ) → (j : ℝ) ≤ n + 2 → (t.Γ.p i).1 ≤ x j
  hang : ∀ y, ¬ PtFar n y → PtRight x y → HangE B y ∨ y.2 < 0 ∧ Hang B y → HangE t y ∨ y.2 < 0 ∧ Hang t y

/-- what the raise to 5 asks -/
structure RaisedFour (x : ℕ → ℤ) (n : ℝ) (A A' : Past) (B t : Board) : Prop where
  e : A'.e = A.e
  p : ∀ i, i ≤ A.e → A'.p i = A.p i
  tg : ∀ i, i ≤ A.e → A'.t i = A.t i
  g : t.g = B.g + 1
  dir : t.Γ.D t.a ≤ B.Γ.D B.a
  pa : t.Γ.p t.a = B.Γ.p B.a
  ends : ∀ v, t.Ends v → B.Ends v
  cut : ∀ v v', cutZ x n A' t v v' → cutZ x n A B v v'
  grow : ∀ v, (∀ j, av j v ≤ n + 1) → B.Right v → t.Right v
  line : ((t.Γ.p t.n).2 : ℝ) ≤ -(n + 2)
  top : n + 2 ≤ ((t.Γ.p 0).2 : ℝ)

theorem near_far {n : ℝ} {y v : ℤ × ℤ} (far : ¬ PtFar n y) (h : ∀ j, 3 * advance j v ≤ advance j y + 2) : ∀ j, av j v ≤ n + 1 := fun j => by
  have q : av j y ≤ 3 * n := by by_contra c; exact far ⟨j, not_le.1 c⟩
  have a := h j
  unfold av at q ⊢
  have a' : 3 * ((advance j v : ℤ) : ℝ) ≤ ((advance j y : ℤ) : ℝ) + 2 := by exact_mod_cast a
  linarith

theorem adv_third (X : ℤ × ℤ) (e : ℤ) {y : ℤ × ℤ} (a : y = third X (X + u e) 1 ∨ y = third X (X + u e) 2) (j : ℤ) : 3 * advance j (X + u e) ≤ advance j y + 2 := by
  have h := nr_u X e
  generalize X + u e = v at h a ⊢
  unfold Nr at h
  rcases a with rfl | rfl <;> unfold third advance adv <;> (try dsimp only) <;> split_ifs <;> omega

theorem adv_star {X y : ℤ × ℤ} (h : ∀ j : ℤ, advance j (y - tr X) ≤ 2) (j : ℤ) : 3 * advance j X ≤ advance j y + 2 := by
  have a0 := h 0; have a1 := h 1; have a2 := h 2; have a3 := h 3; have a4 := h 4; have a5 := h 5
  simp [advance, adv, tr] at a0 a1 a2 a3 a4 a5
  unfold advance adv; (try dsimp only); split_ifs <;> omega

theorem HangE.near {n : ℝ} {B t : Board} {y : ℤ × ℤ} (g : ∀ v, (∀ j, av j v ≤ n + 1) → B.Right v → t.Right v) (far : ¬ PtFar n y) (h : HangE B y) : HangE t y := by
  obtain ⟨X, e, r, a⟩ := h
  exact ⟨X, e, g _ (near_far far (adv_third X e a)) r, a⟩

theorem Hang.near {n : ℝ} {B t : Board} {y : ℤ × ℤ} (g : ∀ v, (∀ j, av j v ≤ n + 1) → B.Right v → t.Right v) (far : ¬ PtFar n y) (h : Hang B y) : Hang t y := by
  obtain ⟨X, r, a⟩ := h
  exact ⟨X, g _ (near_far far (adv_star a)) r, a⟩

/-- raises to 2 and 3: it is enough that the right side grows -/
theorem hang_of_grow {n : ℝ} {B t : Board} (g : ∀ v, (∀ j, av j v ≤ n + 1) → B.Right v → t.Right v) {y : ℤ × ℤ} (far : ¬ PtFar n y) (h : HangE B y ∨ y.2 < 0 ∧ Hang B y) : HangE t y ∨ y.2 < 0 ∧ Hang t y :=
  h.imp (fun q => q.near g far) fun q => ⟨q.1, q.2.near g far⟩

theorem right_off {B : Board} {v : ℤ × ℤ} (r : B.Right v) : ∀ j, j ≤ B.n → B.Γ.p j ≠ v := by
  obtain ⟨y, -, -, m, W, F⟩ := r
  exact fun j hj e => F.off m F.lt le_rfl j hj (e.trans F.ends.symm)

/-- **counterexample to the base path `K'`** (`A = (10,-21)`, `x_22 = 11`): the point `(33,-64)` lies right of `K'`, below the row of `A`, on the edge from `p_(a+1) = (11,-21)` to the node `(11,-22)` of `K'`; if both are on the new path, it hangs nowhere -/
theorem base_line_bad {t : Board} {i j : ℕ} (hi : i ≤ t.n) (hj : j ≤ t.n) (h1 : t.Γ.p i = (11, -21)) (h2 : t.Γ.p j = (11, -22)) :
    PtRight (fun j => (j : ℤ) / 2) ((33 : ℤ), (-64 : ℤ)) ∧ ¬ HangE t ((33 : ℤ), (-64 : ℤ)) ∧ ¬ Hang t ((33 : ℤ), (-64 : ℤ)) := by
  have no : ∀ v : ℤ × ℤ, t.Right v → ¬ (v.1 = 11 ∧ (v.2 = -21 ∨ v.2 = -22)) := fun v r ⟨a, b⟩ => by
    rcases b with b | b
    · exact right_off r i hi (h1.trans (Prod.ext a.symm b.symm))
    · exact right_off r j hj (h2.trans (Prod.ext a.symm b.symm))
  refine ⟨fun m e => ?_, ?_, ?_⟩
  · obtain rfl : m = 64 := by have e : (-64 : ℤ) = -(m : ℤ) := e; omega
    change kf _ 64 < (33 : ℤ); norm_num [kf]
  · rintro ⟨X, e, r, a⟩
    have h := nr_u X e
    refine no _ r ?_
    generalize X + u e = v at h a
    unfold Nr at h
    rcases a with a | a <;> have a1 := congrArg Prod.fst a <;> have a2 := congrArg Prod.snd a <;> unfold third at a1 a2 <;> (try dsimp only at a1 a2) <;> omega
  · rintro ⟨X, r, h⟩
    refine no _ r ?_
    have a0 := h 0; have a1 := h 1; have a2 := h 2; have a3 := h 3; have a4 := h 4; have a5 := h 5
    simp [advance, adv, tr] at a0 a1 a2 a3 a4 a5
    omega

/-- **the column below `A` satisfies the clause `base`** -/
theorem column_base {x : ℕ → ℤ} {w : ℤ} (k : KLine x w) {a : ℕ} {t : Board} (h : ∀ i, i ≤ t.a → ∃ j : ℕ, a ≤ j ∧ t.Γ.p i = (x a, -(j : ℤ))) : ∀ i, i ≤ t.a → ∀ j : ℕ, (t.Γ.p i).2 = -(j : ℤ) → (t.Γ.p i).1 ≤ x j := fun i hi j e => by
  obtain ⟨j', h1, h2⟩ := h i hi
  rw [h2] at e ⊢
  obtain rfl : j' = j := by have e : -(j' : ℤ) = -(j : ℤ) := e; omega
  have q := (k.lip a (j' - a)).1
  rwa [Nat.add_sub_cancel' h1] at q

/-- **raises to 1, 2, 3** -/
theorem inv_raise_low {x : ℕ → ℤ} {n : ℝ} {p : ℕ} {A A' : Past} {B t : Board} {L : Set (ℤ × ℤ)} (inv : InvW x n p A B L) (p2 : p ≤ 2) (e0 : A'.e = 0) (R : RaisedLow x n B t) : InvW x n (p + 1) A' t L := by
  refine ⟨?_, fun _ => e0, fun _ v hv => inv.right (by omega) v (R.ends v hv), fun _ _ => R.base, fun _ y hy => ?_, fun q => by omega, fun q => by omega, fun q => by omega, fun q => by omega, fun q => by omega, fun q => by omega⟩
  · have a := inv.low
    unfold Board.Low at a ⊢
    have := R.dir; have := R.g; omega
  · by_cases far : PtFar n y
    · exact Or.inl far
    rcases inv.lostR (by omega) y hy with q | ⟨q, q'⟩
    · exact Or.inl q
    · exact Or.inr ⟨q, R.hang y far q q'⟩

theorem NoCurve.less {x : ℕ → ℤ} {n : ℝ} {A A' : Past} {B t : Board} {y : ℤ × ℤ} (h : NoCurve x n A B y) (c : ∀ v v', cutZ x n A' t v v' → cutZ x n A B v v') : NoCurve x n A' t y := by
  have mono : ∀ v v', fineCut (cutZ x n A' t) v v' → fineCut (cutZ x n A B) v v' := fun v v' ⟨a, b, ρ, d, r0, r2, e, e'⟩ => ⟨a, b, ρ, c a b d, r0, r2, e, e'⟩
  intro M q M1 cl E
  exact h M q M1 cl fun i hi => ⟨(E i hi).1, (E i hi).2.imp (mono _ _) (mono _ _)⟩

/-- **the raise to 5** -/
theorem inv_raise_four {x : ℕ → ℤ} {n : ℝ} {A A' : Past} {B t : Board} {L : Set (ℤ × ℤ)} (inv : InvW x n 4 A B L) (R : RaisedFour x n A A' B t) : InvW x n 5 A' t L := by
  have f4 : 4 ≤ 4 := le_rfl
  refine ⟨?_, fun q => absurd q (by norm_num), fun q => absurd q (by norm_num), fun _ q => absurd q (by norm_num), fun q => absurd q (by norm_num), fun _ => by rw [R.pa]; exact inv.col f4, fun _ i hi => ?_, fun _ i i1 hi => ?_, fun _ => ?_, fun _ i hi v hv => ?_, fun _ y hy => ?_⟩
  · have a := inv.low
    unfold Board.Low at a ⊢
    have := R.dir; have := R.g; omega
  · rw [R.e] at hi; rw [R.tg i hi]; exact inv.tags f4 i hi
  · rw [R.e] at hi; rw [R.p i hi]; exact inv.memR f4 i i1 hi
  · rintro q ⟨i, d, hi, hd, e, hq⟩
    rw [R.e] at hi
    rw [R.p i (by omega), R.p (i + 1) (by omega)] at e
    rw [R.p i (by omega)] at hq
    exact inv.memO f4 q ⟨i, d, hi, hd, e, hq⟩
  · rw [R.e] at hi; rw [R.p i hi]; exact inv.apart f4 i hi v (R.ends v hv)
  · by_cases far : PtFar n y
    · exact Or.inl far
    rcases inv.lostL f4 y hy with q | q | ⟨l, ⟨X, e, r, -, a⟩ | ⟨q, -⟩⟩
    · exact Or.inl q
    · exact Or.inr (Or.inl (q.less R.cut))
    · have nr := near_far far (adv_third X e a)
      have h := nr_u X e
      refine Or.inr (Or.inr ⟨l.congr R.e R.p, Or.inl ⟨X, e, R.grow _ nr r, fun _ => ?_, a⟩⟩)
      have b5 := nr 5; have b2 := nr 2
      have e5 : advance 5 (X + u e) = -(X + u e).2 := by simp [advance, adv]
      have e2 : advance 2 (X + u e) = (X + u e).2 := by simp [advance, adv]
      unfold av at b5 b2; rw [e5] at b5; rw [e2] at b2
      unfold Nr at h
      have h1 : ((X + u e).2 : ℝ) - 1 ≤ (X.2 : ℝ) := by exact_mod_cast (by omega : (X + u e).2 - 1 ≤ X.2)
      have h2 : (X.2 : ℝ) ≤ ((X + u e).2 : ℝ) + 1 := by exact_mod_cast (by omega : X.2 ≤ (X + u e).2 + 1)
      have li := R.line; have tp := R.top
      push_cast at b5
      constructor
      · have : ((t.Γ.p t.n).2 : ℝ) ≤ (X.2 : ℝ) := by linarith
        exact_mod_cast this
      · have : (X.2 : ℝ) ≤ ((t.Γ.p 0).2 : ℝ) := by linarith
        exact_mod_cast this
    · exact absurd q (by norm_num)

section
variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {W : ℤ} {n : ℝ}

/-- **what the raised state has to satisfy**; nothing of the invariant but for the raise to 4 -/
structure RaiseTo (R : ℤ) (K₀ : Set Win.Step) (s : State c K Kf (lawI c K Kf Λ x W (InvW x n))) (t : State c K Kf (lawK c K Kf Λ x W)) : Prop where
  move : TurnMove s.toL t
  geo : GeoQ (regP R x s ∩ regP R x t) s.B t.B
  off : t.B.Off K₀
  lost : t.mark.lost = s.mark.lost
  mem : ∀ i, i < t.mark.past.e → (i < s.mark.past.e ∧ t.mark.past.p i = s.mark.past.p i ∧ t.mark.past.p (i + 1) = s.mark.past.p (i + 1)) ∨ ∃ k, s.B.a ≤ k ∧ k < s.B.o ∧ t.mark.past.p i = s.B.Γ.p k ∧ t.mark.past.p (i + 1) = s.B.Γ.p (k + 1)
  low : s.ph ≤ 2 → t.mark.past.e = 0 ∧ RaisedLow x n s.B t.B
  three : s.ph = 3 → InvW x n 4 t.mark.past t.B t.mark.lost
  four : s.ph = 4 → RaisedFour x n s.mark.past t.mark.past s.B t.B

/-- **the open premise of `turn`**: there is a raised board -/
def RaiseB (R : ℤ) (K₀ : Set Win.Step) (c : Params) (K Kf : ℝ) (Λ : Law) (x : ℕ → ℤ) (W : ℤ) (n : ℝ) : Prop := ∀ (C : Coins (State c K Kf (lawI c K Kf Λ x W (InvW x n))) (Fin 7)) (s : State c K Kf (lawI c K Kf Λ x W (InvW x n))), s.ph ≤ 4 → ¬ s.start → ¬ (ruleOf C).failed c s → s.turn →
  (ruleOf C).safe c s → Round s → (ruleOf C).Sector c s → Due s → ∃ t, RaiseTo R K₀ s t

/-- **`turn` from `RaiseB`** -/
theorem turn_of_raise {R : ℤ} {K₀ : Set Win.Step} (H : RaiseB R K₀ c K Kf Λ x W n) : TurnGeo R K₀ c K Kf Λ x W (InvW x n) := fun C s p4 ns a3 a4 a5 a6 a7 a8 => by
  obtain ⟨t, H⟩ := H C s p4 ns a3 a4 a5 a6 a7 a8
  have inv : InvW x n s.ph s.mark.past s.B s.mark.lost := s.legal.2.2.1 ns (by omega)
  have tp : t.ph = s.ph + 1 := H.move.ph
  have i : InvW x n t.ph t.mark.past t.B t.mark.lost := by
    rw [tp]
    rcases (by omega : s.ph ≤ 2 ∨ s.ph = 3 ∨ s.ph = 4) with p | p | p
    · obtain ⟨e, q⟩ := H.low p
      rw [H.lost]; exact inv_raise_low inv p e q
    · rw [p]; exact H.three p
    · rw [p] at inv ⊢; rw [H.lost]; exact inv_raise_four inv (H.four p)
  have h1 : t.start → Bare t.B := fun h => absurd h H.move.start
  have h7 : t.ph ≠ 7 := by omega
  exact ⟨t.toI (I := InvW x n) h1 (fun _ _ => i) h7, H.move.toI (I := InvW x n) h1 (fun _ _ => i) h7, ⟨H.geo, H.off, le_of_eq H.lost.symm, H.mem⟩⟩

end

end KagomeFront

#print axioms KagomeFront.inv_raise_low
#print axioms KagomeFront.inv_raise_four
#print axioms KagomeFront.turn_of_raise
#print axioms KagomeFront.base_line_bad
#print axioms KagomeFront.column_base
