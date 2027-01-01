/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Raise4Pair
import KagomeFront.RaiseState
import KagomeFront.RaiseDef

/-! # The cut of the raise 3 to 4 (split from Raise4Make.lean because of the memory)

`sect3`: the sectors of the chain in the phase 3.  `Cut3 s a'`: what the later files use of the last node `p_(a')` on `x = 0`; `cut3`: it is there.  `Half4.bend`: one edge `u(5)` in front of the new plan. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

/-- one edge `u(5)` in front of the new plan: everything that does not speak of the plan stays -/
theorem Half4.bend {N : ℤ} {B t t' : Board} {q₀ f z : ℕ} (h : Half4 N B t q₀ f z) (fz : f = z) (hg : t'.g = t.g) (hn : t'.n = t.n + 1) (ha : t'.a = t.a) (ho : t'.o = t.o) (hp : ∀ i, i ≤ t.o → t'.Γ.p i = t.Γ.p i) (hD : ∀ i, i < t.o → t'.Γ.D i = t.Γ.D i)
    (hr : ∀ j, t.o ≤ j → t'.Γ.p (j + 1) = t.Γ.p j + u (t.g + 1)) (F' : t'.Fine) : Half4 N B t' q₀ f z := by
  have o := h.o; have af := h.af; have Zn := h.Zn; have hl := h.long; have al := t.a_le
  have pn : t'.Γ.p t'.n = t.Γ.p t.n + u (t.g + 1) := by have := hr t.n t.o_lt.le; rwa [← hn] at this
  exact { h with
    Ft := F', gt := hg.trans h.gt, o := by rw [ho, ha]; exact o, Zn := by rw [ha]; omega, long := by rw [ha]; omega,
    p := fun j hj => by rw [ha, hp _ (by omega)]; exact h.p j hj, D := fun j hj => by rw [ha, hD _ (by omega)]; exact h.D j hj,
    q := fun i hi => by rw [ha] at hi ⊢; rw [hp _ (by omega)]; exact h.q i hi, Dt := fun i hi => by rw [ha] at hi; rw [hD _ (by omega)]; exact h.Dt i hi,
    strip := fun v bv => by rw [hg, hp 0 (Nat.zero_le _), pn, advance_add, adv_s0, add_zero]; exact h.strip v bv, tall := by rw [ha]; exact h.tall }

section
variable {c : Params} {K Kf : ℝ} {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} {ι : Type*} [Fintype ι]

/-- the sectors of the chain in the phase 3, with the margin 32 -/
theorem sect3 {Λ : Law} (big : 32 ≤ c.n / 1048576) {s : State c K Kf Λ} (p : s.ph = 3) (R : Round s) : ∀ i, s.B.a ≤ i → i ≤ s.B.o →
    (s.tag i = 0 ∧ 32 ≤ (s.B.Γ.p i).1) ∨ (s.tag i = 1 ∧ 32 ≤ (s.B.Γ.p i).1) ∨ (s.tag i = 2 ∧ 32 ≤ (s.B.Γ.p i).1 + (s.B.Γ.p i).2 ∧ 32 ≤ (s.B.Γ.p i).2) ∨ (s.tag i = 3 ∧ 32 ≤ -(s.B.Γ.p i).1) := fun i i1 i2 => by
  have tl := s.tag_le i i1 i2
  obtain ⟨r1, r2⟩ := R i i1 i2 (by omega)
  have r1 := big.trans r1; have r2 := big.trans r2
  unfold av at r1 r2
  have r1 : 32 ≤ advance ((s.tag i : ℤ) - 1) (s.B.Γ.p i) := by exact_mod_cast r1
  have r2 : 32 ≤ advance (s.tag i : ℤ) (s.B.Γ.p i) := by exact_mod_cast r2
  rcases (show s.tag i = 0 ∨ s.tag i = 1 ∨ s.tag i = 2 ∨ s.tag i = 3 by omega) with e | e | e | e <;> rw [e] at r1 r2
  · rw [show ((0 : ℕ) : ℤ) = 0 by rfl, (adv_xy _).1] at r2; exact Or.inl ⟨e, r2⟩
  · rw [show ((1 : ℕ) : ℤ) - 1 = 0 by norm_num, (adv_xy _).1] at r1; exact Or.inr (Or.inl ⟨e, r1⟩)
  · rw [show ((2 : ℕ) : ℤ) - 1 = 1 by norm_num, (adv_xy _).2.1] at r1; rw [show ((2 : ℕ) : ℤ) = 2 by rfl, (adv_xy _).2.2.1] at r2; exact Or.inr (Or.inr (Or.inl ⟨e, r1, r2⟩))
  · rw [show ((3 : ℕ) : ℤ) = 3 by rfl, (adv_xy _).2.2.2.1] at r2; exact Or.inr (Or.inr (Or.inr ⟨e, r2⟩))

/-- the first node of the chain is far to the right -/
theorem foot3 {Λ : Law} (big : 32 ≤ c.n / 1048576) {s : State c K Kf Λ} (p : s.ph = 3) (R : Round s) : 32 ≤ (s.B.Γ.p s.B.a).1 := by
  obtain ⟨i, i', e, -⟩ := s.below (by omega)
  obtain ⟨-, -, -, q2, q3⟩ := below_table i i'
  unfold av at q2 q3
  have q2 : advance 2 (s.B.Γ.p s.B.a) ≤ 0 := by rw [e]; exact Int.cast_nonpos.1 q2
  have q3 : advance 3 (s.B.Γ.p s.B.a) ≤ 0 := by rw [e]; exact Int.cast_nonpos.1 q3
  rw [(adv_xy _).2.2.1] at q2; rw [(adv_xy _).2.2.2.1] at q3
  rcases sect3 big p R s.B.a le_rfl s.B.a_le with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ <;> omega

/-- the last node on the column `x = 0`, and what the tags say about the nodes before it -/
structure Cut3 (B : Board) (a' : ℕ) : Prop where
  aa : B.a < a'
  a5 : a' < B.o - 1
  x0 : (B.Γ.p a').1 = 0
  y0 : 0 < (B.Γ.p a').2
  after : ∀ i, a' < i → i ≤ B.n → (B.Γ.p i).1 < 0
  e1 : 2 ≤ B.Γ.D a'
  e2 : B.Γ.D a' ≤ 3
  late : ∀ i, a' ≤ i → i < B.o → 2 ≤ B.Γ.D i
  foot : ∀ i, i ≤ B.a → 32 ≤ (B.Γ.p i).1
  up : ∀ i, B.a ≤ i → i < B.o → (B.Γ.p i).1 ≤ 0 ∨ (B.Γ.p (i + 1)).1 ≤ 0 → 2 ≤ B.Γ.D i
  old : ∀ j, j < a' → 2 ≤ (B.Γ.p j).1 ∨ 2 ≤ (B.Γ.p j).1 + (B.Γ.p j).2

theorem cut3 (Rm : Room c K Kf) (hf : K ≤ c.η * Kf) (big : 32 ≤ c.n / 1048576) (C : Coins (State c K Kf (lawF f c.n)) ι) {s : State c K Kf (lawF f c.n)} (p : s.ph = 3)
    (ns : ¬ s.start) (R : Round s) (S : (ruleOf C).Sector c s) (d : Due s) (E : s.B.Tagged s.tag) (U : s.B.Base s.ph) (al : s.B.a < s.B.o) : ∃ a', Cut3 s.B a' := by
  have on := s.B.o_lt; have a0 := s.B.a_pos
  have g := s.dir_eq
  rw [if_pos (by omega)] at g
  have g3 : s.B.g = 3 := by rw [g, p]; rfl
  obtain ⟨a', a3, a4, x0, y0, after, e1, e2⟩ := last_cross Rm hf p ns S d R
  have a5 : a' < s.B.o - 1 := by
    have pp := plan_pos' Rm hf (by omega) ns S d (k := s.B.o - 1) (by omega) (by omega)
    rw [g3, (adv_xy _).2.2.2.1] at pp
    rcases Nat.eq_or_lt_of_le (show a' ≤ s.B.o - 1 by omega) with e | e
    · rw [← e, x0] at pp; omega
    · exact e
  have up := after_cross Rm R E p a3 after
  have sect := sect3 big p R
  have fa := foot3 big p R
  have aa : s.B.a < a' := by
    rcases Nat.eq_or_lt_of_le a3 with e | e
    · rw [e] at fa; omega
    · exact e
  have foot : ∀ i, i ≤ s.B.a → 32 ≤ (s.B.Γ.p i).1 := fun i hi => by
    have q := path_ge (q := s.B.Γ.p) (e := s.B.Γ.D) (L := s.B.n) (fun i hi => s.B.Γ.step i hi) 3 0 (s.B.a - i) i (by omega) (fun k _ k2 => by rcases U.2.1 (by omega) (by omega) k (by omega) with h | h <;> rw [h] <;> decide)
    rw [show i + (s.B.a - i) = s.B.a by omega, (adv_xy _).2.2.2.1, (adv_xy _).2.2.2.1] at q
    omega
  have t2 : s.tag a' = 2 := by rcases sect a' a3 (by omega) with ⟨-, h⟩ | ⟨-, h⟩ | ⟨e, -⟩ | ⟨-, h⟩ <;> omega
  have up' : ∀ i, s.B.a ≤ i → i < s.B.o → (s.B.Γ.p i).1 ≤ 0 ∨ (s.B.Γ.p (i + 1)).1 ≤ 0 → 2 ≤ s.B.Γ.D i := fun i i1 i2 hx => by
    have m := s.tag_mono i (i + 1) i1 (by omega) (by omega)
    have : 2 ≤ s.tag (i + 1) := by
      rcases hx with hx | hx
      · rcases sect i i1 i2.le with ⟨-, h⟩ | ⟨-, h⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> omega
      · rcases sect (i + 1) (by omega) i2 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> omega
    rcases E i i1 i2 with q | q <;> omega
  have old : ∀ j, j < a' → 2 ≤ (s.B.Γ.p j).1 ∨ 2 ≤ (s.B.Γ.p j).1 + (s.B.Γ.p j).2 := fun j hj => by
    rcases Nat.lt_or_ge j s.B.a with q | q
    · have := foot j q.le; omega
    · have m := s.tag_mono j a' q hj.le (by omega)
      rcases sect j q (by omega) with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨e, -⟩ <;> omega
  exact ⟨a', aa, a5, x0, y0, after, e1, e2, up, foot, up', old⟩

end

end KagomeFront

#print axioms KagomeFront.cut3
