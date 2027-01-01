/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Outside
import KagomeFront.Assembled

/-! # ONE law for the assembled theorem: `lawI`, the closing law `lawK` with an invariant `I` of the lost cells as a parameter

`lawI ... I` = `lawK` (the law of the line, the arm, `K'`, the circuit in phase 7), a start has `1 <= x`, and `I ph past B lost` in every state of a try.  `I = True`: `lawK`; `I = OutK` in the phases 5, 6: `lawO`.
`unit_K`, `turned_K`, `fresh_K`, `start_K`: every move of the law of the line is a move of `lawK`, for EVERY set of lost points; so the invariant is the only thing that a move has to prove about the lost cells (`Keep`, HolesI.lean). -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Pic

variable {c : Params} {K Kf : ℝ} {Λ Λ' : Law} {x : ℕ → ℤ} {w W : ℤ} {f : List ℕ → ℕ → ℕ → ℕ}

/-! ## 1. Two laws, the same board -/

/-- the coins of a rule that does nothing -/
noncomputable def Coins.still (S : Type*) : Coins S (Fin 7) := ⟨fun _ i => if i = 6 then 1 else 0, fun t _ => t, fun _ i => by split_ifs <;> norm_num, fun _ => by simp⟩

structure SameB (s : State c K Kf Λ) (t : State c K Kf Λ') : Prop where
  ph : t.ph = s.ph
  clock : t.clock = s.clock
  start : t.start ↔ s.start
  V : t.V = s.V
  B : t.B = s.B
  tag : t.tag = s.tag

namespace SameB

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {C : Coins (State c K Kf Λ) ι} {C' : Coins (State c K Kf Λ') ι'} {s : State c K Kf Λ} {t : State c K Kf Λ'}

theorem symm (h : SameB s t) : SameB t s := ⟨h.ph.symm, h.clock.symm, h.start.symm, h.V.symm, h.B.symm, h.tag.symm⟩

theorem safe (h : SameB s t) (q : (ruleOf C).safe c s) : (ruleOf C').safe c t := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  change t.V - c.η * ((t.B.rr : ℤ) : ℝ) + c.J + c.K₁ + c.K₃ < c.η * (av (if t.ph ≤ 5 then (t.ph : ℤ) else 5) (t.B.Γ.p t.B.n) - ((t.B.rr : ℤ) : ℝ) - av (if t.ph ≤ 5 then (t.ph : ℤ) else 5) (t.B.Γ.p t.B.a)) ∧
    (∀ j, |av j (t.B.Γ.p t.B.o)| ≤ c.n / 2) ∧ (t.ph ≤ 5 → (9 : ℝ) ≤ ((t.B.rr : ℤ) : ℝ))
  rw [h1, h4, h5]
  exact q

theorem sector (h : SameB s t) (q : (ruleOf C).Sector c s) : (ruleOf C').Sector c t := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  change t.ph ≤ 5 → c.n / 524288 ≤ av ((if t.ph ≤ 5 then (t.ph : ℤ) else 5) - 1) (t.B.Γ.p t.B.o) ∧ c.n / 524288 ≤ av (if t.ph ≤ 5 then (t.ph : ℤ) else 5) (t.B.Γ.p t.B.o)
  rw [h1, h5]
  exact q

theorem failed (h : SameB s t) (q : (ruleOf C).failed c s) : (ruleOf C').failed c t := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  change t.ph = 0 ∧ ¬ t.start ∧ (c.δ * (c.lam + t.clock) < t.V - c.η * ((t.B.rr : ℤ) : ℝ) ∨
    av (if t.ph ≤ 5 then (t.ph : ℤ) else 5) (t.B.Γ.p t.B.n) - ((t.B.rr : ℤ) : ℝ) - av (if t.ph ≤ 5 then (t.ph : ℤ) else 5) (t.B.Γ.p t.B.a) < c.c₂ * (c.lam + t.clock))
  rw [h1, h2, h3, h4, h5]
  exact q

theorem round (h : SameB s t) (R : Round s) : Round t := by
  unfold Round; rw [h.tag, h.B]; exact R

theorem due (h : SameB s t) (R : Due s) : Due t := by
  unfold Due; rw [h.V, h.B]; exact R

end SameB

/-- the state as the law of the line sees it -/
theorem low_same (s : State c K Kf (lawK c K Kf Λ x W)) (h : s.ph ≤ 6) : SameB s s.mark.low := by
  obtain ⟨a, b, d, e, g, i, -⟩ := s.legal.1 h
  exact ⟨a, b, d, e, g, i⟩

/-- a state of another law with the same board; only `late` and `turn` may differ -/
def State.over (t : State c K Kf Λ) (late' turn' : Prop) (h1 : t.late → late') (h2 : turn' → late') (mk : Λ'.Mark) (lg : Λ'.legal t.ph t.clock t.start late' turn' t.V t.B t.tag mk) : State c K Kf Λ' where
  ph := t.ph
  clock := t.clock
  start := t.start
  late := late'
  turn := turn'
  V := t.V
  B := t.B
  tag := t.tag
  dir_eq := t.dir_eq
  below := t.below
  above := t.above
  cost_ge := t.cost_ge
  cost_last := t.cost_last
  late_of := fun a b d => h1 (t.late_of a b d)
  turn_late := h2
  tag_le := t.tag_le
  tag_mono := t.tag_mono
  mark := mk
  legal := lg
  fresh := t.fresh

/-! ## 2. Near `K'` -/

theorem adv4 (v : ℤ × ℤ) : advance 4 v = -v.1 - v.2 := by norm_num [advance, adv]
theorem adv5 (v : ℤ × ℤ) : advance 5 v = -v.2 := by norm_num [advance, adv]

theorem lft_two {v : ℤ × ℤ} {k : ℝ} : 2 * av 4 v ≤ av 5 v + k ↔ ((-2 * v.1 - v.2 : ℤ) : ℝ) ≤ k := by
  unfold av; rw [adv4, adv5]; push_cast; constructor <;> intro h <;> linarith

/-- the nodes of the arm that are cut before phase 5, or lie one row above `e_0`, are far on the left of `K'` -/
theorem old_left (Rm : Room c K Kf) (hm : 2 ≤ c.n / 1048576) (hW : (W : ℝ) + 2 ≤ c.n / 1048576) {s : State c K Kf Λ} (p4 : 4 ≤ s.ph) (p6 : s.ph ≤ 6) (R : Round s) {i : ℕ} (h1 : s.B.a ≤ i) (h2 : i ≤ s.B.o) (t5 : s.tag i ≤ 5)
    (y1 : (s.B.Γ.p i).2 ≤ 1) (h : s.tag i ≤ 4 ∨ (s.B.Γ.p i).2 = 1) : W < -2 * (s.B.Γ.p i).1 - (s.B.Γ.p i).2 := by
  have two : 2 ≤ s.tag i := (tag_two Rm R le_rfl s.B.a_le (State.above_zero Rm s p4 p6)).trans (s.tag_mono _ _ le_rfl h1 h2)
  obtain ⟨r1, r2⟩ := R i h1 h2 t5
  unfold av at r1 r2
  generalize s.B.Γ.p i = v at *
  rcases (show s.tag i = 2 ∨ s.tag i = 3 ∨ s.tag i = 4 ∨ s.tag i = 5 by omega) with e | e | e | e <;> rw [e] at r1 r2
  · rw [show advance ((2 : ℕ) : ℤ) v = v.2 by norm_num [advance, adv]] at r2
    have : (2 : ℤ) ≤ v.2 := by exact_mod_cast hm.trans r2
    omega
  · rw [show advance (((3 : ℕ) : ℤ) - 1) v = v.2 by norm_num [advance, adv]] at r1
    have : (2 : ℤ) ≤ v.2 := by exact_mod_cast hm.trans r1
    omega
  · rw [show advance (((4 : ℕ) : ℤ) - 1) v = -v.1 by norm_num [advance, adv]] at r1
    rw [show advance ((4 : ℕ) : ℤ) v = -v.1 - v.2 by norm_num [advance, adv]] at r2
    have a : W + 2 ≤ -v.1 := by exact_mod_cast hW.trans r1
    have b : (2 : ℤ) ≤ -v.1 - v.2 := by exact_mod_cast hm.trans r2
    omega
  · rw [show advance ((5 : ℕ) : ℤ) v = -v.2 by norm_num [advance, adv]] at r2
    have : (2 : ℤ) ≤ -v.2 := by exact_mod_cast hm.trans r2
    omega

theorem small_le {B : Board} {n : ℝ} (h : 6 ≤ n) (S : B.Small n) : ∀ i, B.a ≤ i → i ≤ B.o → ∀ j, av j (B.Γ.p i) ≤ n := fun i h1 h2 j => by
  rcases h2.lt_or_eq with q | rfl
  · have := (abs_le.1 (S.chain i h1 q j)).2; linarith
  · have := (abs_le.1 (S.front j)).2; linarith

/-! ## 3. The moves of the law of the line are moves of `lawK`, whatever is lost -/

/-- **one unit** -/
theorem unit_K (Rm : Room c K Kf) (hm : 2 ≤ c.n / 1048576) (hW : (W : ℝ) + 2 ≤ c.n / 1048576) (hW2 : (W : ℝ) ≤ c.K₂) (s : State c K Kf (lawK c K Kf (lawF f c.n) x W)) (h5 : s.ph ≤ 5) (ns : ¬ s.start) (nt : ¬ s.turn)
    (R : 1 ≤ s.ph → Round s) {t : State c K Kf (lawF f c.n)} (M : UnitMove s.mark.low t) (L : Set (ℤ × ℤ)) :
    ∃ t' : State c K Kf (lawK c K Kf (lawF f c.n) x W), UnitMove s t' ∧ t'.V = t.V ∧ t'.B = t.B ∧ t'.mark = ⟨t, s.mark.past, L⟩ ∧ (s.ph ≤ 4 → (t'.turn ↔ t.turn)) := by
  have H := low_same s (by omega)
  have tp : t.ph = s.ph := M.ph.trans H.ph
  have path : Ahead s.B t.B ∨ Renew s.B t.B := by rw [← H.B]; exact M.path
  have gg : t.B.g = s.B.g := by rw [← H.B]; exact M.g
  obtain ⟨L1, L2, L3, L4, L5, L6, L7⟩ := s.legal
  obtain ⟨F, -⟩ := L3 ns (by omega)
  have F' : s.mark.past.Fits x c.n t.B t.tag := Past.Fits.unit (s := s.mark.low) (by rw [H.B, H.tag]; exact F) M
  have n0 : 6 ≤ c.n := by rw [le_div_iff₀ (by norm_num)] at hm; linarith
  obtain ⟨-, -, Sm, -⟩ := t.legal.2 M.start (by omega)
  have size := small_le n0 Sm
  have goal : c.n ≤ av t.B.g (t.B.Γ.p t.B.n) := by
    have a := L4 ns h5
    have b := (move_goal gg path).1
    unfold av at a ⊢; rw [gg, b]; exact a
  have tagM : ∀ i, t.B.a ≤ i → i ≤ t.B.o → (i ≤ s.B.o ∧ t.B.Γ.p i = s.B.Γ.p i ∧ t.tag i = s.tag i) ∨ (t.B.o ≤ i + 2 ∧ t.tag i = t.ph) := by rw [← H.B, ← H.tag]; exact M.tag
  have lateM : t.late → s.mark.low.late ∨ 2 * av (s.B.g - 1) (t.B.Γ.p t.B.o) ≤ av s.B.g (t.B.Γ.p t.B.o) + c.K₂ := by rw [← H.B]; exact M.late
  have clk : t.clock = s.clock + 1 := by rw [M.clock, H.clock]
  rcases Nat.lt_or_ge s.ph 5 with p | p
  · have iffs := (L1 (by omega)).2.2.2.2.2.2 (by omega)
    exact ⟨State.over t t.late t.turn id t.turn_late ⟨t, s.mark.past, L⟩ ⟨fun _ => ⟨rfl, rfl, Iff.rfl, rfl, rfl, rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩, fun h => absurd h M.start, fun _ _ => ⟨F', size⟩, fun _ _ => goal, fun _ h => absurd h (by omega),
      fun _ h => absurd h (by omega), fun h => absurd h (by omega)⟩, ⟨by omega, tp, M.start, clk, path, tagM, fun l => (lateM l).imp iffs.1.1 id, fun l => M.late' (iffs.1.2 l)⟩, rfl, rfl, rfl, fun _ => Iff.rfl⟩
  · have p5 : s.ph = 5 := by omega
    have g5 : s.B.g = 5 := by rw [s.dir_eq, if_pos (by omega), p5]; rfl
    obtain ⟨t1, t2, -, t4⟩ := L5 ns p5
    have snl : ¬ s.late := fun h => nt (t1.2 h)
    have lnl : ¬ s.mark.low.late := fun h => snl (t2.2 (Or.inl h))
    have fr : W < -2 * (s.B.Γ.p s.B.o).1 - (s.B.Γ.p s.B.o).2 := by by_contra h; exact snl (t2.2 (Or.inr (by omega)))
    have R := R (by omega)
    have on := s.B.o_lt
    have on' := t.B.o_lt
    have old : ∀ i, s.B.a ≤ i → i ≤ s.B.o → (s.B.Γ.p i).2 ≤ 1 → W - 2 < -2 * (s.B.Γ.p i).1 - (s.B.Γ.p i).2 := fun i h1 h2 y1 => by
      rcases (show (s.B.Γ.p i).2 ≤ 0 ∨ (s.B.Γ.p i).2 = 1 by omega) with y | y
      · exact (t4 i h1 h2 y).2 snl
      · have := old_left Rm hm hW (by omega) (by omega) R h1 h2 (by have := s.tag_le i h1 h2; omega) y1 (Or.inr y)
        omega
    have new : ∀ i, t.B.a ≤ i → i ≤ t.B.o → (t.B.Γ.p i).2 ≤ 0 → W - 2 < -2 * (t.B.Γ.p i).1 - (t.B.Γ.p i).2 ∨ (i = t.B.o ∧ W - 4 < -2 * (t.B.Γ.p i).1 - (t.B.Γ.p i).2) := by
      intro i h1 h2 y
      rcases path with A | ⟨y₀, V⟩
      · rw [A.a] at h1
        have := A.le; have An := A.n
        rcases (show i ≤ s.B.o ∨ i = s.B.o + 1 ∨ i = s.B.o + 1 + 1 by omega) with q | rfl | rfl
        · rw [A.p i (by omega)] at y ⊢; exact Or.inl (old i h1 q (by omega))
        · rw [A.p _ (by omega)]; have := nb_cases (s.B.Γ.nb (i := s.B.o) (by omega)); left; omega
        · have a := nb_cases (s.B.Γ.nb (i := s.B.o) (by omega)); have b := nb_cases (s.B.Γ.nb (i := s.B.o + 1) (by omega))
          refine Or.inr ⟨by omega, ?_⟩
          rw [A.p _ (by omega)]; omega
      · rw [V.a] at h1
        have v1 := V.y_le; have v2 := V.o_le; have v3 := V.y_lt; have v4 := V.a_le
        have yv : ∀ i', s.B.a ≤ i' → i' ≤ y₀ → (s.B.Γ.p i').2 ≤ 1 → W - 2 < -2 * (s.B.Γ.p i').1 - (s.B.Γ.p i').2 := fun i' a1 a2 a3 => by
          rcases (show i' ≤ s.B.o ∨ i' = s.B.o + 1 by omega) with q | rfl
          · exact old i' a1 q a3
          · have := nb_cases (s.B.Γ.nb (i := s.B.o) (by omega)); omega
        rcases Nat.lt_or_ge y₀ i with q | q
        · obtain rfl : i = y₀ + 1 := by omega
          have a := nb_cases (t.B.Γ.nb (i := y₀) (by omega))
          rw [V.p y₀ le_rfl] at a
          have := yv y₀ v4 le_rfl (by omega)
          exact Or.inr ⟨by omega, by omega⟩
        · rw [V.p i q] at y ⊢; exact Or.inl (yv i h1 q (by omega))
    have le : (t.late ∨ -2 * (t.B.Γ.p t.B.o).1 - (t.B.Γ.p t.B.o).2 ≤ W) → ((-2 * (t.B.Γ.p t.B.o).1 - (t.B.Γ.p t.B.o).2 : ℤ) : ℝ) ≤ c.K₂ := by
      rintro (l | l)
      · rcases lateM l with q | q
        · exact absurd q lnl
        · rw [g5, show (5 : ℤ) - 1 = 4 by norm_num] at q; exact lft_two.1 q
      · exact (Int.cast_le.2 l).trans hW2
    have le' : (t.late ∨ -2 * (t.B.Γ.p t.B.o).1 - (t.B.Γ.p t.B.o).2 ≤ W) → 2 * av (s.B.g - 1) (t.B.Γ.p t.B.o) ≤ av s.B.g (t.B.Γ.p t.B.o) + c.K₂ := fun l => by
      rw [g5, show (5 : ℤ) - 1 = 4 by norm_num]; exact lft_two.2 (le l)
    refine ⟨State.over t (t.late ∨ -2 * (t.B.Γ.p t.B.o).1 - (t.B.Γ.p t.B.o).2 ≤ W) (t.late ∨ -2 * (t.B.Γ.p t.B.o).1 - (t.B.Γ.p t.B.o).2 ≤ W) Or.inl id ⟨t, s.mark.past, L⟩
      ⟨fun _ => ⟨rfl, rfl, Iff.rfl, rfl, rfl, rfl, fun q => absurd (tp.trans p5) q⟩, fun h => absurd h M.start, fun _ _ => ⟨F', size⟩, fun _ _ => goal, fun _ _ => ⟨Iff.rfl, Iff.rfl, le, fun i h1 h2 y => ⟨?_, fun nl => ?_⟩⟩,
      fun _ h => absurd h (by omega), fun h => absurd h (by omega)⟩, ⟨by omega, tp, M.start, clk, path, tagM, fun l => Or.inr (le' l), fun l => absurd l snl⟩, rfl, rfl, rfl, fun h => absurd h (by omega)⟩
    · rcases new i h1 h2 y with q | q <;> omega
    · rcases new i h1 h2 y with q | ⟨rfl, q⟩
      · exact q
      · have : ¬ -2 * (t.B.Γ.p t.B.o).1 - (t.B.Γ.p t.B.o).2 ≤ W := fun h => nl (Or.inr h)
        omega

/-- **step (b)** -/
theorem turned_K (Rm : Room c K Kf) (hm : 2 ≤ c.n / 1048576) (hW : (W : ℝ) + 2 ≤ c.n / 1048576) (hW2 : (W : ℝ) ≤ c.K₂) (s : State c K Kf (lawK c K Kf (lawF f c.n) x W)) (h4 : s.ph ≤ 4) (ns : ¬ s.start) (tu : s.turn)
    (R : Round s) {t : State c K Kf (lawF f c.n)} (M : TurnMove s.mark.low t) (L : Set (ℤ × ℤ)) :
    ∃ t' : State c K Kf (lawK c K Kf (lawF f c.n) x W), TurnMove s t' ∧ t'.B = t.B ∧ t'.mark.low = t ∧ t'.mark.lost = L ∧ ∀ i, i ≤ s.mark.past.e → t'.mark.past.p i = s.mark.past.p i := by
  have H := low_same s (by omega)
  have tp : t.ph = s.ph + 1 := by rw [M.ph, H.ph]
  obtain ⟨L1, L2, L3, L4, L5, L6, L7⟩ := s.legal
  obtain ⟨F, sz⟩ := L3 ns (by omega)
  have n0 : 1048576 ≤ c.n := by rw [le_div_iff₀ (by norm_num)] at hm; linarith
  obtain ⟨A', F', ext⟩ := Past.Fits.turn (s := s.mark.low) (A := s.mark.past) (x := x) (n := c.n) n0 (H.round R) (by rw [H.B]; exact sz) (by rw [H.B, H.tag]; exact F) M
  obtain ⟨-, -, Sm, -⟩ := t.legal.2 M.start (by omega)
  have size := small_le (by linarith) Sm
  have gt : t.B.g = s.B.g + 1 := by rw [t.dir_eq, s.dir_eq, if_pos (by omega), if_pos (by omega), tp]; push_cast; ring
  have far : c.n ≤ av (s.B.g + 1) (t.B.Γ.p t.B.n) := by rw [← H.B]; exact M.far
  have iffs := (L1 (by omega)).2.2.2.2.2.2 (by omega)
  have lateM : t.late → 2 * av s.B.g (t.B.Γ.p t.B.o) ≤ av (s.B.g + 1) (t.B.Γ.p t.B.o) + c.K₂ := by rw [← H.B]; exact M.late
  have costM : t.V ≤ c.η * (av (s.B.g + 1) (t.B.Γ.p t.B.n) - av (s.B.g + 1) (t.B.Γ.p t.B.o)) + c.K₂ * (1 + (s.V - c.η * ((s.B.rr : ℤ) : ℝ)) + c.K₁) := by rw [← H.B, ← H.V]; exact M.cost
  have chainM : ∃ a' m, s.B.a ≤ a' ∧ t.B.o = t.B.a + m ∧ a' + m ≤ s.B.o ∧ s.B.o ≤ a' + m + 1 ∧ ∀ i, i ≤ m → t.B.Γ.p (t.B.a + i) = s.B.Γ.p (a' + i) ∧ t.tag (t.B.a + i) = s.tag (a' + i) := by rw [← H.B, ← H.tag]; exact M.chain
  rcases Nat.lt_or_ge s.ph 4 with p | p
  · exact ⟨State.over t t.late t.turn id t.turn_late ⟨t, A', L⟩ ⟨fun _ => ⟨rfl, rfl, Iff.rfl, rfl, rfl, rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩, fun h => absurd h M.start, fun _ _ => ⟨F', size⟩, fun _ _ => by rw [gt]; exact far, fun _ h => absurd h (by omega),
      fun _ h => absurd h (by omega), fun h => absurd h (by omega)⟩, ⟨tu, h4, tp, M.start, chainM, far, costM, lateM⟩, rfl, rfl, rfl, ext⟩
  · have g4 : s.B.g = 4 := by rw [s.dir_eq, if_pos (by omega), show s.ph = 4 by omega]; rfl
    have new : ∀ i, t.B.a ≤ i → i ≤ t.B.o → (t.B.Γ.p i).2 ≤ 0 → W < -2 * (t.B.Γ.p i).1 - (t.B.Γ.p i).2 := by
      intro i h1 h2 y
      obtain ⟨a', m, c1, c2, c3, c4, c5⟩ := chainM
      obtain ⟨i', rfl⟩ : ∃ i', i = t.B.a + i' := ⟨i - t.B.a, by omega⟩
      rw [(c5 i' (by omega)).1] at y ⊢
      have tl := s.tag_le (a' + i') (by omega) (by omega)
      exact old_left Rm hm hW p (by omega) R (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    have le : (t.late ∨ -2 * (t.B.Γ.p t.B.o).1 - (t.B.Γ.p t.B.o).2 ≤ W) → ((-2 * (t.B.Γ.p t.B.o).1 - (t.B.Γ.p t.B.o).2 : ℤ) : ℝ) ≤ c.K₂ := by
      rintro (l | l)
      · have q := lateM l
        rw [g4, show (4 : ℤ) + 1 = 5 by norm_num] at q; exact lft_two.1 q
      · exact (Int.cast_le.2 l).trans hW2
    have le' : (t.late ∨ -2 * (t.B.Γ.p t.B.o).1 - (t.B.Γ.p t.B.o).2 ≤ W) → 2 * av s.B.g (t.B.Γ.p t.B.o) ≤ av (s.B.g + 1) (t.B.Γ.p t.B.o) + c.K₂ := fun l => by
      rw [g4, show (4 : ℤ) + 1 = 5 by norm_num]; exact lft_two.2 (le l)
    refine ⟨State.over t (t.late ∨ -2 * (t.B.Γ.p t.B.o).1 - (t.B.Γ.p t.B.o).2 ≤ W) (t.late ∨ -2 * (t.B.Γ.p t.B.o).1 - (t.B.Γ.p t.B.o).2 ≤ W) Or.inl id ⟨t, A', L⟩
      ⟨fun _ => ⟨rfl, rfl, Iff.rfl, rfl, rfl, rfl, fun q => absurd (show t.ph = 5 by omega) q⟩, fun h => absurd h M.start, fun _ _ => ⟨F', size⟩, fun _ _ => by rw [gt]; exact far, fun _ _ => ⟨Iff.rfl, Iff.rfl, le, fun i h1 h2 y => ?_⟩,
      fun _ h => absurd h (by omega), fun h => absurd h (by omega)⟩, ⟨tu, h4, tp, M.start, chainM, far, costM, le'⟩, rfl, rfl, rfl, ext⟩
    · have := new i h1 h2 y
      exact ⟨by omega, fun _ => by omega⟩

/-- all advances of the node of `K'` in the row `-a` are at most `a` -/
theorem kn_size (k : KLine x w) (a : ℕ) (j : ℤ) : |av j (kn x a)| ≤ a := by
  have l := k.lip 0 a
  rw [k.zero, Nat.zero_add] at l
  have h : advance j (kn x a) ≤ a ∧ -(a : ℤ) ≤ advance j (kn x a) := by
    change adv j (x a) (-(a : ℤ)) ≤ _ ∧ _ ≤ adv j (x a) (-(a : ℤ))
    unfold adv
    split_ifs <;> constructor <;> omega
  unfold av
  rw [abs_le]
  exact ⟨by exact_mod_cast h.2, by exact_mod_cast h.1⟩

/-- **a start state at every node of `K'` below `e_0`** (depth at most `n / 4`), with any lost points -/
theorem start_K (k : KLine x w) (wK : (w : ℝ) ≤ c.K₂) {a : ℕ} (a1 : 1 ≤ a) (an : (a : ℝ) ≤ c.n / 4) (L : Set (ℤ × ℤ)) :
    ∃ t : State c K Kf (lawK c K Kf (lawF f c.n) x W), t.start ∧ t.ph = 0 ∧ t.B.Γ.p t.B.a = kn x a ∧ t.mark.lost = L ∧ t.B.a = t.B.o ∧ ∀ k, t.B.Γ.D k = 0 := by
  have l := k.lip 0 a
  rw [k.zero, Nat.zero_add] at l
  obtain ⟨i', hi'⟩ := Int.eq_ofNat_of_zero_le l.1
  obtain ⟨i, hi⟩ : ∃ i : ℕ, a = i + i' := ⟨a - i', by omega⟩
  have e : kn x a = ((i' : ℤ), -(i : ℤ) - i') := by unfold kn; rw [hi']; refine Prod.ext rfl ?_; change -(a : ℤ) = -(i : ℤ) - i'; omega
  have m := k.mid a
  have hb : |(i : ℝ) - i'| ≤ c.K₂ := by
    have q1 : (i : ℤ) - i' ≤ w := by omega
    have q2 : (i' : ℤ) - i ≤ w := by omega
    have q1 : (i : ℝ) - i' ≤ w := by exact_mod_cast q1
    have q2 : (i' : ℝ) - i ≤ w := by exact_mod_cast q2
    rw [abs_le]; constructor <;> linarith
  obtain ⟨B, hB⟩ : ∃ B, B = Board.straight ((i' : ℤ), -(i : ℤ) - i') 1 1 2 le_rfl le_rfl (by omega) := ⟨_, rfl⟩
  have pa : B.Γ.p B.a = ((i' : ℤ), -(i : ℤ) - i') := by
    rw [hB]; refine Prod.ext ?_ rfl
    change (i' : ℤ) + ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = i'; ring
  have g0 : B.g = 0 := by rw [hB]; rfl
  have ao : B.a = B.o := by rw [hB]; rfl
  have D0 : ∀ k, B.Γ.D k = 0 := fun k => by rw [hB]; rfl
  let t : State c K Kf (lawF f c.n) := ⟨0, 0, True, False, False, 0, B, fun _ => 0, g0, fun _ => ⟨i, i', pa, fun _ => hb⟩, fun p _ => by omega, fun n _ => (n trivial).elim, fun n _ => (n trivial).elim, fun _ n => (n trivial).elim,
    id, fun _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, (), ⟨fun _ j => by rw [pa, ← e]; exact (kn_size k a j).trans an, fun h => absurd trivial h⟩, fun _ n => (n trivial).elim⟩
  exact ⟨State.over t False False id id ⟨t, ⟨0, fun _ => kn x a, fun _ => 0⟩, L⟩ ⟨fun _ => ⟨rfl, rfl, Iff.rfl, rfl, rfl, rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩, fun _ => ⟨a, a1, pa.trans e.symm⟩, fun h => absurd trivial h, fun h => absurd trivial h, fun h => absurd trivial h,
    fun h => absurd trivial h, fun h => absurd h (by norm_num)⟩, trivial, rfl, pa.trans e.symm, rfl, ao, D0⟩

/-- **a try has begun** at the node `a` of `K'`: the memory of the arm is this node -/
def freshOver (t : State c K Kf (lawF f c.n)) (p0 : t.ph = 0) (ns : ¬ t.start) (n0 : 6 ≤ c.n) (far : c.n ≤ av 0 (t.B.Γ.p t.B.n)) {a : ℕ} (a1 : 1 ≤ a) (xa : 1 ≤ x a) (e : t.B.Γ.p t.B.a = kn x a) (sz : ∀ j, av j (kn x a) ≤ c.n) (L : Set (ℤ × ℤ)) :
    State c K Kf (lawK c K Kf (lawF f c.n) x W) :=
  State.over t t.late t.turn id t.turn_late ⟨t, ⟨0, fun _ => kn x a, fun _ => 0⟩, L⟩ ⟨fun _ => ⟨rfl, rfl, Iff.rfl, rfl, rfl, rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩, fun h => absurd h ns,
    fun _ _ => ⟨⟨⟨a, a1, rfl⟩, rfl, e.symm, Nat.zero_le _, fun i h => absurd h (Nat.not_lt_zero _), fun i _ => ⟨Nat.zero_le _, fun _ => by
      constructor
      · change 1 ≤ advance (((0 : ℕ) : ℤ) - 1) (x a, -(a : ℤ))
        rw [show advance (((0 : ℕ) : ℤ) - 1) (x a, -(a : ℤ)) = a by norm_num [advance, adv]]; exact_mod_cast a1
      · change 1 ≤ advance ((0 : ℕ) : ℤ) (x a, -(a : ℤ))
        rw [show advance ((0 : ℕ) : ℤ) (x a, -(a : ℤ)) = x a by norm_num [advance, adv]]; exact xa, fun h => absurd h (by norm_num)⟩, fun _ _ => sz⟩, small_le n0 (t.legal.2 ns (by omega)).2.2.1⟩,
    fun _ _ => by rw [t.dir_eq, if_pos (by omega), p0]; exact far, fun _ h => absurd h (by omega), fun _ h => absurd h (by omega), fun h => absurd h (by omega)⟩

/-- the row in which `K'` has a given first coordinate -/
theorem KLine.reach (k : KLine x w) {v : ℤ} (v0 : 0 ≤ v) : ∀ A : ℕ, v ≤ x A → ∃ a, a ≤ A ∧ x a = v
  | 0, h => ⟨0, le_rfl, by have := k.zero; omega⟩
  | A + 1, h => by
    rcases k.step A with q | q
    · obtain ⟨a, a1, a2⟩ := k.reach v0 A (by omega)
      exact ⟨a, by omega, a2⟩
    · rcases (show v ≤ x A ∨ v = x (A + 1) by omega) with r | r
      · obtain ⟨a, a1, a2⟩ := k.reach v0 A r
        exact ⟨a, by omega, a2⟩
      · exact ⟨A + 1, le_rfl, r.symm⟩

end KagomeFront

#print axioms KagomeFront.unit_K
#print axioms KagomeFront.turned_K
#print axioms KagomeFront.start_K
#print axioms KagomeFront.freshOver
