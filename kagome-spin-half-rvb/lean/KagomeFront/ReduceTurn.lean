/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.ReducePlan
import KagomeFront.Reduce
import KagomeFront.Use

/-! # The board in the frame of the pictures

`Board.turned`: the path of a board moved so that the front is `(0, 0)` and turned so that the plan begins in the direction `0`.  `nd_turned`: the nodes `nd B.back j` of the pictures are its nodes `o - j`.
`Board.setting`: it satisfies the hypotheses of `joining_plan` and `ending_plan`. -/

namespace KagomeFront

open Pic

/-- `v` in the frame `u D`, `u (D + 1)` -/
def turnV (D : ℤ) (v : ℤ × ℤ) : ℤ × ℤ := (advance D v, advance (D + 2) v)

theorem turnV_u (D d : ℤ) : turnV D (u d) = u (d - D) := by
  have h1 : 0 ≤ D % 6 := by omega
  have h1' : D % 6 < 6 := by omega
  have h2 : 0 ≤ d % 6 := by omega
  have h2' : d % 6 < 6 := by omega
  change (adv D (ux d) (uy d), adv (D + 2) (ux d) (uy d)) = (ux (d - D), uy (d - D))
  rw [adv_mod (g := D) (g' := D % 6) (by omega), adv_mod (g := D + 2) (g' := D % 6 + 2) (by omega), ux_mod (d := d - D) (d' := d % 6 - D % 6) (by omega), uy_mod (d := d - D) (d' := d % 6 - D % 6) (by omega),
    ux_mod (d := d) (d' := d % 6) (by omega), uy_mod (d := d) (d' := d % 6) (by omega)]
  generalize D % 6 = c at *
  generalize d % 6 = k at *
  interval_cases c <;> interval_cases k <;> decide

theorem turnV_adv (g D : ℤ) (v : ℤ × ℤ) : advance (g - D) (turnV D v) = advance g v := by
  obtain ⟨x, y⟩ := v
  have h1 : 0 ≤ D % 6 := by omega
  have h1' : D % 6 < 6 := by omega
  have h2 : 0 ≤ g % 6 := by omega
  have h2' : g % 6 < 6 := by omega
  change adv (g - D) (adv D x y) (adv (D + 2) x y) = adv g x y
  rw [adv_mod (g := g - D) (g' := g % 6 - D % 6) (by omega), adv_mod (g := D) (g' := D % 6) (by omega), adv_mod (g := D + 2) (g' := D % 6 + 2) (by omega), adv_mod (g := g) (g' := g % 6) (by omega)]
  generalize D % 6 = c at *
  generalize g % 6 = k at *
  interval_cases c <;> interval_cases k <;> simp [adv] <;> omega

theorem turnV_add (D : ℤ) (p q : ℤ × ℤ) : turnV D (p + q) = turnV D p + turnV D q := Prod.ext (advance_add _ p q) (advance_add _ p q)

theorem adv_zero (g : ℤ) : adv g 0 0 = 0 := by unfold adv; split_ifs <;> rfl

theorem turnV_zero (D : ℤ) : turnV D 0 = (0, 0) := Prod.ext (adv_zero D) (adv_zero (D + 2))

theorem turnV_inj {D : ℤ} {p q : ℤ × ℤ} (h : turnV D p = turnV D q) : p = q := point_eq (e := D) (congrArg Prod.fst h) (congrArg Prod.snd h)

namespace Pic

theorem rest_ge : ∀ {l : List ℕ}, Rest l → ∀ x ∈ l, 2 ≤ x
  | [], h => absurd h (by simp [Rest])
  | [L], h => by
    have h : 7 ≤ L := h
    intro x hx
    rw [List.mem_singleton] at hx; omega
  | L :: L' :: q, h => by
    obtain ⟨h1, h2⟩ := h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact rest_ge h2 x hx

theorem lengths_pos {l : List ℕ} (h : Lengths l) : l ≠ [] ∧ ∀ x ∈ l, 1 ≤ x := by
  match l, h with
  | [L], h =>
    have h : 8 ≤ L := h
    exact ⟨by simp, fun x hx => by rw [List.mem_singleton] at hx; omega⟩
  | L :: L' :: q, h =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨by simp, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · have := rest_ge h2 x hx; omega

end Pic

namespace Board

variable (B : Board)

/-- the path of the board in the frame of the pictures -/
def turned : Walk B.n where
  p i := turnV (B.Γ.D B.o) (B.Γ.p i - B.Γ.p B.o)
  D i := B.Γ.D i - B.Γ.D B.o
  step i hi := by
    change turnV _ (B.Γ.p (i + 1) - B.Γ.p B.o) = turnV _ (B.Γ.p i - B.Γ.p B.o) + u (B.Γ.D i - B.Γ.D B.o)
    rw [B.Γ.step i hi, ← turnV_u, ← turnV_add]; congr 1; abel
  simple i j hij hj h := B.Γ.simple i j hij hj (sub_left_inj.1 (turnV_inj h))
  turn i hi := by
    have := B.Γ.turn i hi
    change -2 ≤ (B.Γ.D (i + 1) - B.Γ.D B.o) - (B.Γ.D i - B.Γ.D B.o) ∧ (B.Γ.D (i + 1) - B.Γ.D B.o) - (B.Γ.D i - B.Γ.D B.o) ≤ 2
    omega

/-- final direction in the frame of the pictures -/
def gt : ℤ := B.g - B.Γ.D B.o

theorem turned_adv (i : ℕ) : advance B.gt (B.turned.p i) = advance B.g (B.Γ.p i) - advance B.g (B.Γ.p B.o) := by
  change advance (B.g - B.Γ.D B.o) (turnV _ (B.Γ.p i - B.Γ.p B.o)) = _
  rw [turnV_adv]; exact adv_sub _ _ _ _ _

theorem turned_front : B.turned.p B.o = (0, 0) := by
  change turnV _ (B.Γ.p B.o - B.Γ.p B.o) = _
  rw [sub_self]; exact turnV_zero _

theorem nd_turned : ∀ j, j ≤ B.o → nd B.back j = B.turned.p (B.o - j)
  | 0, _ => B.turned_front.symm
  | j + 1, h => by
    have ho := B.o_lt
    have s := B.turned.step (B.o - (j + 1)) (by omega)
    rw [show B.o - (j + 1) + 1 = B.o - j by omega, ← nd_turned j (by omega)] at s
    have e : B.back j = B.turned.D (B.o - (j + 1)) := by change B.Γ.D (B.o - 1 - j) - _ = B.Γ.D (B.o - (j + 1)) - _; rw [show B.o - 1 - j = B.o - (j + 1) by omega]
    change nd B.back j - u (B.back j) = _
    rw [e, s, add_sub_cancel_right]

theorem back_turned {j : ℕ} (h : j < B.o) : B.back j = B.turned.D (B.o - (j + 1)) := by
  change B.Γ.D (B.o - 1 - j) - _ = B.Γ.D (B.o - (j + 1)) - _; rw [show B.o - 1 - j = B.o - (j + 1) by omega]

theorem out_turned {j : ℕ} (h : j ≤ B.o) : out B.back j = B.turned.D (B.o - j) := by
  cases j with
  | zero => change 0 = B.Γ.D B.o - B.Γ.D B.o; ring
  | succ j => exact B.back_turned (by omega)

variable {B}

/-- the hypotheses of `joining_plan` and `ending_plan` -/
def setting {l : List ℕ} {F : List ℤ} (hl : B.Rays l) (hF : F <+: dirs 0 l) (h0 : 0 < F.length) : Setting B.n B.a B.o B.gt F where
  Γ := B.turned
  a_pos := B.a_pos
  a_le := B.a_le
  front := B.turned_front
  known t ht := by
    obtain ⟨Z, hZ⟩ := hF
    have h1 : F.length + Z.length = B.n - B.o := by rw [← hl.1, ← hZ, List.length_append]
    have := hl.2 t (by omega)
    change B.Γ.D (B.o + t) - B.Γ.D B.o = _
    rw [this, ← hZ, getD_left _ _ ht]; ring
  fits_in := by have := hF.length_le; have := hl.1; have := B.o_lt; omega
  posF := h0
  rightF k h1 h2 := by
    change B.Γ.D (k + 1) - B.Γ.D B.o = B.Γ.D k - B.Γ.D B.o ∨ B.Γ.D (k + 1) - B.Γ.D B.o = B.Γ.D k - B.Γ.D B.o - 1
    rcases B.right k h1 h2 with h | h <;> omega
  base i hi := by rw [turned_adv, turned_adv]; have := B.base i hi; omega
  target i hi := by rw [turned_adv, turned_adv]; have := B.target' i hi; omega

theorem gt_eq {l : List ℕ} (hl : B.Rays l) (hL : Lengths l) : B.gt = 1 - l.length := by
  obtain ⟨h1, h2⟩ := lengths_pos hL
  have h3 := dirs_last l 0 h1 h2
  have h4 := hl.1
  have ho := B.o_lt
  have h5 := hl.2 (B.n - B.o - 1) (by omega)
  have h6 := B.last (B.o + (B.n - B.o - 1)) (by omega)
  rw [h4] at h3
  rw [h3] at h5
  unfold gt; omega

/-- the plan as a path of the pictures -/
theorem plan_node {l : List ℕ} (hl : B.Rays l) {t : ℕ} (ht : t ≤ (dirs 0 l).length) : B.turned.p (B.o + t) = node (0, 0) (dirs 0 l) t := by
  have h0 : 0 < (dirs 0 l).length := by have := hl.1; have := B.o_lt; omega
  exact (setting hl (List.prefix_refl _) h0).node_F t ht

theorem plan_end {l : List ℕ} (hl : B.Rays l) : B.turned.p B.n = lastNode (0, 0) (dirs 0 l) := by
  have := hl.1
  have := B.o_lt
  rw [lastNode_eq, ← plan_node hl le_rfl]; congr 1; omega

theorem turned_tips (h : B.TipsFree) : ∀ k, B.o ≤ k → k + 1 < B.n → B.turned.D (k + 1) = B.turned.D k - 1 → ∀ i, i ≤ B.n → B.turned.p i ≠ B.turned.p (k + 1) + u (B.turned.D k) := by
  intro k h1 h2 h3 i hi heq
  have h3 : B.Γ.D (k + 1) - B.Γ.D B.o = B.Γ.D k - B.Γ.D B.o - 1 := h3
  refine h k h1 h2 (by omega) i hi ?_
  have heq : turnV _ (B.Γ.p i - B.Γ.p B.o) = turnV _ (B.Γ.p (k + 1) - B.Γ.p B.o) + u (B.Γ.D k - B.Γ.D B.o) := heq
  rw [← turnV_u, ← turnV_add] at heq
  have := turnV_inj heq
  rw [show B.Γ.p (k + 1) - B.Γ.p B.o + u (B.Γ.D k) = B.Γ.p (k + 1) + u (B.Γ.D k) - B.Γ.p B.o by abel] at this
  exact sub_left_inj.1 this

/-- the chain and the base path are far from the target line -/
theorem chain_far {l : List ℕ} (hl : B.Rays l) (hL : Lengths l) (hao : B.a < B.o) (far : ∀ j, j < B.o - B.a → Far ⟨true, l, 0⟩ B.back j) :
    (∀ i, i < B.o → advance B.gt (B.turned.p i) + 8 ≤ advance B.gt (B.turned.p B.n)) ∧ advance B.gt (B.turned.p B.o) + 7 ≤ advance B.gt (B.turned.p B.n) := by
  have key : ∀ i, B.a ≤ i → i < B.o → advance B.gt (B.turned.p i) + 8 ≤ advance B.gt (B.turned.p B.n) := by
    intro i h1 h2
    have h := (far (B.o - 1 - i) (by omega)).open_
    rw [nd_turned B _ (by omega), show B.o - (B.o - 1 - i + 1) = i by omega] at h
    by_contra c
    refine h (Or.inl ⟨⟨rfl, ?_⟩, ?_⟩)
    · have := (lengths_pos hL).1
      change 0 ≠ l.length
      intro h0; exact this (List.length_eq_zero_iff.1 h0.symm)
    · have e : Beg.g ⟨true, l, 0⟩ = B.gt := (gt_eq hl hL).symm
      rw [e, ← plan_end hl]; omega
  have ho := B.o_lt
  constructor
  · intro i hi
    rcases Nat.lt_or_ge i B.a with c | c
    · have h1 := key B.a le_rfl hao
      have h2 := B.slit i c.le
      rw [turned_adv] at h1 ⊢
      omega
    · exact key i c hi
  · have h1 := key (B.o - 1) (by omega) (by omega)
    have h2 := VirtualPlan.advance_step' B.turned B.gt (show B.o - 1 < B.n by omega)
    have h3 := adv_le_one B.gt (B.turned.D (B.o - 1))
    rw [show B.o - 1 + 1 = B.o by omega] at h2
    omega

end Board

end KagomeFront
