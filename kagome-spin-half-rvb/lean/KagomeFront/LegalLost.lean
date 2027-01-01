/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LegalRays
import KagomeFront.ReduceCost
import KagomeFront.ReduceTurn

/-! # The dead nodes on a board

`Board.dead`: the dead nodes of the pictures after the loss of step `i`, on the board.  `Board.Loss.lost`: with them the board satisfies `Lost`, the hypotheses of the procedure of Lemma 7.4, at the front
`o + i / 3`.  So `Legalise` follows from `FirstPlan` (LegalPicture): the plan of the picture, moved to the board, gives `Done1` (`Setting.done` in the frame of the pictures). -/

namespace KagomeFront

open Cost Pic

theorem dead_box {c i : ℕ} {q : ℤ × ℤ} (hi : i < 6) (h : Pic.dead c i q = true) : -2 ≤ q.1 ∧ q.1 ≤ 4 ∧ -2 ≤ q.2 ∧ q.2 ≤ 2 ∧ -2 ≤ q.1 + q.2 ∧ q.1 + q.2 ≤ 4 := by
  unfold Pic.dead at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩, -⟩ := h
  have a : (-3 : ℤ) ≤ if i % 3 = 0 then -3 else -2 := by split_ifs <;> omega
  have b : (if i % 3 = 2 then (4 : ℤ) else 3) ≤ 4 := by split_ifs <;> omega
  have k : ((i / 3 : ℕ) : ℤ) ≤ 1 := by omega
  have k0 : (0 : ℤ) ≤ ((i / 3 : ℕ) : ℤ) := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem dead_one : ∀ c < 4, ∀ i < 3, Pic.dead c i (u 0) = true ∧ Pic.dead c i (u 1) = true := by decide
theorem dead_two : ∀ c < 4, ∀ i < 6, 3 ≤ i → Pic.dead c i (u 0 + u 0) = true ∧ Pic.dead c i (u 0 + u 1) = true ∧ Pic.dead c i (u 0 + u (-1)) = true := by decide

/-- the dead nodes after the loss of step `i` -/
def Board.dead (B : Board) (T N i : ℕ) (q : ℤ × ℤ) : Prop := Pic.dead (if T = 1 then N else 3) i (turnV (B.Γ.D B.o) (q - B.Γ.p B.o)) = true

namespace Board.Loss

variable {B : Board} {J : ℕ} {l : List ℕ} {T N i x : ℕ}

theorem mono {J' : ℕ} (H : B.Loss J l T N i x) (h : J' ≤ J) : B.Loss J' l T N i x :=
  { H with
    cheap := le_trans (by exact_mod_cast Nat.add_le_add_left h _) H.cheap
    cheap' := le_trans (by exact_mod_cast Nat.add_le_add_left h _) H.cheap' }

theorem _root_.KagomeFront.Board.lost_of (F : B.Fine) (i6 : i < 6) (rm : 9 ≤ B.rr) (plan : B.Rays l) (pos' : ∀ q ∈ l.tail, 2 ≤ q) (K : B.Kind T N)
    (cheap : ((oldCost ⟨true, l, 0⟩ T N + 20 * 616177 : ℕ) : ℤ) ≤ 616177 * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a))) : Lost B.Γ B.g B.a (B.o + i / 3) (B.dead T N i) := by
  have ao := F.a_lt
  obtain ⟨hT, hN⟩ := K.small
  have hc : (if T = 1 then N else 3) < 4 := by split_ifs <;> omega
  have e : B.rr = advance B.g (B.Γ.p B.n) - B.top := rfl
  have t1 := B.le_top B.a_le le_rfl
  have n9 : B.o + 9 ≤ B.n := by obtain ⟨z, z1, z2, z3, z4, -⟩ := B.corner; omega
  -- the plan is short, so the front is far from the base path
  have front : advance B.g (B.Γ.p B.a) + 6 ≤ advance B.g (B.Γ.p B.o) := by
    have h1 := old_ge ⟨true, l, 0⟩ hT (N := N) pos'
    have h2 : l.sum = B.n - B.o := by have := plan.1; rwa [dirs_sum] at this
    have h3 := (B.Γ.lip B.g B.o (B.n - B.o) (by omega)).2
    rw [show B.o + (B.n - B.o) = B.n by omega, ← h2] at h3
    have h4 := cheap
    have h1 : 616177 * l.sum ≤ oldCost ⟨true, l, 0⟩ T N + 14 * 616177 := h1
    omega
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

theorem lost (H : B.Loss (20 * 616177) l T N i x) : Lost B.Γ B.g B.a (B.o + i / 3) (B.dead T N i) := by
  obtain ⟨m, kd, P, d, R, K, -⟩ := H.picture
  exact Board.lost_of H.fine H.step H.room H.plan H.pos' K H.cheap

end Board.Loss

/-- **Lemmas 7.3 and 7.4 between boards, first part**: the plan of the picture, moved to the board, leads to a legal plan at the front `o + i / 3`.  Proof: LegalPicture. -/
def FirstPlan : Prop := ∃ J : ℕ, ∀ (B : Board) (l : List ℕ) (T N i x : ℕ), B.Loss J l T N i x → ∃ σ, Done1 B.Γ B.g B.a (B.o + i / 3) (B.dead T N i) σ wA (x + allow)

theorem legalise_of_first (h : FirstPlan) : Legalise := by
  obtain ⟨J, h⟩ := h
  refine ⟨J + 20 * 616177, fun B l T N i x H => ?_⟩
  obtain ⟨σ, D⟩ := h B l T N i x (H.mono (Nat.le_add_right _ _))
  have := H.step
  exact H.fine.done (H.mono (Nat.le_add_left _ _)).lost (by omega) D

end KagomeFront
