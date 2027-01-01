/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WholeJoin
import KagomeFront.WholeStart

/-! # The new plan and the usable rest are one path, for boards

`Board.join`: `joined_free` for the plans of `whole_w`; the base path is not met because the plan is cheap (`new_high`). -/

namespace KagomeFront

open Pic Cost

/-- the directions of a plan that joins an earlier ray are at least the last one, and so greater than the final direction -/
theorem new_low {F N : List ℤ} {P : ℤ × ℤ} {e : ℤ} (h : Fits false F P N) (hF : ∀ t, t < F.length → e ≤ F.getD t 0) : ∀ t, t < N.length → e ≤ N.getD t 0 := by
  have pF := h.posF
  have anti : ∀ m t, t + m < N.length → N.getD (t + m) 0 ≤ N.getD t 0 := by
    intro m
    induction m with
    | zero => intro t _; exact le_rfl
    | succ m ih =>
      intro t ht
      have a1 := ih t (by omega)
      have a2 := h.rightN (t + m) (by omega)
      rw [show t + (m + 1) = t + m + 1 by omega]; omega
  intro t ht
  have a1 := anti (N.length - 1 - t) t (by omega)
  rw [show t + (N.length - 1 - t) = N.length - 1 by omega, h.same] at a1
  exact (hF _ (by omega)).trans a1

/-- **The join.**  A new plan of `whole_w` for the first `k` rays, so cheap that it cannot reach the base path, and the rest of the old plan are one path (`JoinedAt`). -/
theorem Board.join {B : Board} {l : List ℕ} {r T N J₀ : ℕ} (h : B.Good l r T N J₀) {k m i y kd : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} (k1 : 1 ≤ k) (kl : k < l.length) (hm : m ≤ B.o - B.a)
    (p : Plan ⟨false, l.take k, 0⟩ B.back m T N i y kd P d R)
    (cheap' : ((y + restCost true 0 (l.drop k) + 26 * 616177 : ℕ) : ℤ) ≤ 616177 * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a))) :
    ∃ (S : Setting B.n B.a B.o B.gt (dirs 0 (l.take k))) (Q : ℤ × ℤ) (ds : List ℤ), S.Γ = B.turned ∧ S.Starts P d (dirs d R) Q ds ∧ S.Clear P (dirs d R) ∧ ∃ s A, S.JoinedAt Q ds s A := by
  have hl := h.rays
  have hL := h.lengths
  obtain ⟨ltk, s1, s2, sn, -⟩ := Board.parts hl hL k1 kl
  obtain ⟨S, hS⟩ := Board.first_setting hl hL k1 kl
  have fits : Fits false (dirs 0 (l.take k)) P (dirs d R) := p.fits
  have hd : (dirs d R).getD 0 0 = d := (head_dirs p.first d).2
  have cl : S.Clear P (dirs d R) := Board.new_clear (l := l) S hS (Board.new_high hl hL k1 kl p cheap')
  obtain ⟨Q, ds, st⟩ := Board.new_start hl h.chain S hS hm p cl
  have strict : ∀ i, i < B.n → advance B.gt (S.Γ.p i) < advance B.gt (S.Γ.p B.n) := fun i hi => by
    rw [hS, Board.turned_adv, Board.turned_adv]; exact sub_lt_sub_right (B.target i hi) _
  have lastD : ∀ j, j + 1 = B.n → S.Γ.D j = B.gt := fun j hj => by
    rw [hS]; change B.Γ.D j - B.Γ.D B.o = B.g - B.Γ.D B.o; rw [B.last j hj]
  have gt := Board.gt_eq hl hL
  have low : ∀ t, t < (dirs d R).length → B.gt + 1 ≤ (dirs d R).getD t 0 := new_low fits fun t ht => by
    have a2 := dirs_gt (l.take k) 0 t ht
    rw [ltk] at a2
    omega
  have more : B.o + (dirs 0 (l.take k)).length < B.n := by rw [dirs_length]; omega
  obtain ⟨s, A, j⟩ := S.joined_free fits hd more st cl strict lastD low (by rw [hS]; exact Board.turned_tips h.tips)
  exact ⟨S, Q, ds, hS, st, cl, s, A, j⟩

end KagomeFront
