/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.InvE
import KagomeFront.KeepLoss

/-! # The field `keep` for `InvE`

`State.toW`: a state with the invariant `InvE` is a state with the invariant `InvW`.  **`keep_E`**: `keep_ahead`, `keep_loss` for that state, and the two new clauses: `endsL` in phase 5 from `FrontF.num` (new nodes are within 3 steps of a front that is not late) and `ends_geo` (after a loss no end is new); `memS`: the memory does not change. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

def State.toW {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {W : ℤ} {n : ℝ} (s : State c K Kf (lawI c K Kf Λ x W (InvE x n))) : State c K Kf (lawI c K Kf Λ x W (InvW x n)) :=
  State.over s s.late s.turn id s.turn_late s.mark ⟨s.legal.1, s.legal.2.1, fun a b => (s.legal.2.2.1 a b).toInvW, s.legal.2.2.2⟩

variable {ℓ : Gen.Line} {J : ℝ} {J₀ : ℕ} {δ c₂ ps pc n : ℝ} {lam : ℕ} {x : ℕ → ℤ} {w : ℤ}

theorem keep_E (e1 : (1 : ℝ) ≤ ℓ.eta) (hJ : 2 * (ℓ.eta : ℝ) ≤ J) (hn : 30 * 1048576 ≤ n) (k : KLine x w) : KeepU (cstL ℓ J J₀ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) n) x (w + 6) (InvE x n) QLow where
  ahead s t ns p5 ty M go ep el := by
    have q := keep_ahead e1 hJ hn k s.toW t ns p5 ty M go ep el
    have i0 : InvE x n s.ph s.mark.past s.B s.mark.lost := s.legal.2.2.1 ns (by omega)
    have ph : t.ph = s.ph := M.ph
    have F : FrontF x w n s.ph (s.B.Γ.p s.B.o) := front_I e1 hJ hn k s.toW p5 ns ty
    refine ⟨q, fun h5 v hv => ?_, fun h4 => by rw [ep]; exact i0.memS (by omega)⟩
    obtain ⟨m, h, eB⟩ := go
    have m2 : m ≤ 2 := by
      have o : t.B.o = s.B.o + m := by rw [eB]; rfl
      rcases M.path with A | ⟨y, V⟩
      · have q : t.B.o ≤ s.B.o + 2 := A.le
        omega
      · have q1 : y ≤ s.B.o + 1 := V.y_le
        have q2 := V.o_le
        omega
    rw [eB] at hv
    rcases ends_go m2 hv with q | q
    · exact i0.endsL (by omega) v q
    · exact ((F.num hn k (by omega) p5 q).2.2 (by omega)).2.2
  loss s t l l' N i ns p5 ty M i6 _ Q ep el := by
    have q := keep_loss e1 hJ hn k s.toW t ns p5 ty M i6 Q ep el
    have i0 : InvE x n s.ph s.mark.past s.B s.mark.lost := s.legal.2.2.1 ns (by omega)
    have ph : t.ph = s.ph := M.ph
    have G := (Q i0.low).1
    exact ⟨q, fun h5 v hv => i0.endsL (by omega) v (ends_geo G (fine_K t M.start (by omega)) (move_base M.path) hv), fun h4 => by rw [ep]; exact i0.memS (by omega)⟩

end KagomeFront

#print axioms KagomeFront.keep_E
