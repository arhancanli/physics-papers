/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LeftE
import KagomeFront.TurnCarry

/-! # What `TurnE` asks of the raises

For `InvW` the field `turn` follows from `RaiseB` (TurnCarry.lean).  For `InvE` two clauses more have to hold on the raised board:
* `endsL` (new phase 5, so the raise 4 to 5 only): the premise `five`, word for word the theorem `ends_left_raise_five` of RaiseLow.lean with its first two premises used up;
* `memS` (new phases 4 and 5): nothing to supply.  Raise 3 to 4: the old memory is empty (`mem0`), so by the field `RaiseTo.mem` every step of the new memory is a step of the old chain, and consecutive steps are consecutive there because the old path is simple (`memS_of_mem`).  Raise 4 to 5: the memory is the old one (`RaisedFour.e`, `.p`).
So the open premise is `RaiseB` itself, as for `InvW`.  `RaiseB` is a premise; nothing here says that it holds. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {W : ℤ} {n : ℝ}

/-- a memory whose steps are all steps of the chain is a simple path -/
theorem memS_of_mem {B : Board} {A' : Past} (m : ∀ i, i < A'.e → ∃ k, B.a ≤ k ∧ k < B.o ∧ A'.p i = B.Γ.p k ∧ A'.p (i + 1) = B.Γ.p (k + 1)) : ∀ i j, i < j → j ≤ A'.e → A'.p i ≠ A'.p j := by
  intro i j ij hj e
  have on := B.o_lt
  obtain ⟨k, k1, k2, e1, -⟩ := m i (by omega)
  have go : ∀ d, i + d ≤ A'.e → A'.p (i + d) = B.Γ.p (k + d) ∧ k + d ≤ B.o := by
    intro d
    induction d with
    | zero => intro _; exact ⟨e1, by omega⟩
    | succ d ih =>
      intro h
      obtain ⟨q1, q2⟩ := ih (by omega)
      obtain ⟨k', a1, a2, b1, b2⟩ := m (i + d) (by omega)
      have q := q1.symm.trans b1
      have kk : k' = k + d := by
        by_contra ne
        rcases Nat.lt_or_gt_of_ne ne with l | l
        · exact B.Γ.simple _ _ l (by omega) q.symm
        · exact B.Γ.simple _ _ l (by omega) q
      subst kk
      exact ⟨b2, by omega⟩
  obtain ⟨q1, q2⟩ := go (j - i) (by omega)
  rw [Nat.add_sub_cancel' ij.le] at q1
  exact B.Γ.simple k (k + (j - i)) (by omega) (by omega) (e1.symm.trans (e.trans q1))

/-- **`turn` for `InvE` from the raises** -/
theorem turnE_of_raise {R : ℤ} {K₀ : Set Win.Step}
    (five : ∀ s t : State c K Kf (lawK c K Kf Λ x W), s.ph = 4 → Round s → (s.B.Γ.p s.B.a).1 = 0 → TurnMove s t → ∀ v, t.B.Ends v → LeftK x v)
    (H : RaiseB R K₀ c K Kf Λ x W n) : TurnGeo R K₀ c K Kf Λ x W (InvE x n) := fun C s p4 ns a3 a4 a5 a6 a7 a8 => by
  obtain ⟨t, H⟩ := H (Coins.still _) s.toW p4 ns a3 a4 a5 a6 a7 a8
  have i0 : InvE x n s.ph s.mark.past s.B s.mark.lost := s.legal.2.2.1 ns (by omega)
  have M : TurnMove s.toL t := H.move
  have tp : t.ph = s.ph + 1 := M.ph
  have iW : InvW x n t.ph t.mark.past t.B t.mark.lost := by
    have inv := i0.toInvW
    have lo : t.mark.lost = s.mark.lost := H.lost
    rw [tp]
    rcases (by omega : s.ph ≤ 2 ∨ s.ph = 3 ∨ s.ph = 4) with p | p | p
    · obtain ⟨e, q⟩ := H.low p
      rw [lo]; exact inv_raise_low inv p e q
    · rw [p]; exact H.three p
    · rw [p] at inv ⊢; rw [lo]; exact inv_raise_four inv (H.four p)
  have i : InvE x n t.ph t.mark.past t.B t.mark.lost := by
    refine ⟨iW, fun h5 v hv => five s.toL t (show s.ph = 4 by omega) a6 (i0.toInvW.col (by omega)).1 M v hv, fun h4 i j ij hj => ?_⟩
    rcases (by omega : s.ph = 3 ∨ s.ph = 4) with p | p
    · have e0 : s.mark.past.e = 0 := i0.toInvW.mem0 (by omega)
      have m : ∀ i, i < t.mark.past.e → ∃ k, s.B.a ≤ k ∧ k < s.B.o ∧ t.mark.past.p i = s.B.Γ.p k ∧ t.mark.past.p (i + 1) = s.B.Γ.p (k + 1) := fun i hi => (H.mem i hi).resolve_left fun q => absurd (show i < s.mark.past.e from q.1) (by omega)
      exact memS_of_mem m i j ij hj
    · have F : RaisedFour x n s.mark.past t.mark.past s.B t.B := H.four p
      rw [F.e] at hj
      rw [F.p i (by omega), F.p j hj]; exact i0.memS (by omega) i j ij hj
  have h1 : t.start → Bare t.B := fun h => absurd h M.start
  have h7 : t.ph ≠ 7 := by omega
  exact ⟨t.toI (I := InvE x n) h1 (fun _ _ => i) h7, M.toI (I := InvE x n) h1 (fun _ _ => i) h7, ⟨H.geo, H.off, le_of_eq H.lost.symm, H.mem⟩⟩

end KagomeFront

#print axioms KagomeFront.memS_of_mem
#print axioms KagomeFront.turnE_of_raise
