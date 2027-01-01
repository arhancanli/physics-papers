import KagomeGap.JoinRaw

/-! **`RatRaw` is not empty**: the smallest state, one triangle that is not lost, nothing cut. -/
namespace KagomeGap.Join
open KagomeFront Finset
/-- only the triangle `((0,0), up)` is left -/
def z1 : Cell := ⟨{T | T ≠ ((0, 0), true)}, ∅⟩
/-- the functional of the label "no spin is used" -/
noncomputable def F1 : Fun 0 z1 where
  B := {⟨0, 0, true⟩}
  hB s := by
    obtain ⟨x, y, u⟩ := s
    simp [z1, ofT, Prod.ext_iff, and_assoc]
  M := ∅
  hM s := by simp [z1, behind]
  n := 1
  x _ μ := if μ = (fun _ => none) then 1 else 0
theorem pos2 {α β : Type*} [Fintype α] [Fintype β] (g : α → β → ℝ) (nn : ∀ a b, 0 ≤ g a b) (a : α) (b : β) (p : 0 < g a b) : 0 < ∑ a, ∑ b, g a b :=
  lt_of_lt_of_le p ((single_le_sum (fun σ _ => nn a σ) (mem_univ b)).trans (single_le_sum (f := fun q => ∑ σ, g q σ) (fun q _ => sum_nonneg fun σ _ => nn q σ) (mem_univ a)))
set_option maxHeartbeats 1600000 in
theorem ratRaw_nonempty {r : ℝ} (hr : 0 < r) : (RatRaw r 0 z1).Nonempty := by
  refine ⟨_, F1, ?_, rfl⟩
  change 0 < ∑ k : Fin 1, Kagome.Zr r {⟨0, 0, true⟩} ∅ (Kagome.legs {⟨0, 0, true⟩} \ ∅) (fun μ : Kagome.All {⟨0, 0, true⟩} => Kagome.ex μ) fun μ => if μ = (fun _ => none) then 1 else 0
  rw [Fin.sum_univ_one]
  unfold Kagome.Zr
  refine pos2 _ (fun q σ => ?_) (fun _ => true) (fun _ => 0) ?_
  · split_ifs
    · exact mul_nonneg (Kagome.wgt_nonneg hr.le q) (sq_nonneg _)
    · exact le_rfl
  have T1 : Kagome.Tied (R := {⟨0, 0, true⟩}) (∅ ∪ Kagome.legs {⟨0, 0, true⟩} \ ∅) (fun _ => true) (fun _ => 0) := by decide +kernel
  refine lt_of_lt_of_eq ?_ (if_pos T1).symm
  refine mul_pos (by unfold Kagome.wgt; simp) (pow_pos (norm_pos_iff.2 ?_) 2)
  rw [Fintype.sum_eq_single (fun _ => none) (fun μ h => by beta_reduce; rw [if_neg h, zero_mul])]
  beta_reduce
  rw [if_pos rfl, one_mul]
  exact Int.cast_ne_zero.2 (by decide +kernel)
#print axioms ratRaw_nonempty
end KagomeGap.Join
