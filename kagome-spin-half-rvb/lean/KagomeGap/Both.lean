import KagomeGap.Shut
import KagomeFront.Fields

/-! **BOTH HALVES IN ONE WORDING**. `main_part`: the fields `LeftW` of the plain half (KagomeFront/Fields.lean) give `MainPart` of the join (Join.lean); `gap_of_fields`: with the two
statements that are left about the tensors (`LocalC`, `StartC`) they give the gap.  -/

namespace KagomeGap.Join
open KagomeFront Finset

/-- **`K'` comes to `(0,0)` from below** -/
theorem comes_k {x : ℕ → ℤ} {w : ℤ} (k : KLine x w) {N : ℕ} (N1 : 1 ≤ N) : Comes (kSteps x N) := by
  have z := k.zero
  constructor
  · rcases k.step 0 with h | h <;> rw [Nat.zero_add, z] at h
    · refine Or.inl ⟨0, 1, N1, by norm_num, ?_, ?_⟩
      · simp [kn, h, z, Win.U]
      · simp [kn, h, Win.fine, Win.stp, Win.org, Win.go, Win.U]
    · refine Or.inr ⟨0, 2, N1, by norm_num, ?_, ?_⟩
      · simp [kn, h, z, Win.U]
      · simp [kn, h, Win.fine, Win.stp, Win.org, Win.go, Win.U]
  · rintro s ⟨j, d, -, d6, e, hs⟩
    obtain ⟨r, r3, rfl⟩ := fine_iff.1 hs
    have u2 : (Win.U d).2 = 1 := by
      have e2 := congrArg Prod.snd e
      change -((j + 1 : ℕ) : ℤ) + (Win.U d).2 = -(j : ℤ) at e2
      push_cast at e2; omega
    have d12 : d = 1 ∨ d = 2 := by clear hs e; revert u2; interval_cases d <;> decide
    have o := org_snd (kn x (j + 1)) d r
    rw [u2] at o
    have o2 : (Win.stp (Win.org (kn x (j + 1)) d r) d).1.2 = (Win.org (kn x (j + 1)) d r).2 := by rcases d12 with rfl | rfl <;> rfl
    rw [o2, o]
    change 3 * (-((j + 1 : ℕ) : ℤ)) + (r : ℤ) * 1 < 0
    push_cast; omega

/-- **the plain half gives the main part of the join** -/
theorem main_part (tA : KagomeFront.BeginningsK) (cert : Certificate) (ears : Ears) (hL : LegalisesG Pic.Gen.lA QLow) (A : LeftW Pic.Gen.lA) : MainPart :=
  fun _ _ _ _ _ w R h0 ha lo small loc osc shut start => plain_half_W h0 ha lo small tA cert ears hL A w fun p => by
    obtain ⟨t, x, k, st⟩ := start p
    refine ⟨R t, x, k, fun K₀ => loc t K₀, fun Q N q0 q1 q5 => ?_⟩
    have co := comes_k k (show 1 ≤ N by omega)
    exact ⟨fun u ch => osc t _ u ch co, fun u ch _ cl a a' b b' => by rw [shut t _ u ch co cl a a' b b']; simp, st Q N q0 q1 q5⟩

/-- **THE GAP FROM THE ONE LIST**: three finite certificates (trees, `Certificate`, `Ears`), the fields of the walk (`LegalisesG`, `LeftW`), and two statements about the tensors (`LocalC`, `StartC`) -/
theorem gap_of_fields {l : ℕ} {w : ℤ} (hl : 1 ≤ l) (tA : KagomeFront.BeginningsK) (cert : Certificate) (ears : Ears) (hL : LegalisesG Pic.Gen.lA QLow) (A : LeftW Pic.Gen.lA)
    (loc : LocalC (RatZ Kagome.rPaper)) (start : StartC (RatZ Kagome.rPaper) depC (Kagome.val l Kagome.rPaper) w) : Kagome.GapOnParallelograms :=
  join_two hl (main_part tA cert ears hL A) loc start
#print axioms comes_k
#print axioms main_part
#print axioms gap_of_fields
end KagomeGap.Join
