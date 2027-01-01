/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RaiseLow
import KagomeFront.RaiseWay

/-! # The raises to 1, 2, 3, 5 without open premise

`raise_small`: `RaiseTo` at the raises to 1, 2, 3, 5 for every state that satisfies the premises of the rule (`Due` with its third part, `n` at least `2^25`).  `raiseB_of`: `RaiseB` from ONE named premise, the raise to 4. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

section
variable {c : Params} {K Kf : ℝ} {x : ℕ → ℤ} {w W : ℤ} {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ}

/-- **raises to 1, 2, 3, 5** -/
theorem raise_small (P : Fare f η) (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (K3 : 0 ≤ c.K₃) (hf : K ≤ c.η * Kf) (h2 : 8 + K ≤ c.K₂) (k : KLine x w) (big : 32 ≤ c.n / 1048576) (hW : (W : ℝ) + 2 ≤ c.n / 1048576) (hW2 : (W : ℝ) ≤ c.K₂)
    {R : ℤ} {N' : ℕ} (C : Coins (State c K Kf (lawI c K Kf (lawF f c.n) x W (InvW x c.n))) (Fin 7)) (s : State c K Kf (lawI c K Kf (lawF f c.n) x W (InvW x c.n))) (p4 : s.ph ≤ 4) (p3 : s.ph ≠ 3) (ns : ¬ s.start) (tu : s.turn) (sf : (ruleOf C).safe c s) (R1 : Round s)
    (S : (ruleOf C).Sector c s) (d : Due s) : ∃ t, RaiseTo R (kSteps x N') s t := by
  have hm : 2 ≤ c.n / 1048576 := le_trans (by norm_num) big
  have E := sameI s (by omega)
  have iffs := (s.legal.1.1 (by omega)).2.2.2.2.2.2 (by omega)
  have inv : InvW x c.n s.ph s.mark.past s.B s.mark.lost := s.legal.2.2.1 ns (by omega)
  have lo : s.mark.low.B.Low := by rw [E.B]; exact inv.low
  refine raise_to Rm k hm hW hW2 s p4 p3 ns tu R1 (fun p => ?_) fun N => ?_
  · have q := (S (by change s.ph ≤ 5; omega)).1
    have g4 : s.B.g = 4 := by rw [s.dir_eq, if_pos (by omega), p]; rfl
    rw [dir_g, g4, show (4 : ℤ) - 1 = 3 by norm_num] at q
    change c.n / 524288 ≤ ((advance 3 (s.B.Γ.p s.B.o) : ℤ) : ℝ) at q
    rw [(adv_xy _).2.2.2.1] at q
    have n0 : 0 < c.n := by rw [le_div_iff₀ (by norm_num)] at hm; linarith
    have q : (0 : ℝ) < ((-(s.B.Γ.p s.B.o).1 : ℤ) : ℝ) := lt_of_lt_of_le (by positivity) q
    have q : 0 < -(s.B.Γ.p s.B.o).1 := by exact_mod_cast q
    omega
  · by_cases l : s.mark.low.B.LastCorner
    · obtain ⟨t, fr, z, Z, M, Ra⟩ := way_out P Rm hη hK K3 hf h2 big (Coins.still _) (s := s.mark.low) (by rw [E.ph]; exact p4) (by rw [E.ph]; exact p3) (fun h => ns (E.start.1 h)) (iffs.2.2 tu) (E.safe sf) (E.round R1) (E.sector S) (E.due d) (E.due d).2.2 lo l N
      exact ⟨t, fr, z, 1, Z, M, Ra⟩
    · obtain ⟨t, fr, z, Z, M, -, Ra⟩ := make_straight P Rm hη hK K3 hf h2 (Coins.still _) (s := s.mark.low) (by rw [E.ph]; exact p4) (by rw [E.ph]; exact p3) (fun h => ns (E.start.1 h)) (iffs.2.2 tu) (E.safe sf) (E.round R1) (E.sector S) (E.due d) lo l N
      exact ⟨t, fr, z, 0, Z, M, Ra⟩

/-- **`RaiseB` from one named premise**: the raise to 4 -/
theorem raiseB_of (P : Fare f η) (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (K3 : 0 ≤ c.K₃) (hf : K ≤ c.η * Kf) (h2 : 8 + K ≤ c.K₂) (k : KLine x w) (big : 32 ≤ c.n / 1048576) (hW : (W : ℝ) + 2 ≤ c.n / 1048576) (hW2 : (W : ℝ) ≤ c.K₂)
    {R : ℤ} {N' : ℕ} (H4 : ∀ (C : Coins (State c K Kf (lawI c K Kf (lawF f c.n) x W (InvW x c.n))) (Fin 7)) (s : State c K Kf (lawI c K Kf (lawF f c.n) x W (InvW x c.n))), s.ph = 3 → ¬ s.start → ¬ (ruleOf C).failed c s → s.turn →
      (ruleOf C).safe c s → Round s → (ruleOf C).Sector c s → Due s → ∃ t, RaiseTo R (kSteps x N') s t) : RaiseB R (kSteps x N') c K Kf (lawF f c.n) x W c.n := fun C s p4 ns nf tu sf R1 S d => by
  by_cases p : s.ph = 3
  · exact H4 C s p ns nf tu sf R1 S d
  · exact raise_small P Rm hη hK K3 hf h2 k big hW hW2 C s p4 p ns tu sf R1 S d
end

end KagomeFront

#print axioms KagomeFront.raise_small
#print axioms KagomeFront.raiseB_of
