/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Raise4To
import KagomeFront.RaiseAll

/-! # `RaiseB` without a premise about boards: `raiseB_of` with `raise_four` -/

namespace KagomeFront

open Win Pic Cost

variable {c : Params} {K Kf : ℝ} {x : ℕ → ℤ} {w W : ℤ} {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ}

/-- **`RaiseB`**: all five raises, from the constants alone -/
theorem raiseB (P : Fare f η) (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (K3 : 0 ≤ c.K₃) (hf : K ≤ c.η * Kf) (h2 : 8 + K ≤ c.K₂) (k : KLine x w) (big : 32 ≤ c.n / 1048576) (hW : (W : ℝ) + 2 ≤ c.n / 1048576) (hW2 : (W : ℝ) ≤ c.K₂) {R : ℤ} {N' : ℕ} :
    RaiseB R (kSteps x N') c K Kf (lawF f c.n) x W c.n :=
  raiseB_of P Rm hη hK K3 hf h2 k big hW hW2 fun C s p ns _ tu sf R1 S d => (raise_four P Rm hη hK K3 hf h2 k big hW hW2 C s p ns tu sf R1 S d).imp fun _ h => h.1

end KagomeFront

#print axioms KagomeFront.raiseB
