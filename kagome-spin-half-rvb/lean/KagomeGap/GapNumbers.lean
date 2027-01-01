/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeGap.BothStart
import KagomeFront.LegalAll
import KagomeFront.TurnAll

/-! # The joining file (1 January 2027): the gap from three statements about numbers

* `BeginningsK` (ReduceMain.lean): the finite trees of pictures, line A; proved in `ReduceAll.lean` by evaluation in the kernel;
* `Certificate` (Certificate.lean): the seven windows of Table 1; NOT proved in Lean, programs only;
* `Ears` (Ears.lean): `f < 1` for the 2976 other windows; proved in EarsDone.lean.
CONDITIONAL on these premises. -/

namespace KagomeGap.Join

open KagomeFront

/-- **the uniform gap on all parallelograms from `BeginningsK`, `Certificate`, `Ears`**: `LegalisesG` and `LeftW` are supplied -/
theorem gap_of_numbers (tA : KagomeFront.BeginningsK) (cert : Certificate) (ears : Ears) : Kagome.GapOnParallelograms :=
  gap_of_walk_raw tA cert ears legalises_lA leftW_lA

end KagomeGap.Join

#print axioms KagomeGap.Join.gap_of_numbers
