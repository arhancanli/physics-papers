/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Around
import KagomeFront.OtherDone
import KagomeFront.PocketWall

/-! # `LegalisesG ℓ QLow` for every line: `Board.Around` and `Board.Pocket` are theorems -/

namespace KagomeFront

open Cost Pic

/-- **`LegalisesG ℓ QLow`**, for every line with `Full`, `Mono` and `Fare` -/
theorem legalisesG_all {ℓ : Pic.Gen.Line} (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) (P : Fare (costG ℓ) ℓ.eta) : LegalisesG ℓ QLow :=
  legalisesG_two Fl Mo P (fun _ _ _ _ _ _ F C i6 aw => ⟨Board.around_dead F i6 C aw, Board.around_deadB F i6 C aw⟩) fun _ _ _ F _ i6 o2 N _ => Board.pocket_all F i6 o2 N

end KagomeFront
#print axioms KagomeFront.legalisesG_all
