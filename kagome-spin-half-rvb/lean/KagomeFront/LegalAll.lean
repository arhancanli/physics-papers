/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LegalLow
import KagomeFront.LineB.Nine

/-! # `LegalisesG ℓ QLow` for the lines A, B and C, without hypotheses -/

namespace KagomeFront

open Pic

theorem legalises_lA : LegalisesG Gen.lA QLow := legalisesG_all Gen.fulllA Cost.monoA (fareG Gen.fulllA Gen.upperlA aboveA)
theorem legalises_lineB : LegalisesG Gen.lineB QLow := legalisesG_all Gen.fullB Cost.monoB fareB
theorem legalises_lineC : LegalisesG Gen.lineC QLow := legalisesG_all Gen.fullC Cost.monoC fareC

end KagomeFront
#print axioms KagomeFront.legalises_lA
#print axioms KagomeFront.legalises_lineB
#print axioms KagomeFront.legalises_lineC
