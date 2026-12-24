/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Final.NoFlux
import Final.PlainHalf

/-! # Block (II) at exactly half filling: no magnetic flux below `H₁`, with no hypothesis left -/

attribute [-instance] instDecidableEqLex

namespace ElectronFlux
theorem noFluxBelowHalf : NoFluxBelowHalf := half_of_local localII
end ElectronFlux

#print axioms ElectronFlux.noFluxBelowHalf
