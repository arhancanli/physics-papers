/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TwoCopies.Examples
import TwoCopies.Order

/-! # The theorems of `TwoCopiesStatement.lean` -/

namespace TwoCopies
/-- `Tr e^{-βK(U)} ≤ Tr e^{-βK(1)}`. -/
theorem two_copies_trace : TraceInequality := trace_inequality
/-- `2 E(H(0)) ≤ E(K(U))`. -/
theorem two_copies_energy : EnergyInequality := energy_inequality
/-- The comparison inequality on every finite graph. -/
theorem comparison : StateInequality := state_inequality
/-- The comparison inequality on the cubic torus. -/
theorem comparison_torus : TorusInequality := torus_inequality
end TwoCopies
