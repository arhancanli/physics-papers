/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VZero.Data

/-! Written by a program: the squares are squares; conditions on the data.  Each line is evaluated by the kernel. -/
set_option maxRecDepth 1000000
set_option linter.all false
namespace VZero.Cert
theorem okBd : Bd.all okB = true := by decide +kernel
theorem okS : ∀ D < Md, D ≠ 1 → rowS An (allQ Bd) Pd D = true := by decide +kernel
theorem okPd : Pd.all okP = true := by decide +kernel
theorem okE : (Pd.map fun p => p.e).sum * 100 ≤ Bcn := by decide +kernel
theorem okth : thn + 3 * An * 2 ^ (Ed - 21) + 6 * Bn * 2 ^ (Ed - 26) = 2 ^ (Ed - 1) := by decide +kernel
theorem okBc : Bcn = Bn * 2 ^ (Ed - 26) := by decide +kernel
theorem okA : 20 * 5 ^ Md * 2 ^ 20 ≤ An * 9 ^ Md := by decide +kernel
theorem okD : 3 * (allT Bd + ((3 * An * 2 ^ (Ed - 21) + 4 * Bn * 2 ^ (Ed - 26) : ℕ) : ℤ)) ≤ 2 * 2 ^ Ed := by decide +kernel
end VZero.Cert
