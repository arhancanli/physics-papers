/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VZero.Final

/-! Red control: a check that accepts everything shows nothing.  Two conditions on the data are repeated word for word and must be accepted
(`accepted_...`); three are repeated with one number changed and must be refused (`refused_...`).  `build.sh` looks for exactly this. -/
set_option maxRecDepth 1000000
open VZero VZero.Cert

/-! The rows, as in `VZero/Blocks.lean`. -/
namespace accepted_rows
theorem okS : ∀ D < Md, D ≠ 1 → rowS An (allQ Bd) Pd D = true := by decide +kernel
end accepted_rows

/-! The same with the price `A` lowered to 70 per cent. -/
namespace refused_rows
theorem okS : ∀ D < Md, D ≠ 1 → rowS (An * 7 / 10) (allQ Bd) Pd D = true := by decide +kernel
end refused_rows

/-! The constant `1/3`, as in `VZero/Blocks.lean`. -/
namespace accepted_constant
theorem okD : 3 * (allT Bd + ((3 * An * 2 ^ (Ed - 21) + 4 * Bn * 2 ^ (Ed - 26) : ℕ) : ℤ)) ≤ 2 * 2 ^ Ed := by decide +kernel
end accepted_constant

/-! The same with `2/5` in place of `1/3`. -/
namespace refused_constant
theorem okD : 5 * (allT Bd + ((3 * An * 2 ^ (Ed - 21) + 4 * Bn * 2 ^ (Ed - 26) : ℕ) : ℤ)) ≤ 3 * 2 ^ Ed := by decide +kernel
end refused_constant

/-! The four-body form at total degree 6 with the price `B` lowered to 70 per cent. -/
namespace refused_form
theorem ok6 : check 4 (matS (Tn Pd thn (Bcn * 7 / 10) (tab V6) 6 862718293348820473429344482784628181556388621521298319395315527974912)) L6 0 = true := by decide +kernel
end refused_form
