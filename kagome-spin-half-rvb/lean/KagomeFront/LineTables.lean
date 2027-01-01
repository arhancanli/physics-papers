/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LineB.Nine

/-! # The numbers of the three lines -/

namespace KagomeFront

open Pic Cost

/-- `K = K₀ = 14 η` and `16 η` (in `K₁ = J + 16 η`) for A, B, C -/
theorem numerals : (14 * 616177, 14 * 152669, 14 * 118881) = (8626478, 2137366, 1664334) ∧ (16 * 616177, 16 * 152669, 16 * 118881) = (9858832, 2442704, 1902096) ∧
    Gen.lA.eta = 616177 ∧ Gen.lineB.eta = 152669 ∧ Gen.lineC.eta = 118881 := by decide +kernel

/-- the coins of the tables are the numbers of (needed), in units of `10^-4` -/
theorem table_A : ∀ k < 4, ∀ f ∈ Gen.losses Gen.lA k, f = 140 ∨ f = 220 ∨ f = 300 ∨ f = 434 := by decide +kernel
theorem table_B : ∀ k < 4, ∀ f ∈ Gen.losses Gen.lineB k, f = 140 ∨ f = 220 ∨ f = 300 ∨ f = 438 := by decide +kernel
theorem table_C : ∀ k < 4, ∀ f ∈ Gen.losses Gen.lineC k, f = 111 ∨ f = 220 ∨ f = 295 ∨ f = 440 := by decide +kernel

end KagomeFront
