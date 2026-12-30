/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.Summary

/-! Red control: a check that accepts everything shows nothing. Two statements are repeated and must be accepted (`accepted_...`); with one hypothesis or
the conclusion changed they must be refused (`refused_...`). `build.sh` looks for exactly this. -/

open Finset NoHallState

variable {d n : ℕ}

namespace accepted_a
theorem t (hd : d ≤ 2) (M : LatticeModel d n) (sub : Site d n → Bool) (hsub : ∀ k x, sub (shift k x) = sub x)
    (hbip : ∀ x y, sub x = sub y → M.t x y = 0) (hW : FormNonneg M.W) {β : ℝ} (hβ : 0 < β) {ω : LState d n} (hω : ω.Periodic)
    (he : IsEquilibrium M.HR β ω) (x y : Site d n) (hxy : sub x = sub y) : ω.bond x y = if x = y then 1 else 0 :=
  no_haldane_mass (by omega) M sub (by assumption) (by assumption) (by assumption) hβ hω he x y hxy
end accepted_a

namespace accepted_graphene
theorem t {s U V β : ℝ} (hV : 0 ≤ V) (hU : 3 * V ≤ U) (hβ : 0 < β) {ω : LState 2 2} (hω : ω.Periodic) (he : IsEquilibrium (graphene s U V).HR β ω)
    (x y : Site 2 2) (hxy : x.orb = y.orb) : ω.bond x y = if x = y then 1 else 0 :=
  graphene_no_haldane_mass hV (by linarith) hβ hω he x y hxy
end accepted_graphene

/-! Dimension three. -/
namespace refused_dimension_three
theorem t (hd : d ≤ 3) (M : LatticeModel d n) (sub : Site d n → Bool) (hsub : ∀ k x, sub (shift k x) = sub x)
    (hbip : ∀ x y, sub x = sub y → M.t x y = 0) (hW : FormNonneg M.W) {β : ℝ} (hβ : 0 < β) {ω : LState d n} (hω : ω.Periodic)
    (he : IsEquilibrium M.HR β ω) (x y : Site d n) (hxy : sub x = sub y) : ω.bond x y = if x = y then 1 else 0 :=
  no_haldane_mass (by omega) M sub (by assumption) (by assumption) (by assumption) hβ hω he x y hxy
end refused_dimension_three

/-! Hopping inside a sublattice allowed. -/
namespace refused_hopping_inside_a_sublattice
theorem t (hd : d ≤ 2) (M : LatticeModel d n) (sub : Site d n → Bool) (hsub : ∀ k x, sub (shift k x) = sub x)
    (hW : FormNonneg M.W) {β : ℝ} (hβ : 0 < β) {ω : LState d n} (hω : ω.Periodic)
    (he : IsEquilibrium M.HR β ω) (x y : Site d n) (hxy : sub x = sub y) : ω.bond x y = if x = y then 1 else 0 :=
  no_haldane_mass (by omega) M sub (by assumption) (by assumption) (by assumption) hβ hω he x y hxy
end refused_hopping_inside_a_sublattice

/-! No condition on the sign of the interaction. -/
namespace refused_any_interaction
theorem t (hd : d ≤ 2) (M : LatticeModel d n) (sub : Site d n → Bool) (hsub : ∀ k x, sub (shift k x) = sub x)
    (hbip : ∀ x y, sub x = sub y → M.t x y = 0) {β : ℝ} (hβ : 0 < β) {ω : LState d n} (hω : ω.Periodic)
    (he : IsEquilibrium M.HR β ω) (x y : Site d n) (hxy : sub x = sub y) : ω.bond x y = if x = y then 1 else 0 :=
  no_haldane_mass (by omega) M sub (by assumption) (by assumption) (by assumption) hβ hω he x y hxy
end refused_any_interaction

/-! Two sites of different sublattices. -/
namespace refused_different_sublattices
theorem t (hd : d ≤ 2) (M : LatticeModel d n) (sub : Site d n → Bool) (hsub : ∀ k x, sub (shift k x) = sub x)
    (hbip : ∀ x y, sub x = sub y → M.t x y = 0) (hW : FormNonneg M.W) {β : ℝ} (hβ : 0 < β) {ω : LState d n} (hω : ω.Periodic)
    (he : IsEquilibrium M.HR β ω) (x y : Site d n) (hxy : sub x ≠ sub y) : ω.bond x y = if x = y then 1 else 0 :=
  no_haldane_mass (by omega) M sub (by assumption) (by assumption) (by assumption) hβ hω he x y (by assumption)
end refused_different_sublattices

/-! U ≥ 2V in place of U ≥ 3V. -/
namespace refused_weaker_repulsion
theorem t {s U V β : ℝ} (hV : 0 ≤ V) (hU : 2 * V ≤ U) (hβ : 0 < β) {ω : LState 2 2} (hω : ω.Periodic) (he : IsEquilibrium (graphene s U V).HR β ω)
    (x y : Site 2 2) (hxy : x.orb = y.orb) : ω.bond x y = if x = y then 1 else 0 :=
  graphene_no_haldane_mass hV (by linarith) hβ hω he x y hxy
end refused_weaker_repulsion
