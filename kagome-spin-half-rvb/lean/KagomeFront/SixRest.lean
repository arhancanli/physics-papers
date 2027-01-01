/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RestThree
import KagomeFront.SixField

/-! # What is left of `LeftW` after `six`: `turn` and `sees`

`RestS`: the two fields for `I = InvW x n`, statements copied from `RestTAt`.  **`leftW_of_two : RestS lA -> LeftW lA`.**  `hG`: the line has the numbers of the table `seven`; true for line A only, so only line A is stated. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

/-- two fields for one line at one place -/
structure RestSAt (ℓ : Gen.Line) (c : Params) (lam : ℕ) (x : ℕ → ℤ) (w : ℤ) (f₁ : ℝ) : Prop where
  turn : TurnGeo (radF c) (kSteps x (rowsF c)) c (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) c.n) x (w + 6) (InvW x c.n)
  sees : SeesEndW ℓ QLow c (14 * (ℓ.eta : ℝ)) (wideL lam) x (w + 6) (InvW x c.n) (radF c) (kSteps x (rowsF c)) f₁

def RestS (ℓ : Gen.Line) : Prop := ∀ f₁ : ℝ, 0 < f₁ → f₁ < 1 → (∀ k, seven k ≤ f₁) → ∀ w : ℤ, ∃ J' : ℝ, ∀ (J : ℝ) (J₀ : ℕ) (δ c₂ : ℝ), J' ≤ J → 0 < δ → 0 < c₂ → ∃ lam₁ : ℕ, ∀ lam, lam₁ ≤ lam → 12 ≤ lam →
  ∃ N₁ : ℝ, ∀ n, N₁ ≤ n → ∀ x, KLine x w → RestSAt ℓ (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) (pcF f₁) n) lam x w f₁

theorem restT_of_two {ℓ : Gen.Line} (e1 : (1 : ℝ) ≤ ℓ.eta) (hG : ∀ q, Gen.losses ℓ q = losses q) (H : RestS ℓ) : RestT ℓ := by
  intro f₁ f0 f1 f7 w
  obtain ⟨J', H⟩ := H f₁ f0 f1 f7 w
  refine ⟨max J' (2 * (ℓ.eta : ℝ)), fun J J₀ δ c₂ hJ d1 d2 => ?_⟩
  obtain ⟨lam₁, H⟩ := H J J₀ δ c₂ ((le_max_left _ _).trans hJ) d1 d2
  refine ⟨lam₁, fun lam hl l12 => ?_⟩
  obtain ⟨N₁, H⟩ := H lam hl l12
  refine ⟨max N₁ (30 * 1048576), fun n hn x k => ?_⟩
  have R := H n ((le_max_left _ _).trans hn) x k
  exact ⟨fun s l T N p5 ns So t ht lo _ => six_I hG e1 ((le_max_right _ _).trans hJ) ((le_max_right _ _).trans hn) k s l T N p5 ns So t ht lo, R.turn, R.sees⟩

/-- **line A: `LeftW` from `turn` and `sees`** -/
theorem leftW_of_two (H : RestS Gen.lA) : LeftW Gen.lA :=
  leftW_of_three Gen.fulllA Gen.upperlA aboveA (by rw [numerals.2.2.1]; norm_num) (restT_of_two (by exact_mod_cast Gen.fulllA.pos) Gen.losses_lA H)

end KagomeFront

#print axioms KagomeFront.leftW_of_two
