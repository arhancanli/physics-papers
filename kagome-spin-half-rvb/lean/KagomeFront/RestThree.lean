/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.KeepLoss
import KagomeFront.BeginField

/-! # What is left of `LeftW` after `quiet`, `begins` and `keep`: `six`, `turn`, `sees`

`RestT`: the three fields for `I = InvW x n`; the statements are copied from `RestAt`.  **`leftW_of_three : RestT l -> LeftW l`.** -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

/-- three fields for one line at one place -/
structure RestTAt (ℓ : Gen.Line) (c : Params) (lam : ℕ) (x : ℕ → ℤ) (w : ℤ) (f₁ : ℝ) : Prop where
  six : ∀ (s : WalkF ℓ c lam x w (InvW x c.n)) (l : List ℕ) (T N : ℕ), s.ph ≤ 5 → ¬ s.start → s.B.Sound l T N → ∀ t : Fin 7 → WalkF ℓ c lam x w (InvW x c.n), (∀ i : Fin 7, ((i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → TrT ℓ QLow s l N i (t i)) → ¬ s.Low →
    (s.ph = 0 → Clear0 x s.B.Γ.p s.B.o s.B.n) → UnitW (regP (radF c) x s) (kSteps x (rowsF c)) f₁ (fitW (radF c) (kSteps x (rowsF c)) s) s.mark.past s.B ((Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).map fun f : ℕ => (f : ℝ) / 10000) fun i => (t i).B
  turn : TurnGeo (radF c) (kSteps x (rowsF c)) c (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) c.n) x (w + 6) (InvW x c.n)
  sees : SeesEndW ℓ QLow c (14 * (ℓ.eta : ℝ)) (wideL lam) x (w + 6) (InvW x c.n) (radF c) (kSteps x (rowsF c)) f₁

def RestT (ℓ : Gen.Line) : Prop := ∀ f₁ : ℝ, 0 < f₁ → f₁ < 1 → (∀ k, seven k ≤ f₁) → ∀ w : ℤ, ∃ J' : ℝ, ∀ (J : ℝ) (J₀ : ℕ) (δ c₂ : ℝ), J' ≤ J → 0 < δ → 0 < c₂ → ∃ lam₁ : ℕ, ∀ lam, lam₁ ≤ lam → 12 ≤ lam →
  ∃ N₁ : ℝ, ∀ n, N₁ ≤ n → ∀ x, KLine x w → RestTAt ℓ (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) (pcF f₁) n) lam x w f₁

/-- **`quiet`, `begins` and `keep` are supplied** -/
theorem restW_of_three {ℓ : Gen.Line} (Fl : ℓ.Full) (Up : ℓ.Upper) (Ab : ℓ.Above) (e6 : ℓ.eta ≤ 1000000) (H : RestT ℓ) : RestW ℓ := by
  intro f₁ f0 f1 f7 w
  have e1 : (1 : ℝ) ≤ ℓ.eta := by exact_mod_cast Fl.pos
  have e6' : (ℓ.eta : ℝ) ≤ 1000000 := by exact_mod_cast e6
  obtain ⟨J', H⟩ := H f₁ f0 f1 f7 w
  refine ⟨max J' (2 * (ℓ.eta : ℝ)), fun J J₀ δ c₂ hJ d1 d2 => ?_⟩
  obtain ⟨lam₁, H⟩ := H J J₀ δ c₂ ((le_max_left _ _).trans hJ) d1 d2
  have hJ' : 2 * (ℓ.eta : ℝ) ≤ J := (le_max_right _ _).trans hJ
  refine ⟨max lam₁ (w + 6).toNat, fun lam hl l12 => ?_⟩
  obtain ⟨N₁, H⟩ := H lam ((le_max_left _ _).trans hl) l12
  have wl : w + 6 ≤ lam := by have := (le_max_right lam₁ (w + 6).toNat).trans hl; omega
  refine ⟨max N₁ (farL lam), fun n hn x k => ?_⟩
  have R := H n ((le_max_left _ _).trans hn) x k
  have hf : farL lam ≤ n := (le_max_right _ _).trans hn
  have hn' : 30 * 1048576 ≤ n := by
    have q : 1048576 * ((lam : ℝ) + 73) ≤ n := hf
    have l0 : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
    linarith
  exact ⟨keep_I e1 hJ' hn' k, R.six, fun s l T N p5 ns _ t ht _ _ u hu => quiet_I e1 hJ' hn' k s p5 ns (ht 6 (Or.inr rfl)).2.2.1 hu.2.2.2.1 _, R.turn, begins_I Fl Up Ab e1 e6' (by linarith) hf k wl (by omega) f0 f1, R.sees⟩

/-- **`LeftW` from three fields** -/
theorem leftW_of_three {ℓ : Gen.Line} (Fl : ℓ.Full) (Up : ℓ.Upper) (Ab : ℓ.Above) (e6 : ℓ.eta ≤ 1000000) (H : RestT ℓ) : LeftW ℓ := leftW_of_rest Fl Up Ab e6 (restW_of_three Fl Up Ab e6 H)

end KagomeFront

#print axioms KagomeFront.leftW_of_three
