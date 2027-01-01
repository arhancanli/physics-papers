/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.NeedsQ
import KagomeFront.SeesArmEnd

/-! # The field `close` of `NeedsQ` from `SeesEnd`

`close_F`: at the constants, the region `regP` and the line `K'` of `plain_half_Q`, for `J` and `n` large enough.  So for the closing at `K'` the one statement `SeesEnd` is left (`hT`: a finite fact on the lists of losses). -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

theorem close_F {ℓ : Gen.Line} {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} (Fl : ℓ.Full) (Nu : ℓ.Num) (P : Fare (costG ℓ) ℓ.eta) (hb : Gen.BeginningsK ℓ) (hL : LegalisesG ℓ Q)
    (hT : ∀ k, (∀ f ∈ Gen.losses ℓ k, f ≤ 10000) ∧ (∀ p ∈ Pic.probs (Gen.losses ℓ k), 0 < p) ∧ 0 < Pic.full (Gen.losses ℓ k)) :
    ∃ J₁ : ℝ, 0 ≤ J₁ ∧ ∀ (J : ℝ) (J₀ : ℕ) (δ c₂ f₁ n : ℝ) (lam : ℕ) (x : ℕ → ℤ) (w : ℤ) (I : Inv) (m : Model), J₁ ≤ J → farL lam ≤ n → 2097152 * ((J + 14 * (ℓ.eta : ℝ)) / ℓ.eta + 40) ≤ n → 0 < f₁ → f₁ < 1 → m.e₀ = ((0, 0), 1) → KLine x w →
      SeesEnd ℓ Q (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) (pcF f₁) n) (14 * (ℓ.eta : ℝ)) (wideL lam) x (w + 6) I (regP (⌈n⌉ + 2) x) (kSteps x (⌈n⌉₊ + 11)) m f₁ →
        CloseR (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) (pcF f₁) n) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawL ℓ (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) (pcF f₁) n) lam x w I) m.ens (fitK (regP (⌈n⌉ + 2) x) (kSteps x (⌈n⌉₊ + 11)) m) := by
  obtain ⟨A, B, H⟩ := closeR_fitK Fl Nu P hb hL hT
  have e1 : (1 : ℝ) ≤ ℓ.eta := by exact_mod_cast Fl.pos
  have a0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have b0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  refine ⟨A + B, by linarith, fun J J₀ δ c₂ f₁ n lam x w I m hJ hn hc f0 f1 e0 k S => ?_⟩
  have j0 : (0 : ℝ) ≤ J := by linarith
  have j1 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have l0 : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
  have q0 : 0 < 1 - f₁ := by linarith
  have pc0 : 0 < pcF f₁ := by unfold pcF; exact lt_min (by positivity) (pow_pos q0 _)
  have pc1 : pcF f₁ ≤ 1 / 10 ^ 24 := by unfold pcF; exact min_le_left _ _
  have pc2 : pcF f₁ ≤ (1 - f₁) ^ 6 := by unfold pcF; exact min_le_right _ _
  have hn' : 1048576 * ((lam : ℝ) + 73) ≤ n := hn
  refine H _ _ _ x w (w + 6) (room_cst e1 j0 hn) rfl le_rfl ?_ ?_ le_rfl le_rfl ?_ ?_ pc0 pc1 k I m _ _ (⌈n⌉₊ + 11) f₁ f0 f1 pc2 e0 subset_rfl (show n ≤ ((⌈n⌉₊ + 11 : ℕ) : ℝ) by push_cast; linarith [Nat.le_ceil n]) (fun s t h M => (regP_unit M).le) (fun t h => regP_seven h) (whole_k _ _) S
  · change (A : ℝ) ≤ J + (J + 16 * ℓ.eta) + J₀; linarith
  · change (B : ℝ) ≤ J; linarith
  · change (73 : ℝ) * 1048576 ≤ n; linarith
  · change (J + 14 * (ℓ.eta : ℝ)) / ℓ.eta + 40 ≤ n / 2097152; rw [le_div_iff₀ (by norm_num)]; linarith

end KagomeFront

#print axioms KagomeFront.close_F
