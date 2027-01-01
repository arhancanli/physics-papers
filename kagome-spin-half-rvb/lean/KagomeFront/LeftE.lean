/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.BeginField
import KagomeFront.SixField
import KagomeFront.KeepE
import KagomeFront.SeesField

/-! # `LeftW` for line A from the field `turn` alone

The invariant is `InvE x n` (InvE.lean).  Where the ten fields come from:
* only USE the invariant, so the proof for `InvW` is taken for the state `s.toW`: `clear0` (`clear0_I`, FieldsDone), `six` (`six_I`, SixField), `quiet` (`quiet_I`, QuietField); `low`: projection;
* hold for every invariant: `reach` (`reach_I`, FieldsDone);
* PRODUCE an invariant, so the clauses `endsL`, `memS` are needed: `begins` (`begins_of`, BeginField: phase 0, both clauses are empty), `keep` (`keep_E`, KeepE), `last` (`last_geo` with `cut_E`);
* use the two new clauses: `sees` (`sees_E`, SeesField);
* **OPEN: `turn`**, `TurnE` = the field as it stands in `Fields`, for `InvE`.  What it asks of the raises: TurnE.lean.
**`leftW_of_turnE : TurnE -> LeftW lA`.**  `TurnE` is a premise; nothing here says that it holds. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

section
variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {W : ℤ} {n : ℝ} {ℓ : Gen.Line} {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop}

theorem UnitMove.toW {s t : State c K Kf (lawI c K Kf Λ x W (InvE x n))} (M : UnitMove s t) : UnitMove s.toW t.toW := ⟨M.low, M.ph, M.start, M.clock, M.path, M.tag, M.late, M.late'⟩

theorem TrT.toW {s t : State c K Kf (lawI c K Kf Λ x W (InvE x n))} {l : List ℕ} {N : ℕ} {i : Fin 7} (h : TrT ℓ Q s l N i t) : TrT ℓ Q s.toW l N i t.toW := ⟨h.1, h.2.1.toW, h.2.2.1, h.2.2.2⟩

end

section
variable {ℓ : Gen.Line} {J : ℝ} {J₀ : ℕ} {δ c₂ ps pc n : ℝ} {lam : ℕ} {x : ℕ → ℤ} {w : ℤ}

/-- **the field `last` for `InvE`**: as `last_I65`, with `cut_E` -/
theorem lastGeo_E (Fl : ℓ.Full) (Up : ℓ.Upper) (Ab : ℓ.Above) (e1 : (1 : ℝ) ≤ ℓ.eta) (e6 : (ℓ.eta : ℝ) ≤ 1000000) (j0 : 0 ≤ J) (hn : farL lam ≤ n) (k : KLine x w) (wl : w + 6 ≤ lam) :
    LastGeo (radF (cstL ℓ J J₀ δ c₂ lam ps pc n)) (kSteps x (rowsF (cstL ℓ J J₀ δ c₂ lam ps pc n))) (cstL ℓ J J₀ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) n) x (w + 6) (InvE x n) := by
  obtain ⟨-, -, -, -, a5, a6, a7, -⟩ := consts e1 e6 hn k.w0 wl
  exact last_geo (η := ℓ.eta) (room_cst e1 j0 hn) (fareG Fl Up Ab) rfl le_rfl k le_rfl a5 a6 a7 _ fun A B t L h c => cut_E A B t L h c

end

/-- **the field `turn` for `InvE`**, for one line; the order of the constants is that of `LeftW` -/
def TurnEAt (ℓ : Gen.Line) : Prop := ∀ f₁ : ℝ, 0 < f₁ → f₁ < 1 → (∀ k, seven k ≤ f₁) → ∀ w : ℤ, ∃ J' : ℝ, ∀ (J : ℝ) (J₀ : ℕ) (δ c₂ : ℝ), J' ≤ J → 0 < δ → 0 < c₂ → ∃ lam₁ : ℕ, ∀ lam, lam₁ ≤ lam → 12 ≤ lam →
  ∃ N₁ : ℝ, ∀ n, N₁ ≤ n → ∀ x, KLine x w → TurnGeo (radF (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) (pcF f₁) n)) (kSteps x (rowsF (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) (pcF f₁) n))) (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) (pcF f₁) n)
    (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) n) x (w + 6) (InvE x n)

/-- line A; OPEN -/
def TurnE : Prop := TurnEAt Gen.lA

/-- **nine of the ten fields**, for every line with the numbers of the table `seven` -/
theorem leftW_of_turnAt {ℓ : Gen.Line} (Fl : ℓ.Full) (Up : ℓ.Upper) (Ab : ℓ.Above) (e6 : ℓ.eta ≤ 1000000) (hG : ∀ q, Gen.losses ℓ q = losses q) (H : TurnEAt ℓ) : LeftW ℓ := by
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
  refine ⟨max N₁ (farL lam), fun n hn x k => ⟨InvE x n, ?_⟩⟩
  have R := H n ((le_max_left _ _).trans hn) x k
  have hf : farL lam ≤ n := (le_max_right _ _).trans hn
  have l0 : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
  have q : 1048576 * ((lam : ℝ) + 73) ≤ n := hf
  have h30 : 30 * 1048576 ≤ n := by linarith
  have h73 : 73 * 1048576 ≤ n := by linarith
  have j0 : 0 ≤ J := by linarith
  refine ⟨fun ph A B L h => h.toInvW.low, fun s p0 ns _ ty => clear0_I e1 hJ' k s.toW p0 ns ty, keep_E e1 hJ' h30 k, ?_, ?_, R, lastGeo_E Fl Up Ab e1 e6' j0 hf k wl, ?_, fun s p6 ns _ far hX => reach_I e1 hf k s p6 ns far hX, sees_E hG h73 k⟩
  · intro s l T N p5 ns So t ht lo _
    exact six_I hG e1 hJ' h30 k s.toW l T N p5 ns So (fun i => (t i).toW) (fun i hi => (ht i hi).toW) lo
  · intro s l T N p5 ns _ t ht _ _ u hu
    exact quiet_I e1 hJ' h30 k s.toW p5 ns (ht 6 (Or.inr rfl)).2.2.1 hu.2.2.2.1 _
  · exact begins_of (fun _ _ _ h => h.toE (by norm_num)) Fl Up Ab e1 e6' j0 hf k wl (by omega) f0 f1

/-- **line A: everything of `LeftW` but `turn`** -/
theorem leftW_of_turnE (H : TurnE) : LeftW Gen.lA :=
  leftW_of_turnAt Gen.fulllA Gen.upperlA aboveA (by rw [numerals.2.2.1]; norm_num) Gen.losses_lA H

end KagomeFront

#print axioms KagomeFront.leftW_of_turnE
