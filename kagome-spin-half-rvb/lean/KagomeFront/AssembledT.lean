/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.DoneCoins
import KagomeFront.AssembledI

/-! # The assembled theorem with the relation `TrT`

  `LeftT` is `Left` with `TrT` (the move, a typical state, `Done`) for `TrI`: it asks for LESS (`runs_weaker`), and what it asks is not contradicted by three completed units (`three_units`).  **`plain_half_T`**.
For a constant region `runs` comes from `UnitNeeds` (`runs_T`). -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Pic Cost

theorem runs_weaker {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {W : ℤ} {I : Inv} {ℓ : Gen.Line} {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} {m : Ensemble} {z : State c K Kf (lawI c K Kf Λ x W I) → Set m.St} (H : RunsU c K Kf (lawI c K Kf Λ x W I) m z ℓ (TrI id Q)) :
    RunsU c K Kf (lawI c K Kf Λ x W I) m z ℓ (TrT ℓ Q) := fun s l T N a b d t ht => H s l T N a b d t fun i hi => (ht i hi).1

variable {x : ℕ → ℤ} {w : ℤ} {I : Inv} {ℓ : Gen.Line} {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop}

theorem holes_T (Fl : ℓ.Full) (U : ℓ.Upper) (Ab : ℓ.Above) (Nu : ℓ.Num) (e6 : ℓ.eta ≤ 1000000) {J K₃ δ c₂ ps pc n : ℝ} {lam : ℕ} (j0 : 0 ≤ J) (hn : farL lam ≤ n) (l3 : 3 ≤ lam) (p1 : 0 < ps) (p2 : ps < 1) (k : KLine x w) (wl : w + 6 ≤ lam)
    {m : Ensemble} {z : LineWalk ℓ (cstL ℓ J K₃ δ c₂ lam ps pc n) (wideL lam) (lawL ℓ (cstL ℓ J K₃ δ c₂ lam ps pc n) lam x w I) → Set m.St} {h : ℝ} {up : ℕ} (hup : (up : ℝ) ≤ lam + 14 * ℓ.eta + 16) {pick}
    (Kp : Keep (cstL ℓ J K₃ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) n) x (w + 6) I id Q) (Z : Zok (cstL ℓ J K₃ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) n) x (w + 6) I id m z h up pick) (pk : PickOk x pick)
    (runs : RunsU (cstL ℓ J K₃ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) _ m z ℓ (TrT ℓ Q)) (D : UnitQD ℓ (cstL ℓ J K₃ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) Q) (close : CloseR (cstL ℓ J K₃ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) _ m z) :
    Holes ℓ Q (cstL ℓ J K₃ δ c₂ lam ps pc n) (wideL lam) (lawL ℓ (cstL ℓ J K₃ δ c₂ lam ps pc n) lam x w I) m z h (TrT ℓ Q) := by
  have P := fareG Fl U Ab
  have e1 : (1 : ℝ) ≤ ℓ.eta := by exact_mod_cast Fl.pos
  have e6' : (ℓ.eta : ℝ) ≤ 1000000 := by exact_mod_cast e6
  have Rm : Room (cstL ℓ J K₃ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) := room_cst e1 j0 hn
  obtain ⟨r1, r2, r3, r4⟩ := relations e1 lam
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := consts e1 e6' hn k.w0 wl
  exact { unit := fun _ => unit_T Nu Rm a1 a2 a3 Kp D
          runs := runs
          turned := fun q => turn_I Rm a1 a2 a3 Kp Z q
          begins := fun _ => begin_I P Rm rfl le_rfl le_rfl l3 (by change (lam : ℝ) ≤ lam + 14; linarith) (r3.trans hn) p1 p2 k a4 Kp hup Z
          fails := fun _ => fail_I k a4 pk Z
          last := last_I Rm P rfl le_rfl k le_rfl a5 a6 a7 Kp Z
          close := close
          osc := Z.osc
          shut := Z.shut }

/-- what is left for a line, with `TrT` -/
def LeftT (ℓ : Gen.Line) {P : Type*} (dep : P → ℝ) (val : P → Set ℝ) (h : ℝ) : Prop := ∃ Q, LegalisesG ℓ Q ∧ ∃ (w : ℤ) (J' : ℝ), ∀ (J : ℝ) (J₀ : ℕ) (δ c₂ : ℝ), J' ≤ J → 0 < δ → 0 < c₂ → ∃ lam₁ : ℕ, ∀ lam, lam₁ ≤ lam →
  ∃ (ps pc N₁ : ℝ) (up : ℕ), 0 < ps ∧ ps < 1 ∧ 0 < pc ∧ pc ≤ 1 ∧ (up : ℝ) ≤ lam + 14 * ℓ.eta + 16 ∧ ∀ p, N₁ ≤ dep p →
    ∃ (x : ℕ → ℤ) (I : Inv) (m : Ensemble) (z : LineWalk ℓ (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (wideL lam) (lawL ℓ (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) lam x w I) → Set m.St) (pick : _),
      KLine x w ∧ Keep (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) (dep p)) x (w + 6) I id Q ∧ Zok (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) (dep p)) x (w + 6) I id m z h up pick ∧
      PickOk x pick ∧ RunsU (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (14 * (ℓ.eta : ℝ)) (wideL lam) _ m z ℓ (TrT ℓ Q) ∧ CloseR (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (14 * (ℓ.eta : ℝ)) (wideL lam) _ m z ∧
      ∀ s : LineWalk ℓ (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (wideL lam) (lawL ℓ (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) lam x w I), s.start → s.ph = 0 → dep p / 1024 ≤ av 0 (s.B.Γ.p s.B.a) → av 0 (s.B.Γ.p s.B.a) ≤ dep p / 440 → s.mark.lost = ∅ → ∃ u ∈ z s, val p ⊆ m.R u

theorem fills_of_T (Fl : ℓ.Full) (U : ℓ.Upper) (Ab : ℓ.Above) (Nu : ℓ.Num) (e6 : ℓ.eta ≤ 1000000) {P : Type*} {dep : P → ℝ} {val : P → Set ℝ} {h : ℝ} (hb : Gen.BeginningsK ℓ) (L : LeftT ℓ dep val h) : Fills ℓ dep val h := by
  obtain ⟨Q, hL, w, J', L⟩ := L
  have e1 : (1 : ℝ) ≤ ℓ.eta := by exact_mod_cast Fl.pos
  have e6' : (ℓ.eta : ℝ) ≤ 1000000 := by exact_mod_cast e6
  obtain ⟨J₂, J₃, hU⟩ := unit_state_coinD Fl Nu (fareG Fl U Ab) hb hL
  refine ⟨Q, hL, max (max J' 0) (J₂ + J₃), fun J J₀ δ c₂ hJ d1 d2 => ?_⟩
  obtain ⟨lam₁, L⟩ := L J J₀ δ c₂ ((le_max_left _ _).trans ((le_max_left _ _).trans hJ)) d1 d2
  refine ⟨max lam₁ (max 3 (w + 6).toNat), fun lam hl => ?_⟩
  obtain ⟨ps, pc, N₁, up, p1, p2, p3, p4, hup, L⟩ := L lam ((le_max_left _ _).trans hl)
  have l3 : 3 ≤ lam := (le_max_left _ _).trans ((le_max_right _ _).trans hl)
  have wl : w + 6 ≤ lam := by have := (le_max_right 3 (w + 6).toNat).trans ((le_max_right _ _).trans hl); omega
  refine ⟨ps, pc, max N₁ (farL lam), p1, p2, p3, p4, fun p hp => ?_⟩
  obtain ⟨x, I, m, z, pick, k, Kp, Z, pk, runs, close, fit⟩ := L p ((le_max_left _ _).trans hp)
  have hn := (le_max_right _ _).trans hp
  obtain ⟨s, s1, s2, s3, s4, s5⟩ := start_I (ℓ := ℓ) (J := J) (K₃ := J₀) (δ := δ) (c₂ := c₂) (ps := ps) (pc := pc) (I := I) e1 e6' hn k wl
  have j0 : (0 : ℝ) ≤ J := (le_max_right _ _).trans ((le_max_left _ _).trans hJ)
  have jj : (J₂ : ℝ) + J₃ ≤ J := (le_max_right _ _).trans hJ
  have n2 : (0 : ℝ) ≤ J₂ := Nat.cast_nonneg _
  have n3 : (0 : ℝ) ≤ J₃ := Nat.cast_nonneg _
  have n0 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have nl : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
  have D := hU (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (14 * (ℓ.eta : ℝ)) (wideL lam) (room_cst e1 j0 hn) rfl le_rfl (by change (0 : ℝ) ≤ lam + 14 * ℓ.eta + 16; linarith) (by change (J₂ : ℝ) ≤ J + (J + 16 * ℓ.eta) + J₀; linarith) (by change (J₃ : ℝ) ≤ J; linarith)
    le_rfl le_rfl (by change (73 : ℝ) * 1048576 ≤ dep p; linarith)
  exact ⟨_, m, z, TrT ℓ Q, holes_T Fl U Ab Nu e6 j0 hn l3 p1 p2 k wl hup Kp Z pk runs D close, s, s1, s2, s3, s4, fit s s1 s2 s3 s4 s5⟩

/-- **the assembled theorem with `TrT`** -/
theorem plain_half_T (v : Seven) {P : Type*} {dep : P → ℝ} {val : P → Set ℝ} {h a₀ : ℝ} (h0 : 0 ≤ h) (ha : 0 < a₀) (lo : ∀ p, ∀ a ∈ val p, a₀ ≤ a) (small : ∀ p, ∀ a ∈ val p, ∀ b ∈ val p, |a - b| ≤ h)
    (tA : KagomeFront.BeginningsK) (tB : Gen.BeginningsK Gen.lineB) (tC : Gen.BeginningsK Gen.lineC) (A : v.A → LeftT Gen.lA dep val h) (B : v.B → LeftT Gen.lineB dep val h) (C : v.C → LeftT Gen.lineC dep val h)
    (need : v.A ∨ v.B ∨ v.C) : LogRatios dep val :=
  plain_half v h0 ha lo small tA tB tC (fun n => fills_of_T Gen.fulllA Gen.upperlA aboveA numA (by rw [numerals.2.2.1]; norm_num) (Gen.beginningsK_lA.2 tA) (A n)) (fun n => fills_of_T Gen.fullB Gen.upperB aboveB numB (by rw [numerals.2.2.2.1]; norm_num) tB (B n))
    (fun n => fills_of_T Gen.fullC Gen.upperC aboveC numC (by rw [numerals.2.2.2.2]; norm_num) tC (C n)) need

end KagomeFront

#print axioms KagomeFront.plain_half_T
#print axioms KagomeFront.runs_weaker
