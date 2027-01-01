/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.HolesI
import KagomeFront.LineTables

/-! # The assembled theorem for the ONE law `lawI`: what is left

`holes_I`: `Holes` from `Keep`, `Zok`, `RunsU`, `CloseR` (the five fields of the walk are proved).  `start_I`: a start state at the right depth, no lost point.  `Left`: what is left for a line; `fills_of_left`: it gives `Fills`; **`plain_half_I`**: `plain_half` with `Left` in place of `Fills`. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Pic Cost

variable {x : ℕ → ℤ} {w : ℤ} {I : Inv} {g : Set (ℤ × ℤ) → Set (ℤ × ℤ)} {ℓ : Gen.Line} {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop}

/-- the constants of a line at a place of depth `n` -/
noncomputable abbrev cstL (ℓ : Gen.Line) (J K₃ δ c₂ : ℝ) (lam : ℕ) (ps pc n : ℝ) : Params := cst ℓ.eta J K₃ δ c₂ lam ps pc n

/-- the one law of a line: `W = w + 6` -/
abbrev lawL (ℓ : Gen.Line) (c : Params) (lam : ℕ) (x : ℕ → ℤ) (w : ℤ) (I : Inv) : Law := lawI c (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) c.n) x (w + 6) I

/-- the premises about the constants -/
theorem consts {η n : ℝ} {lam : ℕ} (e1 : 1 ≤ η) (e6 : η ≤ 1000000) (hn : farL lam ≤ n) (w0 : 0 ≤ w) (wl : w + 6 ≤ lam) : 2 ≤ n / 1048576 ∧ ((w + 6 : ℤ) : ℝ) + 2 ≤ n / 1048576 ∧ ((w + 6 : ℤ) : ℝ) ≤ lam + 14 * η + 16 ∧ (w : ℝ) ≤ lam + 14 * η + 16 ∧
    27 + (w : ℝ) ≤ lam + 14 * η + 16 ∧ 14 * η / η + 1 ≤ n / 1048576 ∧ 9 + (lam + 14 * η + 16) + (w : ℝ) ≤ n / 4 ∧ (w : ℝ) + 2 ≤ n / 4 := by
  change 1048576 * ((lam : ℝ) + 73) ≤ n at hn
  have l0 : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
  have wr : (w : ℝ) + 6 ≤ lam := by exact_mod_cast wl
  have w0r : (0 : ℝ) ≤ w := by exact_mod_cast w0
  have q : (lam : ℝ) + 73 ≤ n / 1048576 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have e : 14 * η / η = 14 := by rw [mul_div_assoc, div_self (by linarith), mul_one]
  rw [e]
  push_cast
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [le_div_iff₀ (by norm_num)]; linarith

theorem KLine.w0 (k : KLine x w) : 0 ≤ w := by have := (k.mid 0).1; rw [k.zero] at this; push_cast at this; omega

/-- **`Holes` for the one law** -/
theorem holes_I (Fl : ℓ.Full) (U : ℓ.Upper) (Ab : ℓ.Above) (Nu : ℓ.Num) (e6 : ℓ.eta ≤ 1000000) {J K₃ δ c₂ ps pc n : ℝ} {lam : ℕ} (j0 : 0 ≤ J) (hn : farL lam ≤ n) (l3 : 3 ≤ lam) (p1 : 0 < ps) (p2 : ps < 1) (k : KLine x w) (wl : w + 6 ≤ lam)
    {m : Ensemble} {z : LineWalk ℓ (cstL ℓ J K₃ δ c₂ lam ps pc n) (wideL lam) (lawL ℓ (cstL ℓ J K₃ δ c₂ lam ps pc n) lam x w I) → Set m.St} {h : ℝ} {up : ℕ} (hup : (up : ℝ) ≤ lam + 14 * ℓ.eta + 16) {pick}
    (Kp : Keep (cstL ℓ J K₃ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) n) x (w + 6) I g Q) (Z : Zok (cstL ℓ J K₃ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) n) x (w + 6) I g m z h up pick) (pk : PickOk x pick)
    (runs : RunsU (cstL ℓ J K₃ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) _ m z ℓ (TrI g Q)) (close : CloseR (cstL ℓ J K₃ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) _ m z) :
    Holes ℓ Q (cstL ℓ J K₃ δ c₂ lam ps pc n) (wideL lam) (lawL ℓ (cstL ℓ J K₃ δ c₂ lam ps pc n) lam x w I) m z h (TrI g Q) := by
  have P := fareG Fl U Ab
  have e1 : (1 : ℝ) ≤ ℓ.eta := by exact_mod_cast Fl.pos
  have e6' : (ℓ.eta : ℝ) ≤ 1000000 := by exact_mod_cast e6
  have Rm : Room (cstL ℓ J K₃ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) := room_cst e1 j0 hn
  obtain ⟨r1, r2, r3, r4⟩ := relations e1 lam
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := consts e1 e6' hn k.w0 wl
  exact { unit := fun q => unit_I Nu Rm a1 a2 a3 Kp q
          runs := runs
          turned := fun q => turn_I Rm a1 a2 a3 Kp Z q
          begins := fun _ => begin_I P Rm rfl le_rfl le_rfl l3 (by change (lam : ℝ) ≤ lam + 14; linarith) (r3.trans hn) p1 p2 k a4 Kp hup Z
          fails := fun _ => fail_I k a4 pk Z
          last := last_I Rm P rfl le_rfl k le_rfl a5 a6 a7 Kp Z
          close := close
          osc := Z.osc
          shut := Z.shut }

/-- **(2) A start state** of the one law, at the right depth, with no lost point -/
theorem start_I (e1 : (1 : ℝ) ≤ ℓ.eta) (e6 : (ℓ.eta : ℝ) ≤ 1000000) {J K₃ δ c₂ ps pc n : ℝ} {lam : ℕ} (hn : farL lam ≤ n) (k : KLine x w) (wl : w + 6 ≤ lam) :
    ∃ s : LineWalk ℓ (cstL ℓ J K₃ δ c₂ lam ps pc n) (wideL lam) (lawL ℓ (cstL ℓ J K₃ δ c₂ lam ps pc n) lam x w I), s.start ∧ s.ph = 0 ∧ n / 1024 ≤ av 0 (s.B.Γ.p s.B.a) ∧ av 0 (s.B.Γ.p s.B.a) ≤ n / 440 ∧ s.mark.lost = ∅ := by
  obtain ⟨a1, -, -, a4, -, -, -, a8⟩ := consts e1 e6 hn k.w0 wl
  have n0 : 2097152 ≤ n := by rw [le_div_iff₀ (by norm_num)] at a1; linarith
  have w1 : (w : ℝ) + 2 ≤ n / 1048576 := by
    have wr : (w : ℝ) + 6 ≤ lam := by exact_mod_cast wl
    change 1048576 * ((lam : ℝ) + 73) ≤ n at hn
    rw [le_div_iff₀ (by norm_num)]; linarith
  obtain ⟨v, v1, v2⟩ : ∃ v : ℕ, n / 1024 ≤ v ∧ (v : ℝ) ≤ n / 1024 + 1 := ⟨⌈n / 1024⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  have v0 : 1 ≤ v := by
    have : (0 : ℝ) < v := lt_of_lt_of_le (by linarith) v1
    exact_mod_cast this
  have w0 := k.w0
  have q := (k.mid (2 * v + w).toNat).2
  obtain ⟨a, b1, b2⟩ := k.reach (v := v) (by omega) (2 * v + w).toNat (by omega)
  have a0 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with e | e
    · rw [e, k.zero] at b2; omega
    · exact e
  have an : (a : ℝ) ≤ n / 4 := by
    have : (a : ℤ) ≤ 2 * v + w := by omega
    have : (a : ℝ) ≤ 2 * v + w := by exact_mod_cast this
    linarith
  obtain ⟨t, s1, s2, s3, s4, s5, s6⟩ := start_K (c := cstL ℓ J K₃ δ c₂ lam ps pc n) (K := 14 * (ℓ.eta : ℝ)) (Kf := wideL lam) (f := costG ℓ) (W := w + 6) k a4 a0 an ∅
  have e : av 0 (t.B.Γ.p t.B.a) = v := by rw [s3, av0_kn, b2]; push_cast; rfl
  refine ⟨t.toI (fun _ => ⟨by rw [s3]; change 1 ≤ x a; omega, s5, s6⟩) (fun h => absurd s1 h) (by rw [s2]; norm_num), s1, s2, ?_, ?_, s4⟩
  · exact v1.trans (le_of_eq e.symm)
  · refine (le_of_eq e).trans ?_; linarith

/-- **What is left for a line**, for all places at once (all other hypotheses of `Fills` are proved for the one law).  Chosen for every place: `K'` (`x`), the invariant `I`, what is recorded (`g`), the model `m`, the fitting states `z`. -/
def Left (ℓ : Gen.Line) {P : Type*} (dep : P → ℝ) (val : P → Set ℝ) (h : ℝ) : Prop := ∃ Q, LegalisesG ℓ Q ∧ ∃ (w : ℤ) (J' : ℝ), ∀ (J : ℝ) (J₀ : ℕ) (δ c₂ : ℝ), J' ≤ J → 0 < δ → 0 < c₂ → ∃ lam₁ : ℕ, ∀ lam, lam₁ ≤ lam →
  ∃ (ps pc N₁ : ℝ) (up : ℕ), 0 < ps ∧ ps < 1 ∧ 0 < pc ∧ pc ≤ 1 ∧ (up : ℝ) ≤ lam + 14 * ℓ.eta + 16 ∧ ∀ p, N₁ ≤ dep p →
    ∃ (x : ℕ → ℤ) (I : Inv) (g : Set (ℤ × ℤ) → Set (ℤ × ℤ)) (m : Ensemble) (z : LineWalk ℓ (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (wideL lam) (lawL ℓ (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) lam x w I) → Set m.St) (pick : _),
      KLine x w ∧ Keep (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) (dep p)) x (w + 6) I g Q ∧ Zok (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) (dep p)) x (w + 6) I g m z h up pick ∧
      PickOk x pick ∧ RunsU (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (14 * (ℓ.eta : ℝ)) (wideL lam) _ m z ℓ (TrI g Q) ∧ CloseR (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (14 * (ℓ.eta : ℝ)) (wideL lam) _ m z ∧
      ∀ s : LineWalk ℓ (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (wideL lam) (lawL ℓ (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) lam x w I), s.start → s.ph = 0 → dep p / 1024 ≤ av 0 (s.B.Γ.p s.B.a) → av 0 (s.B.Γ.p s.B.a) ≤ dep p / 440 → s.mark.lost = ∅ → ∃ u ∈ z s, val p ⊆ m.R u

theorem fills_of_left (Fl : ℓ.Full) (U : ℓ.Upper) (Ab : ℓ.Above) (Nu : ℓ.Num) (e6 : ℓ.eta ≤ 1000000) {P : Type*} {dep : P → ℝ} {val : P → Set ℝ} {h : ℝ} (L : Left ℓ dep val h) : Fills ℓ dep val h := by
  obtain ⟨Q, hL, w, J', L⟩ := L
  have e1 : (1 : ℝ) ≤ ℓ.eta := by exact_mod_cast Fl.pos
  have e6' : (ℓ.eta : ℝ) ≤ 1000000 := by exact_mod_cast e6
  refine ⟨Q, hL, max J' 0, fun J J₀ δ c₂ hJ d1 d2 => ?_⟩
  obtain ⟨lam₁, L⟩ := L J J₀ δ c₂ ((le_max_left _ _).trans hJ) d1 d2
  refine ⟨max lam₁ (max 3 (w + 6).toNat), fun lam hl => ?_⟩
  obtain ⟨ps, pc, N₁, up, p1, p2, p3, p4, hup, L⟩ := L lam ((le_max_left _ _).trans hl)
  have l3 : 3 ≤ lam := (le_max_left _ _).trans ((le_max_right _ _).trans hl)
  have wl : w + 6 ≤ lam := by have := (le_max_right 3 (w + 6).toNat).trans ((le_max_right _ _).trans hl); omega
  refine ⟨ps, pc, max N₁ (farL lam), p1, p2, p3, p4, fun p hp => ?_⟩
  obtain ⟨x, I, g, m, z, pick, k, Kp, Z, pk, runs, close, fit⟩ := L p ((le_max_left _ _).trans hp)
  have hn := (le_max_right _ _).trans hp
  obtain ⟨s, s1, s2, s3, s4, s5⟩ := start_I (ℓ := ℓ) (J := J) (K₃ := J₀) (δ := δ) (c₂ := c₂) (ps := ps) (pc := pc) (I := I) e1 e6' hn k wl
  exact ⟨_, m, z, TrI g Q, holes_I Fl U Ab Nu e6 ((le_max_right _ _).trans hJ) hn l3 p1 p2 k wl hup Kp Z pk runs close, s, s1, s2, s3, s4, fit s s1 s2 s3 s4 s5⟩

/-- **The assembled theorem for the one law.**  Open: the trees `tA`, `tB`, `tC` and `Left` for a line whose limits hold. -/
theorem plain_half_I (v : Seven) {P : Type*} {dep : P → ℝ} {val : P → Set ℝ} {h a₀ : ℝ} (h0 : 0 ≤ h) (ha : 0 < a₀) (lo : ∀ p, ∀ a ∈ val p, a₀ ≤ a) (small : ∀ p, ∀ a ∈ val p, ∀ b ∈ val p, |a - b| ≤ h)
    (tA : KagomeFront.BeginningsK) (tB : Gen.BeginningsK Gen.lineB) (tC : Gen.BeginningsK Gen.lineC) (A : v.A → Left Gen.lA dep val h) (B : v.B → Left Gen.lineB dep val h) (C : v.C → Left Gen.lineC dep val h)
    (need : v.A ∨ v.B ∨ v.C) : LogRatios dep val :=
  plain_half v h0 ha lo small tA tB tC (fun n => fills_of_left Gen.fulllA Gen.upperlA aboveA numA (by rw [numerals.2.2.1]; norm_num) (A n)) (fun n => fills_of_left Gen.fullB Gen.upperB aboveB numB (by rw [numerals.2.2.2.1]; norm_num) (B n))
    (fun n => fills_of_left Gen.fullC Gen.upperC aboveC numC (by rw [numerals.2.2.2.2]; norm_num) (C n)) need

end KagomeFront

#print axioms KagomeFront.holes_I
#print axioms KagomeFront.start_I
#print axioms KagomeFront.plain_half_I
