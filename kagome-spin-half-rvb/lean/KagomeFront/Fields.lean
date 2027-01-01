/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.CloseW
import KagomeFront.CloseLines

/-! # THE ONE LIST OF FIELDS, used by the plain half and by the join

Source: Work plan: From here on fields are proved, wordings do not change.
* `Fields` speaks of boards, windows, cut steps and lost cells only.  The ratio does not occur: what is asked of it is `RatC`, and the join (KagomeGap/Both.lean) supplies it from the tensors.
* `LeftW`: the fields for EVERY `K'` (`KLine x w`) from some depth on.
* rows of `K'`: `rowsF c = ⌈n⌉ + 11`; core: `fitW`, `UnitW` (CoreStates.lean); closing: `Crosses`, `SeesEndW` (CloseW.lean); region by phase: `regP`; in the phases 4 to 6 the base path runs down a column (`Board.Base`: direction 4), not along the vertical.
* **near `K'` in phase 0**: `Clear0`, six columns.  The text has `lambda/2`, and `lambda ≥ 12`.  In Lean `J` is fixed before `lambda`, so `safe` cannot give `lambda/2` for all large `lambda`; six is the value of `lambda/2` at `lambda = 12`.  The cost of a failed try does not know this number: it enters by `failed` (`depth < c_2 (lambda + clock)`) and `FailR`.
* **the shift by 4**: the join gives values for a cell of radius `Q` with `Q + 1 ≤ dep p`, the region has the radius `⌈n⌉ + 2`; so `n = dep p - 4`.  Order: `J, delta, c_2`, then `lambda`, then `N_1`, then (from these) `C` and `kappa`, then the place `p` and `n`.  The shift changes `C` to `C exp (4 kappa)`: free of `p` and `n`. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

/-- **front and plan keep six columns away from `K'`** -/
def Clear0 (x : ℕ → ℤ) (p : ℕ → ℤ × ℤ) (o n : ℕ) : Prop := ∀ k, o ≤ k → k ≤ n → ∀ j : ℕ, (p k).2 = -(j : ℤ) → x j + 6 ≤ (p k).1

/-- the definition is met, and it is not met by a path that is five columns away -/
theorem clear0_ex : Clear0 (fun j => (j : ℤ) / 2) (fun i => ((i : ℤ) + 11, -10)) 0 3 ∧ ¬ Clear0 (fun j => (j : ℤ) / 2) (fun i => ((i : ℤ) + 10, -10)) 0 3 := by
  refine ⟨fun k _ _ j e => ?_, fun h => ?_⟩
  · dsimp only at e ⊢; omega
  · have := h 0 le_rfl (by norm_num) 10 (by norm_num)
    norm_num at this

/-- **what is left for one line at one place.**  `x`: `K'`; `I`: the invariant of the walk, free; `f₁`: the one number for all windows of Lemma 9.2 -/
structure Fields (ℓ : Gen.Line) (c : Params) (lam : ℕ) (x : ℕ → ℤ) (w : ℤ) (I : Inv) (f₁ : ℝ) : Prop where
  /-- I3a: the first edge of the chain has a direction at most `g + 2` -/
  low : ∀ ph A B L, I ph A B L → B.Low
  /-- I11, decision (3): in phase 0 front and plan keep away from `K'` -/
  clear0 : ∀ s : WalkF ℓ c lam x w I, s.ph = 0 → ¬ s.start → ¬ s.Low → s.Typical → Clear0 x s.B.Γ.p s.B.o s.B.n
  /-- a unit keeps the invariant -/
  keep : KeepU c (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) c.n) x (w + 6) I QLow
  /-- I7 to I10, I12, I19: a unit in the phases 0 to 5 against the fitting states -/
  six : ∀ (s : WalkF ℓ c lam x w I) (l : List ℕ) (T N : ℕ), s.ph ≤ 5 → ¬ s.start → s.B.Sound l T N → ∀ t : Fin 7 → WalkF ℓ c lam x w I, (∀ i : Fin 7, ((i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → TrT ℓ QLow s l N i (t i)) → ¬ s.Low →
    (s.ph = 0 → Clear0 x s.B.Γ.p s.B.o s.B.n) → UnitW (regP (radF c) x s) (kSteps x (rowsF c)) f₁ (fitW (radF c) (kSteps x (rowsF c)) s) s.mark.past s.B ((Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).map fun f : ℕ => (f : ℝ) / 10000) fun i => (t i).B
  /-- I9: a unit leaves clean what the walk has not reached -/
  quiet : ∀ (s : WalkF ℓ c lam x w I) (l : List ℕ) (T N : ℕ), s.ph ≤ 5 → ¬ s.start → s.B.Sound l T N → ∀ t : Fin 7 → WalkF ℓ c lam x w I, (∀ i : Fin 7, ((i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → TrT ℓ QLow s l N i (t i)) → ¬ s.Low →
    (s.ph = 0 → Clear0 x s.B.Γ.p s.B.o s.B.n) → ∀ u ∈ fitW (radF c) (kSteps x (rowsF c)) s, KeepsQuiet (quietN (radF c) x s.ph) (kSteps x (rowsF c)) s.B (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length u
  /-- I13, I5, I6: the direction is raised -/
  turn : TurnGeo (radF c) (kSteps x (rowsF c)) c (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) c.n) x (w + 6) I
  /-- I18: step (f) -/
  last : LastGeo (radF c) (kSteps x (rowsF c)) c (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) c.n) x (w + 6) I
  /-- I11: a try begins -/
  begins : ∀ m : Model, Cored (kSteps x (rowsF c)) f₁ m → BeginR c (14 * (ℓ.eta : ℝ)) (wideL lam) (lawL ℓ c lam x w I) m.ens (fitW (radF c) (kSteps x (rowsF c)))
  /-- **I17, I18: every plan of phase 6 reaches `K'`, below `e_0`**, and the target line lies at least eight rows lower -/
  reach : ∀ s : WalkF ℓ c lam x w I, s.ph = 6 → ¬ s.start → Round s → c.n / 1048576 ≤ av 5 (s.B.Γ.p s.B.o) → s.V - c.η * ((s.B.rr : ℤ) : ℝ) ≤ c.η * c.n / 2097152 → ∃ b, Crosses x s.B.Γ.p s.B.o s.B.n b
  /-- I16: a unit of phase 6, or the closing -/
  sees : SeesEndW ℓ QLow c (14 * (ℓ.eta : ℝ)) (wideL lam) x (w + 6) I (radF c) (kSteps x (rowsF c)) f₁

/-- **what is left for a line** -/
def LeftW (ℓ : Gen.Line) : Prop := ∀ f₁ : ℝ, 0 < f₁ → f₁ < 1 → (∀ k, seven k ≤ f₁) → ∀ w : ℤ, ∃ J' : ℝ, ∀ (J : ℝ) (J₀ : ℕ) (δ c₂ : ℝ), J' ≤ J → 0 < δ → 0 < c₂ → ∃ lam₁ : ℕ, ∀ lam, lam₁ ≤ lam → 12 ≤ lam →
  ∃ N₁ : ℝ, ∀ n, N₁ ≤ n → ∀ x, KLine x w → ∃ I : Inv, Fields ℓ (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) (pcF f₁) n) lam x w I f₁

/-- **what is asked of the ratio at one place**: for one `K'` and all large enough regions -/
def RatAt (val : Set ℝ) (dep h : ℝ) (w : ℤ) : Prop := ∃ (Rat : Cell → Set ℝ) (x : ℕ → ℤ), KLine x w ∧ (∀ K₀, LocalWinC K₀ Rat) ∧ ∀ (Q : ℤ) (N : ℕ), 0 ≤ Q → (Q : ℝ) + 1 ≤ dep → Q + 5 ≤ N → RatC (kSteps x N) Rat Q val h

theorem leftE_of_W {ℓ : Gen.Line} (Fl : ℓ.Full) (Nu : ℓ.Num) (Up : ℓ.Upper) (Ab : ℓ.Above) (e6 : ℓ.eta ≤ 1000000) (hb : Gen.BeginningsK ℓ) (hT : ∀ k, Chances ℓ k) {P : Type*} {dep dep' : P → ℝ} {val : P → Set ℝ} {h : ℝ} (C : Certificate) (E : Ears)
    (hL : LegalisesG ℓ QLow) (H : LeftW ℓ) (w : ℤ) (hd : ∀ p, dep' p + 4 ≤ dep p) (A : ∀ p, RatAt (val p) (dep p) h w) : LeftE ℓ dep' val h := by
  obtain ⟨f₁, f0, f1, f7, ea, -, -, -⟩ := start_close E
  obtain ⟨J', H⟩ := H f₁ f0 f1 f7 w
  have P' := fareG Fl Up Ab
  obtain ⟨J₁, j1, Hc⟩ := close_C Fl Nu P' hb hL hT
  have e1 : (1 : ℝ) ≤ ℓ.eta := by exact_mod_cast Fl.pos
  have e6' : (ℓ.eta : ℝ) ≤ 1000000 := by exact_mod_cast e6
  have q0 : 0 < 1 - f₁ := by linarith
  refine ⟨QLow, hL, w, max J' J₁, fun J J₀ δ c₂ hJ d1 d2 => ?_⟩
  obtain ⟨lam₁, H⟩ := H J J₀ δ c₂ ((le_max_left _ _).trans hJ) d1 d2
  refine ⟨max lam₁ (max 12 (w + 6).toNat), fun lam hl => ?_⟩
  have l12 : 12 ≤ lam := (le_max_left _ _).trans ((le_max_right _ _).trans hl)
  obtain ⟨N₁, H⟩ := H lam ((le_max_left _ _).trans hl) l12
  have wl : w + 6 ≤ lam := by have := (le_max_right 12 (w + 6).toNat).trans ((le_max_right _ _).trans hl); omega
  have ps0 : 0 < (1 - f₁) ^ (3 * lam) := pow_pos q0 _
  have ps1 : (1 - f₁) ^ (3 * lam) < 1 := pow_lt_one₀ q0.le (by linarith) (by omega)
  refine ⟨(1 - f₁) ^ (3 * lam), pcF f₁, max N₁ (max (farL lam) (2097152 * ((J + 14 * (ℓ.eta : ℝ)) / ℓ.eta + 40))), ps0, ps1, lt_min (by norm_num) (pow_pos q0 _), (min_le_left _ _).trans (by norm_num), fun p hp => ?_⟩
  obtain ⟨Rat, x, k, loc, rat⟩ := A p
  obtain ⟨I, S⟩ := H (dep' p) ((le_max_left _ _).trans hp) x k
  have hn : farL lam ≤ dep' p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hc : 2097152 * ((J + 14 * (ℓ.eta : ℝ)) / ℓ.eta + 40) ≤ dep' p := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
  obtain ⟨-, -, -, a4, a5, -, -, a8⟩ := consts e1 e6' hn k.w0 wl
  have w0 : (0 : ℝ) ≤ w := by exact_mod_cast k.w0
  have lr : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
  have hn' : 1048576 * ((lam : ℝ) + 73) ≤ dep' p := hn
  have n6 : (6 : ℝ) ≤ dep' p / 1048576 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have n0 : 0 < dep' p := by linarith
  have c0 := Int.ceil_pos.2 n0
  have r0 : (0 : ℤ) ≤ ⌈dep' p⌉ + 2 := by omega
  have cc : ⌈dep' p⌉ ≤ ((⌈dep' p⌉₊ : ℕ) : ℤ) := Int.ceil_le.2 (by exact_mod_cast Nat.le_ceil (dep' p))
  have rt := rat (⌈dep' p⌉ + 2) (⌈dep' p⌉₊ + 11) r0 (by have a := Int.ceil_lt_add_one (dep' p); have b := hd p; push_cast; linarith) (by push_cast; omega)
  have hΩ : ∀ s : WalkF ℓ (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) (pcF f₁) (dep' p)) lam x w I, s.ph = 0 → regP (⌈dep' p⌉ + 2) x s = ball (⌈dep' p⌉ + 2) := fun s q => regP_zero q
  obtain ⟨s, s1, s2, s3, s4, -⟩ := start_I (ℓ := ℓ) (J := J) (K₃ := J₀) (δ := δ) (c₂ := c₂) (ps := (1 - f₁) ^ (3 * lam)) (pc := pcF f₁) (I := I) e1 e6' hn k wl
  have hK := whole_k x (⌈dep' p⌉₊ + 11)
  have g : LegK (kSteps x (⌈dep' p⌉₊ + 11)) := leg_k k (by omega)
  have M := cored_core (loc (kSteps x (⌈dep' p⌉₊ + 11))) C f0 f1 ea
  have st := startQ hK s1 s2 (start_cell k M.e0 (by omega) r0 (by change 3 * dep' p ≤ _; push_cast; linarith [Int.le_ceil (dep' p)]) s s1 s2)
  refine ⟨x, I, (model_core (loc (kSteps x (⌈dep' p⌉₊ + 11))) C f0 f1 ea).ens, fitW (⌈dep' p⌉ + 2) (kSteps x (⌈dep' p⌉₊ + 11)), S.keep, ?_, turn_W g M k S.turn, last_W g M k S.last, S.begins _ M, ?_, ?_, ?_, ?_,
    s, s1, s2, s3, s4, _, (fitW_iff g M.e0).2 ⟨st, core_start r0⟩, fun a ha => ⟨rt.start ha, core_start r0⟩⟩
  · exact runs_W _ hK g M (fun s l T N a b So t ht lo => S.six s l T N a b So t ht lo fun p0 => S.clear0 s p0 b lo (ht 6 (Or.inr rfl)).2.2.1) fun s l T N a b So t ht lo => S.quiet s l T N a b So t ht lo fun p0 => S.clear0 s p0 b lo (ht 6 (Or.inr rfl)).2.2.1
  · exact fail_W g M (fail_endQ (fail_end k (show (w : ℝ) + 6 ≤ lam + 14 * ℓ.eta + 16 by linarith) a8 n6 hΩ))
  · exact close_W g M (Hc J J₀ δ c₂ f₁ (dep' p) lam x w I _ ((le_max_right _ _).trans hJ) hn hc f0 f1 M.e0 k M (seesEndK_of_W g M S.reach S.sees))
  · exact fun s u hu a ha b hb => rt.osc u hu.1 a ha.1 b hb.1
  · intro s p7 u hu a ha b hb
    have cl : Cell.Closed ((0, 0), 1) u := hu.2.2.2.2.elim (fun q => absurd (p7.symm.trans q.1) (by norm_num)) fun q => q.2.1 p7
    exact rt.shut u hu.1 hu.2.1 cl a ha.1 b hb.1

/-- a shift of the depth changes only the constant `C` -/
theorem log_shift {P : Type*} {dep : P → ℝ} {val : P → Set ℝ} (r : ℝ) (H : LogRatios (fun p => dep p - r) val) : LogRatios dep val := by
  obtain ⟨C, κ, k0, H⟩ := H
  refine ⟨C * Real.exp (κ * r), κ, k0, fun p a ha b hb => (H p a ha b hb).trans (le_of_eq ?_)⟩
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **THE PLAIN HALF, line A, in the one wording** -/
theorem plain_half_W {P : Type*} {dep : P → ℝ} {val : P → Set ℝ} {h a₀ : ℝ} (h0 : 0 ≤ h) (ha : 0 < a₀) (lo : ∀ p, ∀ a ∈ val p, a₀ ≤ a) (small : ∀ p, ∀ a ∈ val p, ∀ b ∈ val p, |a - b| ≤ h)
    (tA : KagomeFront.BeginningsK) (cert : Certificate) (ears : Ears) (hL : LegalisesG Gen.lA QLow) (A : LeftW Gen.lA) (w : ℤ) (rat : ∀ p, RatAt (val p) (dep p) h w) : LogRatios dep val :=
  have e6 : Gen.lA.eta ≤ 1000000 := by rw [numerals.2.2.1]; norm_num
  have hb := Gen.beginningsK_lA.2 tA
  log_shift 4 (ratios_of_fills Gen.fulllA Gen.upperlA aboveA numA h0 ha lo small hb (fills_of_E Gen.fulllA Gen.upperlA aboveA numA e6 hb
    (leftE_of_W (dep' := fun p => dep p - 4) Gen.fulllA numA Gen.upperlA aboveA e6 hb chances_A cert ears hL A w (fun p => by linarith) rat)))

end KagomeFront

#print axioms KagomeFront.leftE_of_W
#print axioms KagomeFront.plain_half_W
