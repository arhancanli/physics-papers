/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.ExampleF
import KagomeFront.ModelThree

/-! # The assembled theorem for THE fitting states `fitEnd`

**`plain_half_F`**: `plain_half_E` with `z = fitEnd`.  The fields `begins` (`begin_end`) and `fails` (`fail_end`) are proved here; the sizes, the constants `ps = (1 - f_1)^(3 lam)`, `pc = min (10^-24) ((1 - f_1)^6)`, the region, the start cell and the number `N` of rows of `K'` are explicit.
What is assumed has a name, and nothing else is assumed:
numerical certificates: `Certificate` (the seven numbers), `Ears` (Lemma 9.2: every window of the first ray and at `K'` has an `f < 1`; `f_1 < 1` is PROVED from it, `start_close`);
trees: `tA`, `tB`, `tC` (proved in Lean by evaluation: TreesAll, LineB, LineC; put in by FinalI for the last build);
for each line: `LegalisesG` and the fields of `NeedsF`, and `LocalWin` (Lemma 3.1 of the text, paper only).
NOT SHOWN: one model that satisfies all fields of `NeedsF` at once. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

/-- rows of `K'` that are cut, radius of the region.  The region `outside (radF c)` reaches `3 * radF c + 12` fine rows down, that is `⌈n⌉ + 6` coarse rows; the join (`StartC`, KagomeGap) asks `radF c + 5 = ⌈n⌉ + 7` rows or more, the closing at `K'` (`seesEnd_band`) `n + 7`. `⌈n⌉ + 11` -/
noncomputable abbrev rowsF (c : Params) : ℕ := ⌈c.n⌉₊ + 11
noncomputable abbrev radF (c : Params) : ℤ := ⌈c.n⌉ + 2
/-- the chance that a unit at `K'` closes -/
noncomputable def pcF (f₁ : ℝ) : ℝ := min (1 / 10 ^ 24) ((1 - f₁) ^ 6)
abbrev WalkF (ℓ : Gen.Line) (c : Params) (lam : ℕ) (x : ℕ → ℤ) (w : ℤ) (I : Inv) := LineWalk ℓ c (wideL lam) (lawL ℓ c lam x w I)

/-- **what is left for one line at one place**, by name.  `v`: the values of the ratio at this place, `h`: the bound that holds without a circuit -/
structure NeedsF (ℓ : Gen.Line) (Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop) (c : Params) (lam : ℕ) (x : ℕ → ℤ) (w : ℤ) (I : Inv) (m : Model) (v : Set ℝ) (h : ℝ) : Prop where
  /-- OPEN: the invariant of the lost points holds when a try begins; asked only for a straight row and for points that are corners of lost triangles of fitting states -/
  first : ∀ s : WalkF ℓ c lam x w I, s.start → s.ph = 0 → ∀ t : State c (14 * (ℓ.eta : ℝ)) (wideL lam) (lawK c (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) c.n) x (w + 6)), t.ph = 0 → ¬ t.start → t.B.Γ.p t.B.a = s.B.Γ.p s.B.a → t.mark.past.e = 0 → (∀ k, t.B.Γ.D k = 0) →
    t.mark.lost = seenLost (reg (radF c)) (kSteps x (rowsF c)) m s → I t.ph t.mark.past t.B t.mark.lost
  /-- OPEN: a unit keeps the invariant -/
  keep : KeepU c (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) c.n) x (w + 6) I Q
  /-- OPEN (the rest from the fitting states): a unit in the phases 0 to 5 -/
  six : ∀ (s : WalkF ℓ c lam x w I) (l : List ℕ) (T N : ℕ), s.ph ≤ 5 → ¬ s.start → s.B.Sound l T N → ∀ t : Fin 7 → WalkF ℓ c lam x w I, (∀ i : Fin 7, ((i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → TrT ℓ Q s l N i (t i)) → ¬ s.Low →
    UnitSix (ball (radF c)) (kSteps x (rowsF c)) m (fitEnd (reg (radF c)) (kSteps x (rowsF c)) m s) s.mark.past s.B ((Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).map fun f : ℕ => (f : ℝ) / 10000) fun i => (t i).B
  /-- OPEN: the direction is turned -/
  turn : TurnR c (14 * (ℓ.eta : ℝ)) (wideL lam) (lawL ℓ c lam x w I) m.ens (fitK (reg (radF c)) (kSteps x (rowsF c)) m)
  /-- OPEN: the target line is put anew -/
  last : LastR c (14 * (ℓ.eta : ℝ)) (wideL lam) (lawL ℓ c lam x w I) m.ens (fitK (reg (radF c)) (kSteps x (rowsF c)) m)
  /-- OPEN: the circuit closes at `K'`; CloseF.lean (`close_F`) gives this field from `SeesEnd`, as `closeR_end` does for `fitEnd` -/
  close : CloseR c (14 * (ℓ.eta : ℝ)) (wideL lam) (lawL ℓ c lam x w I) m.ens (fitK (reg (radF c)) (kSteps x (rowsF c)) m)
  /-- OPEN (Lemma 3.3 (iii) of the text) -/
  osc : ∀ u, Cell.Held m.e₀ u → m.ens.Osc u h
  /-- OPEN: a closed circuit fixes the ratio -/
  shut : ∀ u, Cell.Held m.e₀ u → (∀ q ∈ kSteps x (rowsF c), q ∈ u.M) → Cell.Closed m.e₀ u → m.ens.Osc u 0
  /-- OPEN: the values of the theorem are ratios of the start cell -/
  start : v ⊆ m.ens.R ⟨outside (radF c), kSteps x (rowsF c)⟩

/-- **what is left for a line**, for the numbers `seven` and one number `f_1 < 1` for all windows of Lemma 9.2 -/
def LeftF (ℓ : Gen.Line) {P : Type*} (dep : P → ℝ) (val : P → Set ℝ) (h : ℝ) : Prop := ∀ (C : Certificate) (f₁ : ℝ) (f0 : 0 < f₁) (f1 : f₁ < 1) (E : EarsAt f₁), (∀ k, seven k ≤ f₁) → ∃ Q, LegalisesG ℓ Q ∧ ∃ (w : ℤ) (J' : ℝ),
  ∀ (J : ℝ) (J₀ : ℕ) (δ c₂ : ℝ), J' ≤ J → 0 < δ → 0 < c₂ → ∃ lam₁ : ℕ, ∀ lam, lam₁ ≤ lam → ∃ N₁ : ℝ, ∀ p, N₁ ≤ dep p →
    ∃ (x : ℕ → ℤ) (I : Inv) (Rat : Cell → Set ℝ) (L : LocalWin ((0, 0), 1) Rat), KLine x w ∧ NeedsF ℓ Q (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) (pcF f₁) (dep p)) lam x w I (model_three L C f0 f1 E) (val p) h

theorem leftE_of_F {ℓ : Gen.Line} (Fl : ℓ.Full) (Up : ℓ.Upper) (Ab : ℓ.Above) (e6 : ℓ.eta ≤ 1000000) {P : Type*} {dep : P → ℝ} {val : P → Set ℝ} {h : ℝ} (C : Certificate) (E : Ears) (H : LeftF ℓ dep val h) : LeftE ℓ dep val h := by
  obtain ⟨f₁, f0, f1, f7, ea, -, -, -⟩ := start_close E
  obtain ⟨Q, hL, w, J', H⟩ := H C f₁ f0 f1 ea f7
  have P' := fareG Fl Up Ab
  have e1 : (1 : ℝ) ≤ ℓ.eta := by exact_mod_cast Fl.pos
  have e6' : (ℓ.eta : ℝ) ≤ 1000000 := by exact_mod_cast e6
  have q0 : 0 < 1 - f₁ := by linarith
  refine ⟨Q, hL, w, max J' 0, fun J J₀ δ c₂ hJ d1 d2 => ?_⟩
  obtain ⟨lam₁, H⟩ := H J J₀ δ c₂ ((le_max_left _ _).trans hJ) d1 d2
  refine ⟨max lam₁ (max 3 (w + 6).toNat), fun lam hl => ?_⟩
  obtain ⟨N₁, H⟩ := H lam ((le_max_left _ _).trans hl)
  have l3 : 3 ≤ lam := (le_max_left _ _).trans ((le_max_right _ _).trans hl)
  have wl : w + 6 ≤ lam := by have := (le_max_right 3 (w + 6).toNat).trans ((le_max_right _ _).trans hl); omega
  have ps0 : 0 < (1 - f₁) ^ (3 * lam) := pow_pos q0 _
  have ps1 : (1 - f₁) ^ (3 * lam) < 1 := pow_lt_one₀ q0.le (by linarith) (by omega)
  refine ⟨(1 - f₁) ^ (3 * lam), pcF f₁, max N₁ (farL lam), ps0, ps1, lt_min (by norm_num) (pow_pos q0 _), (min_le_left _ _).trans (by norm_num), fun p hp => ?_⟩
  obtain ⟨x, I, Rat, L, k, S⟩ := H p ((le_max_left _ _).trans hp)
  have hn : farL lam ≤ dep p := (le_max_right _ _).trans hp
  have j0 : (0 : ℝ) ≤ J := (le_max_right _ _).trans hJ
  have Rm : Room (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) (pcF f₁) (dep p)) (14 * (ℓ.eta : ℝ)) (wideL lam) := room_cst e1 j0 hn
  obtain ⟨-, -, -, a4, a5, -, -, a8⟩ := consts e1 e6' hn k.w0 wl
  have w0 : (0 : ℝ) ≤ w := by exact_mod_cast k.w0
  have lr : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
  have hn' : 1048576 * ((lam : ℝ) + 73) ≤ dep p := hn
  have n6 : (6 : ℝ) ≤ dep p / 1048576 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have n0 : 0 < dep p := by linarith
  have hR : dep p + 2 ≤ ((⌈dep p⌉ + 2 : ℤ) : ℝ) := by push_cast; linarith [Int.le_ceil (dep p)]
  have hΩ : ∀ s : WalkF ℓ (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) (pcF f₁) (dep p)) lam x w I, s.ph = 0 → reg (⌈dep p⌉ + 2) s = ball (⌈dep p⌉ + 2) := fun s q => reg_ball (by omega)
  obtain ⟨s, s1, s2, s3, s4, -⟩ := start_I (ℓ := ℓ) (J := J) (K₃ := J₀) (δ := δ) (c₂ := c₂) (ps := (1 - f₁) ^ (3 * lam)) (pc := pcF f₁) (I := I) e1 e6' hn k wl
  refine ⟨x, I, (model_three L C f0 f1 ea).ens, fitEnd (reg (⌈dep p⌉ + 2)) (kSteps x (⌈dep p⌉₊ + 11)) (model_three L C f0 f1 ea), S.keep, ?_, turn_end S.turn, last_end S.last, ?_, ?_, close_end S.close, osc_end S.osc, shut_end fun s q u hu => S.shut u hu.2.1.1 hu.2.1.2 (hu.2.2.1 q),
    s, s1, s2, s3, s4, _, start_cell k rfl (by omega) (by have := Int.ceil_pos.2 n0; omega) (by change 3 * dep p ≤ _; push_cast; linarith [Int.le_ceil (dep p)]) s s1 s2, S.start⟩
  · refine runs_end (whole_k _ _) (fun s t a b => by rw [hΩ s a, hΩ t b]) fun s l T N a b So t ht lo => ⟨?_, fun i hi => ?_⟩
    · rw [reg_ball (by omega)]; exact S.six s l T N a b So t ht lo
    · have q := (ht i hi).2.1.ph
      rw [reg_ball (by omega), reg_ball (by omega)]
  · exact begin_end P' Rm rfl le_rfl le_rfl l3 (show (lam : ℝ) ≤ lam + 14 by linarith) ps0 ps1 k a4 (show (5 : ℝ) ≤ lam + 14 * ℓ.eta + 16 by linarith) n6 hR (show dep p ≤ ((⌈dep p⌉₊ + 11 : ℕ) : ℝ) by push_cast; linarith [Nat.le_ceil (dep p)]) rfl hΩ (f₁ := f₁) (fun _ _ A D j l => Or.inr ⟨⟨A, D, j, l⟩, rfl⟩) rfl S.first
  · exact fail_end k (show (w : ℝ) + 6 ≤ lam + 14 * ℓ.eta + 16 by linarith) a8 n6 hΩ

/-- **THE FINAL THEOREM with `fitEnd`**: bounds `h` without a circuit (`small`), three trees, two numerical certificates, and for a line whose limits hold `LeftF` -/
theorem plain_half_F (v : Seven) {P : Type*} {dep : P → ℝ} {val : P → Set ℝ} {h a₀ : ℝ} (h0 : 0 ≤ h) (ha : 0 < a₀) (lo : ∀ p, ∀ a ∈ val p, a₀ ≤ a) (small : ∀ p, ∀ a ∈ val p, ∀ b ∈ val p, |a - b| ≤ h)
    (tA : KagomeFront.BeginningsK) (tB : Gen.BeginningsK Gen.lineB) (tC : Gen.BeginningsK Gen.lineC) (cert : Certificate) (ears : Ears) (A : v.A → LeftF Gen.lA dep val h) (B : v.B → LeftF Gen.lineB dep val h) (C : v.C → LeftF Gen.lineC dep val h)
    (need : v.A ∨ v.B ∨ v.C) : LogRatios dep val :=
  plain_half_E v h0 ha lo small tA tB tC (fun n => leftE_of_F Gen.fulllA Gen.upperlA aboveA (by rw [numerals.2.2.1]; norm_num) cert ears (A n)) (fun n => leftE_of_F Gen.fullB Gen.upperB aboveB (by rw [numerals.2.2.2.1]; norm_num) cert ears (B n))
    (fun n => leftE_of_F Gen.fullC Gen.upperC aboveC (by rw [numerals.2.2.2.2]; norm_num) cert ears (C n)) need

end KagomeFront

#print axioms KagomeFront.leftE_of_F
#print axioms KagomeFront.plain_half_F
