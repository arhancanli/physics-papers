/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.NeedsQ
import KagomeFront.CloseF
import KagomeFront.DeadLow
import KagomeGap.Core

/-! # The final theorem with the core and the base corner;

**The core**: the ratio of a cell is used only if the cell holds the core (`coreR`), and a try counts only if its window does not meet the core (`Num` of `model_core`).  The rest of `NeedsQ` stays as it is: "no window meets the core" sits in the field `num` of `UnitSix`
(`num_off`), so in `six`, in `SeesEnd` and in the tries of `begins`.  `LocalWinC`, `RatC`: what is asked of the ratio, only for cells that hold the core.  `Cell.Held` is not used for the ratio any more (HeldNot.lean: with it alone the ratio has no bound).
`e_0` in the second or third position `e₀At t` of the coarse edge: the ratio of the cell `(U, M)` is then the one of the cut set `M ∪ behind t` at the step `e₀At t`; both lie in the core, which no window meets.
**The base corner**: `QLow` for `QGeo`, and the invariant of the walk implies `Board.Low` (field `low`), in every phase. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

open Classical in
/-- **Lemma 3.1 for the concrete ratio, only where the core is held and not met** (weaker than `LocalWin`). Or the try changes nothing: a direction `≥ 6` has an empty window and cuts no step -/
def LocalWinC (K₀ : Set Win.Step) (R : Cell → Set ℝ) : Prop := (∀ z w k, z.CoreHeld K₀ → OffCore (z.win w) → z.Free ((0, 0), 1) w → LooksW k z w →
    (∀ x ∈ R z, x ∈ R (z.cut w) ∧ x ∈ R (z.lose w)) ∨ ∃ X, IsWin k X ∧ Local R z w (form X (std k false (0, 0) 0) (std k false (0, 0) 0)) (form X (std k false (0, 0) 0) (Win.stp (0, 0) 0 :: std k false (0, 0) 0))) ∧
  ∀ z w A B j, z.CoreHeld K₀ → OffCore (z.win w) → z.Free ((0, 0), 1) w → LooksWideW A B j z w →
    (∀ x ∈ R z, x ∈ R (z.cut w) ∧ x ∈ R (z.lose w)) ∨ ∃ X, IsWide A B j X ∧ Local R z w (form X (wide A B j (0, 0) 0) (wide A B j (0, 0) 0)) (form X (wide A B j (0, 0) 0) (Win.stp (0, 0) 0 :: wide A B j (0, 0) 0))

theorem LocalWin.toC {K₀ : Set Win.Step} {R : Cell → Set ℝ} (h : LocalWin ((0, 0), 1) R) : LocalWinC K₀ R := ⟨fun z w k _ _ F l => Or.inr (h.1 z w k F l), fun z w A B j _ _ F l => Or.inr (h.2 z w A B j F l)⟩

/-- the ratio, for cells that hold the core -/
def coreR (K₀ : Set Win.Step) (R : Cell → Set ℝ) : Cell → Set ℝ := fun z => {a | a ∈ R z ∧ z.CoreHeld K₀}

/-- **the model with the core**: a try counts only if its window does not meet the core -/
noncomputable def model_core {K₀ : Set Win.Step} {R : Cell → Set ℝ} (L : LocalWinC K₀ R) (C : Certificate) {f₁ : ℝ} (h0 : 0 < f₁) (h1 : f₁ < 1) (E : EarsAt f₁) : Model where
  e₀ := ((0, 0), 1)
  R := coreR K₀ R
  Num z w f := OffCore (z.win w) ∧ ((∃ k, LooksW k z w ∧ f = seven k) ∨ ((∃ A B j, LooksWideW A B j z w) ∧ f = f₁))
  num z w f h := by
    rcases h with ⟨-, ⟨k, -, rfl⟩ | ⟨-, rfl⟩⟩
    · exact ⟨(seven_pos k).1.le, (seven_pos k).2.le⟩
    · exact ⟨h0.le, h1.le⟩
  split z w f F h x hx := by
    classical
    obtain ⟨o, h⟩ := h
    obtain ⟨hx, H⟩ := hx
    rcases h with ⟨k, l, rfl⟩ | ⟨⟨A, B, j, l⟩, rfl⟩
    · rcases L.1 z w k H o F l with q | ⟨X, i, loc⟩
      · exact ⟨x, ⟨(q x hx).1, H.cut o⟩, x, ⟨(q x hx).2, H.lose o⟩, by ring⟩
      obtain ⟨φ, ψ, a, b, e, g1, g2⟩ := loc x hx
      obtain ⟨w0, σ, s1, s2, s3⟩ := step_split (C k l.1 X i) (seven_pos k).1 (seven_pos k).2 φ ψ a b
      exact ⟨_, ⟨g1 w0, H.cut o⟩, _, ⟨g2 σ s1 s2, H.lose o⟩, e.trans s3⟩
    · rcases L.2 z w A B j H o F l with q | ⟨X, i, loc⟩
      · exact ⟨x, ⟨(q x hx).1, H.cut o⟩, x, ⟨(q x hx).2, H.lose o⟩, by ring⟩
      obtain ⟨φ, ψ, a, b, e, g1, g2⟩ := loc x hx
      obtain ⟨w0, σ, s1, s2, s3⟩ := step_split (E A B j l.1 X i) h0 h1 φ ψ a b
      exact ⟨_, ⟨g1 w0, H.cut o⟩, _, ⟨g2 σ s1 s2, H.lose o⟩, e.trans s3⟩

/-- **where the demand sits**: `num` of `UnitSix` says that no window of the unit meets the core -/
theorem num_off {K₀ : Set Win.Step} {R : Cell → Set ℝ} {L : LocalWinC K₀ R} {C : Certificate} {f₁ : ℝ} {h0 : 0 < f₁} {h1 : f₁ < 1} {E : EarsAt f₁} {Ω₀ : Set (ℤ × ℤ)} {K' : Set Win.Step} {Z : Set Cell} {A : Past} {B : Board} {fs : List ℝ} {Rs : Fin 7 → Board}
    (S : UnitSix Ω₀ K' (model_core L C h0 h1 E) Z A B fs Rs) : ∀ u ∈ Z, ∀ i, i < fs.length → OffCore ((u.cuts (B.steps i)).win (B.stepAt i)) := fun u hu i h => (S.num u hu i h).1

/-- **what is asked of the ratio**: at most `h` apart on all cells that hold the core; constant once `K'` is cut and `e_0` is shut in; `v`: the values at the start -/
structure RatC (K₀ : Set Win.Step) (Rat : Cell → Set ℝ) (Rad : ℤ) (v : Set ℝ) (h : ℝ) : Prop where
  osc : ∀ u : Cell, u.CoreHeld K₀ → ∀ a ∈ Rat u, ∀ b ∈ Rat u, |a - b| ≤ h
  shut : ∀ u : Cell, u.CoreHeld K₀ → (∀ q ∈ K₀, q ∈ u.M) → Cell.Closed ((0, 0), 1) u → ∀ a ∈ Rat u, ∀ b ∈ Rat u, |a - b| ≤ 0
  start : v ⊆ Rat ⟨outside Rad, K₀⟩

/-- the three demands on the ratio can be met together (the constant ratio) -/
theorem ratC_one {K₀ : Set Win.Step} {Rad : ℤ} : RatC K₀ (fun _ => {1}) Rad {1} 0 where
  osc u _ a ha b hb := by rw [show a = 1 from ha, show b = 1 from hb]; simp
  shut u _ _ _ a ha b hb := by rw [show a = 1 from ha, show b = 1 from hb]; simp
  start := subset_rfl

/-- the start cell holds the core -/
theorem core_start {K₀ : Set Win.Step} {Rad : ℤ} (h : 0 ≤ Rad) : (⟨outside Rad, K₀⟩ : Cell).CoreHeld K₀ where
  kept T hT := fun q => q (by obtain ⟨a, b, c, d⟩ := core_small T hT; unfold hexa; omega)
  cuts _ _ _ _ := Iff.rfl

/-- **what is left for one line at one place, with the core and the base corner** -/
structure NeedsC (ℓ : Gen.Line) (Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop) (c : Params) (lam : ℕ) (x : ℕ → ℤ) (w : ℤ) (I : Inv) (m : Model) (Rat : Cell → Set ℝ) (v : Set ℝ) (h : ℝ) : Prop where
  /-- the walk carries the base corner in the phases 0 to 6 -/
  low : ∀ ph A B L, I ph A B L → B.Low
  keep : KeepU c (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) c.n) x (w + 6) I Q
  /-- a unit in the phases 0 to 5, region by phase -/
  six : ∀ (s : WalkF ℓ c lam x w I) (l : List ℕ) (T N : ℕ), s.ph ≤ 5 → ¬ s.start → s.B.Sound l T N → ∀ t : Fin 7 → WalkF ℓ c lam x w I, (∀ i : Fin 7, ((i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → TrT ℓ Q s l N i (t i)) → ¬ s.Low →
    UnitSix (regP (radF c) x s) (kSteps x (rowsF c)) m (fitEnd (regP (radF c) x) (kSteps x (rowsF c)) m s) s.mark.past s.B ((Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).map fun f : ℕ => (f : ℝ) / 10000) fun i => (t i).B
  /-- a unit keeps the clean part clean: by distance in the phases 1 to 4 (`front_reg`), nothing to show in phase 5, in phase 0 because `K'` is cut and the tries are on its right -/
  quiet : ∀ (s : WalkF ℓ c lam x w I) (l : List ℕ) (T N : ℕ), s.ph ≤ 5 → ¬ s.start → s.B.Sound l T N → ∀ t : Fin 7 → WalkF ℓ c lam x w I, (∀ i : Fin 7, ((i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → TrT ℓ Q s l N i (t i)) → ¬ s.Low →
    ∀ u ∈ fitEndQ (radF c) (kSteps x (rowsF c)) m s, KeepsQuiet (quietN (radF c) x s.ph) (kSteps x (rowsF c)) s.B (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length u
  turn : TurnGeo (radF c) (kSteps x (rowsF c)) c (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) c.n) x (w + 6) I
  last : LastGeo (radF c) (kSteps x (rowsF c)) c (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) c.n) x (w + 6) I
  /-- `begin_end` (proved for `fitEnd`, from the field `first` of `NeedsF`) with the clean part -/
  begins : BeginR c (14 * (ℓ.eta : ℝ)) (wideL lam) (lawL ℓ c lam x w I) m.ens (fitEndQ (radF c) (kSteps x (rowsF c)) m)
  close : CloseR c (14 * (ℓ.eta : ℝ)) (wideL lam) (lawL ℓ c lam x w I) m.ens (fitK (regP (radF c) x) (kSteps x (rowsF c)) m)
  ratio : RatC (kSteps x (rowsF c)) Rat (radF c) v h

/-- the boards of all states but the starts have the base corner -/
theorem NeedsC.low_state {ℓ : Gen.Line} {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} {c : Params} {lam : ℕ} {x : ℕ → ℤ} {w : ℤ} {I : Inv} {m : Model} {Rat : Cell → Set ℝ} {v : Set ℝ} {h : ℝ} (H : NeedsC ℓ Q c lam x w I m Rat v h) (s : WalkF ℓ c lam x w I) (ns : ¬ s.start) (p : s.ph ≤ 6) : s.B.Low := H.low _ _ _ _ (s.legal.2.2.1 ns p)

theorem NeedsC.toQ {ℓ : Gen.Line} {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} {c : Params} {lam : ℕ} {x : ℕ → ℤ} {w : ℤ} {I : Inv} {m : Model} {Rat : Cell → Set ℝ} {v : Set ℝ} {h : ℝ} (H : NeedsC ℓ Q c lam x w I m Rat v h)
    (e0 : m.e₀ = ((0, 0), 1)) (hR : ∀ u, m.R u = coreR (kSteps x (rowsF c)) Rat u) (r0 : 0 ≤ radF c) : NeedsQ ℓ Q c lam x w I m v h where
  keep := H.keep
  six := H.six
  quiet := H.quiet
  turn := H.turn
  last := H.last
  begins := H.begins
  close := H.close
  osc u _ a ha b hb := by
    change a ∈ m.R u at ha; change b ∈ m.R u at hb
    rw [hR] at ha hb
    exact H.ratio.osc u ha.2 a ha.1 b hb.1
  shut u _ k cl a ha b hb := by
    change a ∈ m.R u at ha; change b ∈ m.R u at hb
    rw [hR] at ha hb
    exact H.ratio.shut u ha.2 k (e0 ▸ cl) a ha.1 b hb.1
  start a ha := by
    change a ∈ m.R _
    rw [hR]; exact ⟨H.ratio.start ha, core_start r0⟩

/-- **what is left for a line, with the core and the base corner** -/
def LeftC (ℓ : Gen.Line) {P : Type*} (dep : P → ℝ) (val : P → Set ℝ) (h : ℝ) : Prop := ∀ (C : Certificate) (f₁ : ℝ) (f0 : 0 < f₁) (f1 : f₁ < 1) (E : EarsAt f₁), (∀ k, seven k ≤ f₁) → LegalisesG ℓ QLow ∧ ∃ (w : ℤ) (J' : ℝ),
  ∀ (J : ℝ) (J₀ : ℕ) (δ c₂ : ℝ), J' ≤ J → 0 < δ → 0 < c₂ → ∃ lam₁ : ℕ, ∀ lam, lam₁ ≤ lam → ∃ N₁ : ℝ, ∀ p, N₁ ≤ dep p →
    ∃ (x : ℕ → ℤ) (I : Inv) (Rat : Cell → Set ℝ) (L : LocalWinC (kSteps x (rowsF (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) (pcF f₁) (dep p)))) Rat), KLine x w ∧ NeedsC ℓ QLow (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) (pcF f₁) (dep p)) lam x w I (model_core L C f0 f1 E) Rat (val p) h

theorem leftE_of_C {ℓ : Gen.Line} (Fl : ℓ.Full) (Up : ℓ.Upper) (Ab : ℓ.Above) (e6 : ℓ.eta ≤ 1000000) {P : Type*} {dep : P → ℝ} {val : P → Set ℝ} {h : ℝ} (C : Certificate) (E : Ears) (H : LeftC ℓ dep val h) : LeftE ℓ dep val h := by
  obtain ⟨f₁, f0, f1, f7, ea, -, -, -⟩ := start_close E
  obtain ⟨hL, w, J', H⟩ := H C f₁ f0 f1 ea f7
  have P' := fareG Fl Up Ab
  have e1 : (1 : ℝ) ≤ ℓ.eta := by exact_mod_cast Fl.pos
  have e6' : (ℓ.eta : ℝ) ≤ 1000000 := by exact_mod_cast e6
  have q0 : 0 < 1 - f₁ := by linarith
  refine ⟨QLow, hL, w, max J' 0, fun J J₀ δ c₂ hJ d1 d2 => ?_⟩
  obtain ⟨lam₁, H⟩ := H J J₀ δ c₂ ((le_max_left _ _).trans hJ) d1 d2
  refine ⟨max lam₁ (max 3 (w + 6).toNat), fun lam hl => ?_⟩
  obtain ⟨N₁, H⟩ := H lam ((le_max_left _ _).trans hl)
  have l3 : 3 ≤ lam := (le_max_left _ _).trans ((le_max_right _ _).trans hl)
  have wl : w + 6 ≤ lam := by have := (le_max_right 3 (w + 6).toNat).trans ((le_max_right _ _).trans hl); omega
  have ps0 : 0 < (1 - f₁) ^ (3 * lam) := pow_pos q0 _
  have ps1 : (1 - f₁) ^ (3 * lam) < 1 := pow_lt_one₀ q0.le (by linarith) (by omega)
  refine ⟨(1 - f₁) ^ (3 * lam), pcF f₁, max N₁ (farL lam), ps0, ps1, lt_min (by norm_num) (pow_pos q0 _), (min_le_left _ _).trans (by norm_num), fun p hp => ?_⟩
  obtain ⟨x, I, Rat, L, k, S⟩ := H p ((le_max_left _ _).trans hp)
  have S := S.toQ rfl (fun _ => rfl) (by
    have a : 1048576 * ((lam : ℝ) + 73) ≤ dep p := (le_max_right _ _).trans hp
    have b : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
    have := Int.ceil_pos.2 (show (0 : ℝ) < dep p by linarith)
    change (0 : ℤ) ≤ ⌈dep p⌉ + 2; omega)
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
  have hΩ : ∀ s : WalkF ℓ (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) (pcF f₁) (dep p)) lam x w I, s.ph = 0 → regP (⌈dep p⌉ + 2) x s = ball (⌈dep p⌉ + 2) := fun s q => regP_zero q
  obtain ⟨s, s1, s2, s3, s4, -⟩ := start_I (ℓ := ℓ) (J := J) (K₃ := J₀) (δ := δ) (c₂ := c₂) (ps := (1 - f₁) ^ (3 * lam)) (pc := pcF f₁) (I := I) e1 e6' hn k wl
  have hK := whole_k x (⌈dep p⌉₊ + 11)
  refine ⟨x, I, (model_core L C f0 f1 ea).ens, fitEndQ (⌈dep p⌉ + 2) (kSteps x (⌈dep p⌉₊ + 11)) (model_core L C f0 f1 ea), S.keep, ?_, turn_endQ k S.turn, last_endQ k S.last, S.begins, ?_, close_endQ S.close, osc_endQ S.osc, shut_endQ S.shut,
    s, s1, s2, s3, s4, _, startQ hK s1 s2 (start_cell k rfl (by omega) (by have := Int.ceil_pos.2 n0; omega) (by change 3 * dep p ≤ _; push_cast; linarith [Int.le_ceil (dep p)]) s s1 s2), S.start⟩
  · exact runs_endQ _ hK (fun s t a b => by rw [regP_zero a, regP_zero b]) (fun s l T N a b So t ht lo => ⟨S.six s l T N a b So t ht lo, fun i hi => (regP_unit (ht i hi).2.1).le⟩) S.quiet
  · exact fail_endQ (fail_end k (show (w : ℝ) + 6 ≤ lam + 14 * ℓ.eta + 16 by linarith) a8 n6 hΩ)

/-- **THE FINAL THEOREM, line A, with the core and the base corner**: use this one -/
theorem plain_half_C {P : Type*} {dep : P → ℝ} {val : P → Set ℝ} {h a₀ : ℝ} (h0 : 0 ≤ h) (ha : 0 < a₀) (lo : ∀ p, ∀ a ∈ val p, a₀ ≤ a) (small : ∀ p, ∀ a ∈ val p, ∀ b ∈ val p, |a - b| ≤ h)
    (tA : KagomeFront.BeginningsK) (cert : Certificate) (ears : Ears) (A : LeftC Gen.lA dep val h) : LogRatios dep val :=
  have e6 : Gen.lA.eta ≤ 1000000 := by rw [numerals.2.2.1]; norm_num
  ratios_of_fills Gen.fulllA Gen.upperlA aboveA numA h0 ha lo small (Gen.beginningsK_lA.2 tA) (fills_of_E Gen.fulllA Gen.upperlA aboveA numA e6 (Gen.beginningsK_lA.2 tA) (leftE_of_C Gen.fulllA Gen.upperlA aboveA e6 cert ears A))

end KagomeFront

#print axioms KagomeFront.num_off
#print axioms KagomeFront.ratC_one
#print axioms KagomeFront.leftE_of_C
#print axioms KagomeFront.plain_half_C
