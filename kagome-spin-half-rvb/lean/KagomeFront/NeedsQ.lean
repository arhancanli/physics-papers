/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LooksSwap
import KagomeFront.RegPhase

/-! # The final theorem with THE region by phase (`runs_endQ`, `leftE_of_Q`: proofs of `runs_end` (FitZ) and `leftE_of_F` (AssembledF), carried over)

`NeedsF` has a false field (`turn`, see RegPhase).  `NeedsQ`: the same list with the region `regP` and the clean part `Quiet`; `leftE_of_Q`, **`plain_half_Q`** (line A): use these.
`needsQ_one`: the ratio constantly 1: the fields `osc`, `shut`, `start` hold, so all fields hold at once as soon as the geometric ones do; these speak of boards, windows and lost cells only, and are the same statements for every ratio (`six_same`). -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

section
variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {w W : ℤ} {I : Inv} {m : Model} {K₀ : Set Win.Step} {ℓ : Pic.Gen.Line} {R : ℤ} {s t : State c K Kf (lawI c K Kf Λ x W I)} {u : Cell}

/-- **THE fitting states** -/
def fitEndQ (R : ℤ) (K₀ : Set Win.Step) (m : Model) (s : State c K Kf (lawI c K Kf Λ x W I)) : Set Cell := {u | u ∈ fitEnd (regP R x) K₀ m s ∧ Quiet (quietN R x s.ph) K₀ u}

/-- a unit keeps the clean part `N`, after every loss and after success -/
def KeepsQuiet (N : Set (ℤ × ℤ)) (K₀ : Set Win.Step) (B : Board) (len : ℕ) (u : Cell) : Prop := (∀ i, i < len → Quiet N K₀ ((u.cuts (B.steps i)).lose (B.stepAt i))) ∧ Quiet N K₀ (u.cuts (B.steps len))

theorem endQ_eq (p : s.ph ≠ 0) : fitEndQ R K₀ m s = fitQ R K₀ m s := by unfold fitEndQ fitQ; rw [end_eq p]
theorem quiet_late (p : 5 ≤ s.ph) : fitQ R K₀ m s = fitK (regP R x) K₀ m s := Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, fun X d _ a => by rcases a.2.2 with q | q <;> omega⟩⟩

theorem turn_endQ (k : KLine x w) (H : TurnGeo R K₀ c K Kf Λ x W I) : TurnR c K Kf (lawI c K Kf Λ x W I) m.ens (fitEndQ R K₀ m) := fun C s a1 a2 a3 a4 a5 a6 a7 a8 => by
  obtain ⟨D, q⟩ := turnR_Q (m := m) k H C s a1 a2 a3 a4 a5 a6 a7 a8
  refine ⟨D, fun i => ⟨(q i).1, fun v hv => ?_⟩⟩
  have p := (q i).1.ph
  rw [endQ_eq (by omega)]; exact (q i).2 ⟨end_K (round_not_low a6) hv.1, hv.2⟩

theorem last_endQ (k : KLine x w) (H : LastGeo R K₀ c K Kf Λ x W I) : LastR c K Kf (lawI c K Kf Λ x W I) m.ens (fitEndQ R K₀ m) := fun C s a1 a2 a3 a4 a5 a6 a7 => by
  obtain ⟨D, q⟩ := lastR_Q (m := m) k H C s a1 a2 a3 a4 a5 a6 a7
  refine ⟨D, fun i => ⟨(q i).1, fun v hv => ?_⟩⟩
  have p := (q i).1.ph
  rw [endQ_eq (by omega)]; exact (q i).2 ⟨end_K (round_not_low a5) hv.1, hv.2⟩

theorem close_endQ (h : CloseR c K Kf (lawI c K Kf Λ x W I) m.ens (fitK (regP R x) K₀ m)) : CloseR c K Kf (lawI c K Kf Λ x W I) m.ens (fitEndQ R K₀ m) := fun C s a1 a2 a3 a4 a5 a6 => by
  obtain ⟨D, u1, u2, u3⟩ := h C s a1 a2 a3 a4 a5 a6
  have ph : ∀ i, 5 ≤ (D.next s i).ph := fun i => by
    rcases u1 with ⟨-, k⟩ | ⟨k, -⟩
    · have := (k i).ph; omega
    · rcases (k i).2 with k | k
      · omega
      · have := k.ph; omega
  exact ⟨D, u1, u2, fun d hd v hv => u3 d (fun i p v hv => hd i p v (by rw [endQ_eq (by have := ph i; omega), quiet_late (ph i)]; exact hv)) v (by rwa [endQ_eq (by omega), quiet_late (by omega)] at hv)⟩

theorem osc_endQ {h : ℝ} (hO : ∀ u, Cell.Held m.e₀ u → m.ens.Osc u h) : ∀ s, ∀ u ∈ fitEndQ (I := I) (Λ := Λ) (c := c) (K := K) (Kf := Kf) (W := W) (x := x) R K₀ m s, m.ens.Osc u h := fun s u hu => osc_end hO s u hu.1
theorem shut_endQ (hO : ∀ u, Cell.Held m.e₀ u → (∀ q ∈ K₀, q ∈ u.M) → Cell.Closed m.e₀ u → m.ens.Osc u 0) : ∀ s, s.ph = 7 → ∀ u ∈ fitEndQ (I := I) (Λ := Λ) (c := c) (K := K) (Kf := Kf) (W := W) (x := x) R K₀ m s, m.ens.Osc u 0 := fun s p u hu =>
  shut_end (Ω := regP R x) (fun s q u hu => hO u hu.2.1.1 hu.2.1.2 (hu.2.2.1 q)) s p u hu.1

theorem fail_endQ (h : FailR c K Kf (lawI c K Kf Λ x W I) m.ens (fitEnd (regP R x) K₀ m)) : FailR c K Kf (lawI c K Kf Λ x W I) m.ens (fitEndQ R K₀ m) := fun C s fa => by
  obtain ⟨D, q⟩ := h C s fa
  refine ⟨D, fun i => ?_⟩
  obtain ⟨a, b, e, f, g⟩ := q i
  have p0 : s.ph = 0 := fa.1
  exact ⟨a, b, e, f, fun v hv => ⟨g hv.1, by rw [b, ← p0]; exact hv.2⟩⟩

/-- the start cell is clean -/
theorem startQ {N : ℕ} {R' : ℤ} (hK : WholeK (kSteps x N)) (st : s.start) (p0 : s.ph = 0) (h : (⟨outside R', kSteps x N⟩ : Cell) ∈ fitEnd (reg R') (kSteps x N) m s) : (⟨outside R', kSteps x N⟩ : Cell) ∈ fitEndQ R' (kSteps x N) m s := by
  refine ⟨?_, fun X d d6 a _ nk => ⟨fun q hq hm => nk fun r hr => ?_, open_ball d6 a.1⟩⟩
  · have e : reg R' s = regP R' x s := by rw [regP_zero p0, reg_ball (by omega)]
    unfold fitEnd fitK at h ⊢; rwa [e] at h
  · exact hK.2 X d d6 q hq hm r hr

/-- **the field `runs` for THE fitting states**, from `UnitSix` for these states -/
theorem runs_endQ (R : ℤ) {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} (hK : WholeK K₀) (hΩ : ∀ s t : State c K Kf (lawI c K Kf Λ x W I), s.ph = 0 → t.ph = 0 → regP R x s = regP R x t)
    (H : ∀ (s : State c K Kf (lawI c K Kf Λ x W I)) (l : List ℕ) (T N : ℕ), s.ph ≤ 5 → ¬ s.start → s.B.Sound l T N → ∀ t : Fin 7 → State c K Kf (lawI c K Kf Λ x W I),
      (∀ i : Fin 7, ((i : ℕ) < (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → TrT ℓ Q s l N i (t i)) → ¬ s.Low →
        UnitSix (regP R x s) K₀ m (fitEnd (regP R x) K₀ m s) s.mark.past s.B ((Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).map fun f : ℕ => (f : ℝ) / 10000) (fun i => (t i).B) ∧ ∀ i : Fin 7, ((i : ℕ) < (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → regP R x (t i) ⊆ regP R x s)
    (Hq : ∀ (s : State c K Kf (lawI c K Kf Λ x W I)) (l : List ℕ) (T N : ℕ), s.ph ≤ 5 → ¬ s.start → s.B.Sound l T N → ∀ t : Fin 7 → State c K Kf (lawI c K Kf Λ x W I),
      (∀ i : Fin 7, ((i : ℕ) < (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → TrT ℓ Q s l N i (t i)) → ¬ s.Low → ∀ u ∈ fitEndQ R K₀ m s, KeepsQuiet (quietN R x s.ph) K₀ s.B (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).length u) :
    RunsU c K Kf (lawI c K Kf Λ x W I) m.ens (fitEndQ R K₀ m) ℓ (TrT ℓ Q) := by
  rintro s l T N p st S t hT lo u ⟨hu, qu⟩
  obtain ⟨q1, q2⟩ := Hq s l T N p st S t hT lo u ⟨hu, qu⟩
  have hh := end_high lo hu
  obtain ⟨R, small⟩ := H s l T N p st S t hT lo
  have L := losses_len ℓ (Pic.unitK ⟨true, l, 0⟩ N)
  have T6 := hT 6 (Or.inr rfl)
  have Ti := fun (i : Fin 7) (hi : (i : ℕ) < (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).length) => hT i (Or.inl hi)
  obtain ⟨r, r1, r2⟩ := core_run (L := s.mark.lost) (n := c.n) hK R hu (K_good st (end_K lo hu))
  have e : ((Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).map fun f : ℕ => (f : ℝ) / 10000).length = (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).length := List.length_map _
  have ph : ∀ i, UnitMove s (t i) → (t i).ph ≠ 7 := fun i M => by have := M.ph; omega
  rw [e] at r1 r2
  refine ⟨_, _, _, r, fun i hi => ?_, ?_⟩
  · have hi' : (i : ℕ) < (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).length := by rw [Cell.losts_length] at hi; simpa [Board.steps] using hi
    have i6 : i ≠ 6 := fun h => by rw [h] at hi'; change 6 < _ at hi'; omega
    obtain ⟨a, b, -⟩ := trT_record _ _ _ _ _ (Ti i hi')
    have M := (Ti i hi').2.1
    have tk : (s.B.steps ((Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).map fun f : ℕ => (f : ℝ) / 10000).length).take i = s.B.steps i := by unfold Board.steps; rw [← List.map_take, List.take_range, min_eq_left (by rw [e]; exact hi'.le)]
    rw [Cell.losts_get, tk, show (s.B.steps ((Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).map fun f : ℕ => (f : ℝ) / 10000).length)[(i : ℕ)]'(by rw [Cell.losts_length] at hi; exact hi) = s.B.stepAt i by simp [Board.steps]]
    refine ⟨Or.inl ⟨good_K (ph i M) (small i (Or.inl hi')) (by rw [a, b i6]; exact r1 i hi'), fun q0 ns => ?_⟩, by rw [M.ph]; exact q1 i hi'⟩
    rw [hΩ (t i) s q0 (M.ph.symm.trans q0)]; exact (high_cuts M st hh i).2 q0 ns
  · obtain ⟨a, -, b⟩ := trT_record _ _ _ _ _ T6
    have M := T6.2.1
    obtain ⟨k, h, D, eB⟩ := T6.2.2.2 rfl
    refine ⟨Or.inl ⟨good_K (ph 6 M) (small 6 (Or.inr rfl)) (by rw [a, b rfl, eB, e]; exact r2 k h D), fun q0 ns => ?_⟩, by rw [M.ph, e]; exact q2⟩
    rw [hΩ (t 6) s q0 (M.ph.symm.trans q0)]; exact (high_cuts M st hh _).1 q0 ns

end

/-- **what is left for one line at one place**; who: -/
structure NeedsQ (ℓ : Gen.Line) (Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop) (c : Params) (lam : ℕ) (x : ℕ → ℤ) (w : ℤ) (I : Inv) (m : Model) (v : Set ℝ) (h : ℝ) : Prop where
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
  osc : ∀ u, Cell.Held m.e₀ u → m.ens.Osc u h
  shut : ∀ u, Cell.Held m.e₀ u → (∀ q ∈ kSteps x (rowsF c), q ∈ u.M) → Cell.Closed m.e₀ u → m.ens.Osc u 0
  start : v ⊆ m.ens.R ⟨outside (radF c), kSteps x (rowsF c)⟩

/-- **what is left for a line**, for the numbers `seven` and one number `f_1 < 1` for all windows of Lemma 9.2 -/
def LeftQ (ℓ : Gen.Line) {P : Type*} (dep : P → ℝ) (val : P → Set ℝ) (h : ℝ) : Prop := ∀ (C : Certificate) (f₁ : ℝ) (f0 : 0 < f₁) (f1 : f₁ < 1) (E : EarsAt f₁), (∀ k, seven k ≤ f₁) → ∃ Q, LegalisesG ℓ Q ∧ ∃ (w : ℤ) (J' : ℝ),
  ∀ (J : ℝ) (J₀ : ℕ) (δ c₂ : ℝ), J' ≤ J → 0 < δ → 0 < c₂ → ∃ lam₁ : ℕ, ∀ lam, lam₁ ≤ lam → ∃ N₁ : ℝ, ∀ p, N₁ ≤ dep p →
    ∃ (x : ℕ → ℤ) (I : Inv) (Rat : Cell → Set ℝ) (L : LocalWin ((0, 0), 1) Rat), KLine x w ∧ NeedsQ ℓ Q (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) (pcF f₁) (dep p)) lam x w I (model_three L C f0 f1 E) (val p) h

theorem leftE_of_Q {ℓ : Gen.Line} (Fl : ℓ.Full) (Up : ℓ.Upper) (Ab : ℓ.Above) (e6 : ℓ.eta ≤ 1000000) {P : Type*} {dep : P → ℝ} {val : P → Set ℝ} {h : ℝ} (C : Certificate) (E : Ears) (H : LeftQ ℓ dep val h) : LeftE ℓ dep val h := by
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
  have hΩ : ∀ s : WalkF ℓ (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) (pcF f₁) (dep p)) lam x w I, s.ph = 0 → regP (⌈dep p⌉ + 2) x s = ball (⌈dep p⌉ + 2) := fun s q => regP_zero q
  obtain ⟨s, s1, s2, s3, s4, -⟩ := start_I (ℓ := ℓ) (J := J) (K₃ := J₀) (δ := δ) (c₂ := c₂) (ps := (1 - f₁) ^ (3 * lam)) (pc := pcF f₁) (I := I) e1 e6' hn k wl
  have hK := whole_k x (⌈dep p⌉₊ + 11)
  refine ⟨x, I, (model_three L C f0 f1 ea).ens, fitEndQ (⌈dep p⌉ + 2) (kSteps x (⌈dep p⌉₊ + 11)) (model_three L C f0 f1 ea), S.keep, ?_, turn_endQ k S.turn, last_endQ k S.last, S.begins, ?_, close_endQ S.close, osc_endQ S.osc, shut_endQ S.shut,
    s, s1, s2, s3, s4, _, startQ hK s1 s2 (start_cell k rfl (by omega) (by have := Int.ceil_pos.2 n0; omega) (by change 3 * dep p ≤ _; push_cast; linarith [Int.le_ceil (dep p)]) s s1 s2), S.start⟩
  · exact runs_endQ _ hK (fun s t a b => by rw [regP_zero a, regP_zero b]) (fun s l T N a b So t ht lo => ⟨S.six s l T N a b So t ht lo, fun i hi => (regP_unit (ht i hi).2.1).le⟩) S.quiet
  · exact fail_endQ (fail_end k (show (w : ℝ) + 6 ≤ lam + 14 * ℓ.eta + 16 by linarith) a8 n6 hΩ)

/-- **THE FINAL THEOREM, line A** -/
theorem plain_half_Q {P : Type*} {dep : P → ℝ} {val : P → Set ℝ} {h a₀ : ℝ} (h0 : 0 ≤ h) (ha : 0 < a₀) (lo : ∀ p, ∀ a ∈ val p, a₀ ≤ a) (small : ∀ p, ∀ a ∈ val p, ∀ b ∈ val p, |a - b| ≤ h)
    (tA : KagomeFront.BeginningsK) (cert : Certificate) (ears : Ears) (A : LeftQ Gen.lA dep val h) : LogRatios dep val :=
  have e6 : Gen.lA.eta ≤ 1000000 := by rw [numerals.2.2.1]; norm_num
  ratios_of_fills Gen.fulllA Gen.upperlA aboveA numA h0 ha lo small (Gen.beginningsK_lA.2 tA) (fills_of_E Gen.fulllA Gen.upperlA aboveA numA e6 (Gen.beginningsK_lA.2 tA) (leftE_of_Q Gen.fulllA Gen.upperlA aboveA e6 cert ears A))

/-! ## Can the fields hold at once? -/

/-- the numbers and the place `e_0` of a model, with the ratio constantly 1 -/
def Model.one (m : Model) : Model where
  e₀ := m.e₀
  R := fun _ => {1}
  Num := m.Num
  num := m.num
  split := fun _ _ f _ _ y hy => ⟨1, rfl, 1, rfl, by rw [show y = 1 from hy]; ring⟩

theorem const_osc (m : Model) (u : Cell) {h : ℝ} (h0 : 0 ≤ h) : m.one.ens.Osc u h := fun a ha b hb => by
  rw [show a = 1 from ha, show b = 1 from hb]; simpa using h0

/-- **with the constant ratio all fields hold as soon as the geometric ones do** (they are the same statements as for the true ratio: `six`, `quiet`, `turn`, `last` do not mention it) -/
theorem needsQ_one {ℓ : Gen.Line} {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} {c : Params} {lam : ℕ} {x : ℕ → ℤ} {w : ℤ} {I : Inv} {m : Model} {v : Set ℝ} {h : ℝ} (H : NeedsQ ℓ Q c lam x w I m v h)
    (b : BeginR c (14 * (ℓ.eta : ℝ)) (wideL lam) (lawL ℓ c lam x w I) m.one.ens (fitEndQ (radF c) (kSteps x (rowsF c)) m.one)) (e : CloseR c (14 * (ℓ.eta : ℝ)) (wideL lam) (lawL ℓ c lam x w I) m.one.ens (fitK (regP (radF c) x) (kSteps x (rowsF c)) m.one)) :
    NeedsQ ℓ Q c lam x w I m.one {1} 0 :=
  ⟨H.keep, fun s l T N a b So t ht lo => by obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := H.six s l T N a b So t ht lo; exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, H.quiet, H.turn, H.last, b, e, fun u _ => const_osc m u le_rfl, fun u _ _ _ => const_osc m u le_rfl, subset_rfl⟩

end KagomeFront

#print axioms KagomeFront.leftE_of_Q
#print axioms KagomeFront.plain_half_Q
#print axioms KagomeFront.needsQ_one
