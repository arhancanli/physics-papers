/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.FitC

/-! # The fitting states that hold the core

  **`fitW`**: the states of the model that fit a state of the walk, with `CoreHeld` where `Held` stood; `Held` does not occur any more (`fitW_iff`: it follows), nor does the model.  `NumC`: the numbers of the tries, a try counts only if its window does not meet the core.
`Cored`: what is used of a model (`model_core` has it, `cored_core`; the constant ratio has it, `cored_one`, so nothing is asked emptily).  **`UnitW`**: `UnitSix` without `away` (it follows, `far_of_off`).
`runs_W`, `turn_W`, `last_W`, `begin_W`, `fail_W`, `close_W`: the results for `fitEndQ` carried over.  They rest on one remark: a state that does not hold the core has no ratio (`osc_out`), and a run keeps the core (`run_core`). -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

/-- **the numbers of the tries** -/
def NumC (f₁ : ℝ) (z : Cell) (w : Try) (f : ℝ) : Prop := OffCore (z.win w) ∧ ((∃ k, LooksW k z w ∧ f = seven k) ∨ ((∃ A B j, LooksWideW A B j z w) ∧ f = f₁))

/-- what is used of a model of the ratio -/
structure Cored (K₀ : Set Win.Step) (f₁ : ℝ) (m : Model) : Prop where
  e0 : m.e₀ = ((0, 0), 1)
  num : ∀ z w f, m.Num z w f ↔ NumC f₁ z w f
  held : ∀ z, ∀ a ∈ m.R z, z.CoreHeld K₀

theorem cored_core {K₀ : Set Win.Step} {R : Cell → Set ℝ} (L : LocalWinC K₀ R) (C : Certificate) {f₁ : ℝ} (h0 : 0 < f₁) (h1 : f₁ < 1) (E : EarsAt f₁) : Cored K₀ f₁ (model_core L C h0 h1 E) := ⟨rfl, fun _ _ _ => Iff.rfl, fun _ _ h => h.2⟩

/-- the constant ratio on the cells that hold the core -/
def coreOne (K₀ : Set Win.Step) {f₁ : ℝ} (h0 : 0 ≤ f₁) (h1 : f₁ ≤ 1) : Model where
  e₀ := ((0, 0), 1)
  R z := {a | a = 1 ∧ z.CoreHeld K₀}
  Num := NumC f₁
  num z w f h := by
    rcases h with ⟨-, ⟨k, -, rfl⟩ | ⟨-, rfl⟩⟩
    · exact ⟨(seven_pos k).1.le, (seven_pos k).2.le⟩
    · exact ⟨h0, h1⟩
  split z w f _ h y hy := ⟨1, ⟨rfl, hy.2.cut h.1⟩, 1, ⟨rfl, hy.2.lose h.1⟩, by rw [show y = 1 from hy.1]; ring⟩

theorem cored_one {K₀ : Set Win.Step} {f₁ : ℝ} (h0 : 0 ≤ f₁) (h1 : f₁ ≤ 1) : Cored K₀ f₁ (coreOne K₀ h0 h1) := ⟨rfl, fun _ _ _ => Iff.rfl, fun _ _ h => h.2⟩

theorem core_ends : ∀ i ∈ ([-2, -1, 0, 1, 2] : List ℤ), ∀ j ∈ ([-2, -1, 0, 1, 2] : List ℤ), ∀ u : Bool, ∀ s ∈ sides ((i, j), u), ∀ v ∈ stepEnds s, v ∈ stepEnds ((0, 0), 1) → ((i, j), u) ∈ core := by decide

/-- **a window that does not meet the core is far from `e_0`**: the core contains every triangle with a corner at an end of `e_0` -/
theorem far_of_off {X : Set Tri} (o : OffCore X) : FarFrom ((0, 0), 1) X := by
  rintro s ⟨v, v1, v2⟩ T hs hT
  refine o T ?_ hT
  obtain ⟨⟨a, b⟩, u⟩ := T
  have q : v = (0, 0) ∨ v = (0, 1) := by simpa [stepEnds, go, Win.U] using v2
  have box : (-2 ≤ a ∧ a ≤ 2) ∧ -2 ≤ b ∧ b ≤ 2 := by
    cases u <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hs <;> rcases hs with rfl | rfl | rfl <;> simp only [stepEnds, go, Win.U, List.mem_cons, List.not_mem_nil, or_false] at v1 <;>
      rcases v1 with v1 | v1 <;> rw [v1] at q <;> rcases q with q | q <;> have e1 := congrArg Prod.fst q <;> have e2 := congrArg Prod.snd q <;> dsimp only at e1 e2 <;> omega
  exact core_ends a (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) b (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) u s hs v v1 v2

/-- **one unit of the walk against the fitting states** `Z`: `UnitSix` with the numbers `NumC` and without `away` -/
structure UnitW (Ω₀ : Set (ℤ × ℤ)) (K₀ : Set Win.Step) (f₁ : ℝ) (Z : Set Cell) (A : Past) (B : Board) (fs : List ℝ) (Rs : Fin 7 → Board) : Prop where
  six : fs.length ≤ 6
  two : 3 < fs.length → B.o + 1 < B.n
  room : ∀ i, i < fs.length → B.beg i ∈ Ω₀ ∧ B.beg i + U (dir6 (B.Γ.D B.o)) ∈ Ω₀
  opn : ∀ u ∈ Z, ∀ i, i < fs.length → Win.stp (B.stepAt i).1 (B.stepAt i).2 ∉ (u.cuts (B.steps i)).M
  keep : ∀ u ∈ Z, ∀ i, i < fs.length → ∀ q ∈ K₀, (u.cuts (B.steps i)).Kept (B.stepAt i) q
  num : ∀ u ∈ Z, ∀ i (h : i < fs.length), NumC f₁ (u.cuts (B.steps i)) (B.stepAt i) fs[i]
  loss : ∀ i : Fin 7, (i : ℕ) < fs.length → Geo B (Rs i) i
  off : ∀ i : Fin 7, (i : ℕ) < fs.length → (Rs i).Off K₀
  arm : ∀ u ∈ Z, ∀ i, i < fs.length → ∀ q ∈ armSteps A.p A.e, (u.cuts (B.steps i)).Kept (B.stepAt i) q

section
variable {Ω₀ : Set (ℤ × ℤ)} {K₀ : Set Win.Step} {f₁ : ℝ} {m : Model} {Z Z' : Set Cell} {A : Past} {B : Board} {fs : List ℝ} {Rs : Fin 7 → Board}

theorem UnitW.toSix (M : Cored K₀ f₁ m) (S : UnitW Ω₀ K₀ f₁ Z A B fs Rs) : UnitSix Ω₀ K₀ m Z A B fs Rs where
  six := S.six
  two := S.two
  room := S.room
  opn := S.opn
  away u hu i hi := by rw [M.e0]; exact far_of_off (S.num u hu i hi).1
  keep := S.keep
  num u hu i h := (M.num _ _ _).2 (S.num u hu i h)
  loss := S.loss
  off := S.off
  arm := S.arm

/-- what was proved for `UnitSix` and a larger set of states counts -/
theorem UnitW.of (M : Cored K₀ f₁ m) (S : UnitSix Ω₀ K₀ m Z' A B fs Rs) (h : Z ⊆ Z') : UnitW Ω₀ K₀ f₁ Z A B fs Rs where
  six := S.six
  two := S.two
  room := S.room
  opn u hu := S.opn u (h hu)
  keep u hu := S.keep u (h hu)
  num u hu i hi := (M.num _ _ _).1 (S.num u (h hu) i hi)
  loss := S.loss
  off := S.off
  arm u hu := S.arm u (h hu)

/-- **a run keeps the core** -/
theorem run_core (M : Cored K₀ f₁ m) : ∀ (ws : List Try) (u : Cell) (fs : List ℝ) (ls : List Cell) (v : Cell), m.ens.Run u ws fs ls v → u.CoreHeld K₀ → (∀ l ∈ ls, l.CoreHeld K₀) ∧ v.CoreHeld K₀
  | [], u, [], ls, v, h, c => by
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ q => absurd q List.not_mem_nil, c⟩
  | w :: ws, u, f :: fs, ls, v, h, c => by
    obtain ⟨⟨-, nu⟩, ls', rfl, r⟩ := h
    have o := ((M.num _ _ _).1 nu).1
    obtain ⟨a, b⟩ := run_core M ws _ fs ls' v r (c.cut o)
    refine ⟨fun l q => ?_, b⟩
    rcases List.mem_cons.1 q with e | e
    · rw [e]; exact c.lose o
    · exact a l e
  | [], _, _ :: _, _, _, h, _ => h.elim
  | _ :: _, _, [], _, _, h, _ => h.elim

/-- a state that does not hold the core has no ratio -/
theorem osc_out (M : Cored K₀ f₁ m) {u : Cell} (h : ¬ u.CoreHeld K₀) (d : ℝ) : m.ens.Osc u d := fun a ha => absurd (M.held u a ha) h
end

/-- `K'` comes to `(0,0)` with the last step of one of the two possible coarse edges -/
def LegK (K₀ : Set Win.Step) : Prop := ((0, -1), 1) ∈ K₀ ∨ ((1, -1), 2) ∈ K₀

theorem leg_k {x : ℕ → ℤ} {w : ℤ} (k : KLine x w) {N : ℕ} (N1 : 1 ≤ N) : LegK (kSteps x N) := by
  have z := k.zero
  rcases k.step 0 with h | h <;> rw [Nat.zero_add, z] at h
  · refine Or.inl ⟨0, 1, N1, by norm_num, ?_, ?_⟩
    · simp [kn, h, z, U]
    · simp [kn, h, fine, Win.stp, org, go, U]
  · refine Or.inr ⟨0, 2, N1, by norm_num, ?_, ?_⟩
    · simp [kn, h, z, U]
    · simp [kn, h, fine, Win.stp, org, go, U]

section
variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {w W : ℤ} {I : Inv} {m : Model} {K₀ : Set Win.Step} {ℓ : Pic.Gen.Line} {R : ℤ} {f₁ : ℝ} {s t : State c K Kf (lawI c K Kf Λ x W I)} {u : Cell}

/-- **THE fitting states**: the core is held, `K'` is cut, all lost cells are whole, what the walk has not reached is clean; and, but for a start that lies too low, the state fits the board in the region of the phase, the memory is cut, every lost cell
has a recorded point, and in phase 0 everything lies below the next start -/
def fitW (R : ℤ) (K₀ : Set Win.Step) (s : State c K Kf (lawI c K Kf Λ x W I)) : Set Cell :=
  {u | u.CoreHeld K₀ ∧ (∀ q ∈ K₀, q ∈ u.M) ∧ u.Coarse ∧ Quiet (quietN R x s.ph) K₀ u ∧
    (s.Low ∨ FitsInZ (regP R x s) K₀ s.B u ∧ (s.ph = 7 → Cell.Closed ((0, 0), 1) u) ∧ (¬ s.start → ArmIn u.M s.mark.past.p s.mark.past.e) ∧ Moored u s.mark.lost (3 * c.n) ∧ High (regP R x s) K₀ s u)}

/-- **`Held` is not needed**: the states of `fitEndQ` that hold the core -/
theorem fitW_iff (g : LegK K₀) (e0 : m.e₀ = ((0, 0), 1)) : u ∈ fitW R K₀ s ↔ u ∈ fitEndQ R K₀ m s ∧ u.CoreHeld K₀ := by
  constructor
  · rintro ⟨ch, k, co, q, h⟩
    have hd : Cell.Held m.e₀ u := by rw [e0]; exact ch.held g
    refine ⟨⟨?_, q⟩, ch⟩
    rcases h with lo | ⟨F, cl, ar, mo, hi⟩
    · exact Or.inr ⟨lo, ⟨hd, k⟩, co⟩
    · exact Or.inl ⟨⟨F, ⟨hd, k⟩, fun p => by rw [e0]; exact cl p, co, ar, mo⟩, hi⟩
  · rintro ⟨⟨h, q⟩, ch⟩
    rcases h with ⟨⟨F, ⟨-, k⟩, cl, co, ar, mo⟩, hi⟩ | ⟨lo, ⟨-, k⟩, co⟩
    · exact ⟨ch, k, co, q, Or.inr ⟨F, fun p => by have := cl p; rwa [e0] at this, ar, mo, hi⟩⟩
    · exact ⟨ch, k, co, q, Or.inl lo⟩

/-- the states of `fitK` that hold the core -/
def fitKC (Ω : State c K Kf (lawI c K Kf Λ x W I) → Set (ℤ × ℤ)) (K₀ : Set Win.Step) (m : Model) (s : State c K Kf (lawI c K Kf Λ x W I)) : Set Cell := {u | u ∈ fitK Ω K₀ m s ∧ u.CoreHeld K₀}

theorem fitW_late (g : LegK K₀) (e0 : m.e₀ = ((0, 0), 1)) (p : 5 ≤ s.ph) : fitW R K₀ s = fitKC (regP R x) K₀ m s := Set.ext fun u => by
  rw [fitW_iff g e0, endQ_eq (by omega), quiet_late p]; rfl

/-- **`RunsU` for THE fitting states** -/
theorem runs_W (R : ℤ) {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} (hK : WholeK K₀) (g : LegK K₀) (M : Cored K₀ f₁ m)
    (H : ∀ (s : State c K Kf (lawI c K Kf Λ x W I)) (l : List ℕ) (T N : ℕ), s.ph ≤ 5 → ¬ s.start → s.B.Sound l T N → ∀ t : Fin 7 → State c K Kf (lawI c K Kf Λ x W I),
      (∀ i : Fin 7, ((i : ℕ) < (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → TrT ℓ Q s l N i (t i)) → ¬ s.Low →
        UnitW (regP R x s) K₀ f₁ (fitW R K₀ s) s.mark.past s.B ((Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).map fun f : ℕ => (f : ℝ) / 10000) (fun i => (t i).B))
    (Hq : ∀ (s : State c K Kf (lawI c K Kf Λ x W I)) (l : List ℕ) (T N : ℕ), s.ph ≤ 5 → ¬ s.start → s.B.Sound l T N → ∀ t : Fin 7 → State c K Kf (lawI c K Kf Λ x W I),
      (∀ i : Fin 7, ((i : ℕ) < (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → TrT ℓ Q s l N i (t i)) → ¬ s.Low → ∀ u ∈ fitW R K₀ s, KeepsQuiet (quietN R x s.ph) K₀ s.B (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).length u) :
    RunsU c K Kf (lawI c K Kf Λ x W I) m.ens (fitW R K₀) ℓ (TrT ℓ Q) := by
  rintro s l T N p st S t hT lo u huW
  obtain ⟨⟨hu, qu⟩, ch⟩ := (fitW_iff g M.e0).1 huW
  obtain ⟨q1, q2⟩ := Hq s l T N p st S t hT lo u huW
  have hh := end_high lo hu
  have U6 := (H s l T N p st S t hT lo).toSix M
  have small : ∀ i : Fin 7, ((i : ℕ) < (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → regP R x (t i) ⊆ regP R x s := fun i hi => (regP_unit (hT i hi).2.1).le
  have hΩ : ∀ s t : State c K Kf (lawI c K Kf Λ x W I), s.ph = 0 → t.ph = 0 → regP R x s = regP R x t := fun s t a b => by rw [regP_zero a, regP_zero b]
  have L := losses_len ℓ (Pic.unitK ⟨true, l, 0⟩ N)
  have T6 := hT 6 (Or.inr rfl)
  have Ti := fun (i : Fin 7) (hi : (i : ℕ) < (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).length) => hT i (Or.inl hi)
  obtain ⟨r, r1, r2⟩ := core_run (L := s.mark.lost) (n := c.n) hK U6 huW (K_good st (end_K lo hu))
  have e : ((Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).map fun f : ℕ => (f : ℝ) / 10000).length = (Pic.Gen.losses ℓ (Pic.unitK ⟨true, l, 0⟩ N)).length := List.length_map _
  have ph : ∀ i, UnitMove s (t i) → (t i).ph ≠ 7 := fun i M => by have := M.ph; omega
  have rc := run_core M _ _ _ _ _ r ch
  rw [e] at r1 r2
  refine ⟨_, _, _, r, fun i hi => (fitW_iff g M.e0).2 ⟨?_, rc.1 _ (List.getElem_mem _)⟩, (fitW_iff g M.e0).2 ⟨?_, rc.2⟩⟩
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

theorem sub_W (g : LegK K₀) (e0 : m.e₀ = ((0, 0), 1)) (h : fitEndQ R K₀ m s ⊆ fitEndQ R K₀ m t) : fitW R K₀ s ⊆ fitW R K₀ t := fun _ hu => (fitW_iff g e0).2 ⟨h ((fitW_iff g e0).1 hu).1, hu.1⟩

theorem turn_W (g : LegK K₀) (M : Cored K₀ f₁ m) (k : KLine x w) (H : TurnGeo R K₀ c K Kf Λ x W I) : TurnR c K Kf (lawI c K Kf Λ x W I) m.ens (fitW R K₀) := fun C s a1 a2 a3 a4 a5 a6 a7 a8 => by
  obtain ⟨D, q⟩ := turn_endQ (m := m) k H C s a1 a2 a3 a4 a5 a6 a7 a8
  exact ⟨D, fun i => ⟨(q i).1, sub_W g M.e0 (q i).2⟩⟩

theorem last_W (g : LegK K₀) (M : Cored K₀ f₁ m) (k : KLine x w) (H : LastGeo R K₀ c K Kf Λ x W I) : LastR c K Kf (lawI c K Kf Λ x W I) m.ens (fitW R K₀) := fun C s a1 a2 a3 a4 a5 a6 a7 => by
  obtain ⟨D, q⟩ := last_endQ (m := m) k H C s a1 a2 a3 a4 a5 a6 a7
  exact ⟨D, fun i => ⟨(q i).1, sub_W g M.e0 (q i).2⟩⟩

theorem fail_W (g : LegK K₀) (M : Cored K₀ f₁ m) (h : FailR c K Kf (lawI c K Kf Λ x W I) m.ens (fitEndQ R K₀ m)) : FailR c K Kf (lawI c K Kf Λ x W I) m.ens (fitW R K₀) := fun C s fa => by
  obtain ⟨D, q⟩ := h C s fa
  exact ⟨D, fun i => ⟨(q i).1, (q i).2.1, (q i).2.2.1, (q i).2.2.2.1, sub_W g M.e0 (q i).2.2.2.2⟩⟩

theorem real_W (g : LegK K₀) (M : Cored K₀ f₁ m) {D : Coins (State c K Kf (lawI c K Kf Λ x W I)) (Fin 7)} (H : m.ens.RealAt D (fitEndQ R K₀ m) s) : m.ens.RealAt D (fitW R K₀) s := fun d hd u hu =>
  H d (fun i p v hv => by
    by_cases ch : v.CoreHeld K₀
    · exact hd i p v ((fitW_iff g M.e0).2 ⟨hv, ch⟩)
    · exact osc_out M ch _) u ((fitW_iff g M.e0).1 hu).1

/-- what is proved of the beginnings for `fitEndQ` counts for `fitW` -/
theorem begin_W (g : LegK K₀) (M : Cored K₀ f₁ m) (H : BeginR c K Kf (lawI c K Kf Λ x W I) m.ens (fitEndQ R K₀ m)) : BeginR c K Kf (lawI c K Kf Λ x W I) m.ens (fitW R K₀) := fun C s a b => by
  obtain ⟨D, q1, q2, q3⟩ := H C s a b
  exact ⟨D, q1, q2, fun lo => real_W g M (q3 lo)⟩

theorem close_W (g : LegK K₀) (M : Cored K₀ f₁ m) (h : CloseR c K Kf (lawI c K Kf Λ x W I) m.ens (fitKC (regP R x) K₀ m)) : CloseR c K Kf (lawI c K Kf Λ x W I) m.ens (fitW R K₀) := fun C s a1 a2 a3 a4 a5 a6 => by
  obtain ⟨D, u1, u2, u3⟩ := h C s a1 a2 a3 a4 a5 a6
  have ph : ∀ i, 5 ≤ (D.next s i).ph := fun i => by
    rcases u1 with ⟨-, k⟩ | ⟨k, -⟩
    · have := (k i).ph; omega
    · rcases (k i).2 with k | k
      · omega
      · have := k.ph; omega
  exact ⟨D, u1, u2, fun d hd v hv => u3 d (fun i p v hv => hd i p v (by rw [fitW_late g M.e0 (ph i)]; exact hv)) v (by rwa [fitW_late g M.e0 (by omega)] at hv)⟩
end

end KagomeFront

#print axioms KagomeFront.far_of_off
#print axioms KagomeFront.fitW_iff
#print axioms KagomeFront.runs_W
#print axioms KagomeFront.close_W
