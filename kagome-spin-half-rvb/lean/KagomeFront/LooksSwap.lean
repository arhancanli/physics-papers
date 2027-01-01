/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.AssembledF
import KagomeFront.NumField

/-! # The numbers of the table for THE fitting states, line A

`num_end`: `num_losses` (`LooksW`, `Coarse`) for states with `FitsInZ`: the windows depend on the cut steps only.  `UnitWin`: what a unit in the phases 0 to 5 still needs, statements on boards and on the cells that are lost; **`six_A`**: the field `six` of `NeedsF` from it,
the numbers proved.  **`plain_half_A`**: the final theorem for line A alone (the numbers of `Certificate` are those of line A; the lists of the lines B and C contain 438, 440 and 111, which are no numbers of `seven`, so with `model_three` the field `six` cannot be expected there). -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

/-- only the windows count -/
noncomputable def windowModel : Model where
  e₀ := ((0, 0), 1)
  R := fun _ => {1}
  Num := fun z w f => ∃ k, LooksW k z w ∧ f = seven k
  num := by rintro z w f ⟨k, -, rfl⟩; exact ⟨(seven_pos k).1.le, (seven_pos k).2.le⟩
  split := fun _ _ f _ _ y hy => ⟨1, rfl, 1, rfl, by rw [show y = 1 from hy]; ring⟩

/-- **the numbers of the table for states whose lost cells touch `K'` from behind** -/
theorem num_end {m : Model} (hm : ∀ z w k, LooksW k z w → m.Num z w (seven k)) {Ω₀ : Set (ℤ × ℤ)} {K₀ : Set Win.Step} {B : Board} {u : Cell} (F : FitsInZ Ω₀ K₀ B u) (hF : B.Fine) (co : u.Coarse) (hK : WholeK K₀) (inK : ∀ s ∈ K₀, s ∈ u.M) {K : ℕ}
    (o2 : 3 < (losses K).length → B.o + 1 < B.n) (W : UnitAway Ω₀ K₀ B (losses K).length) (e1 : ∀ e, e < 6 → ∀ s ∈ fine (B.Γ.p (B.o + 1)) e, s ∉ K₀)
    (e2 : 3 < (losses K).length → ∀ e, e < 6 → ∀ s ∈ fine (B.Γ.fin B.o) e, s ∉ K₀) (kd : K < 2 ↔ B.Γ.D B.o ≠ B.Γ.D (B.o - 1)) :
    ∀ i (h : i < (losses K).length), m.Num (u.cuts (B.steps i)) (B.stepAt i) (((losses K)[i] : ℕ) / 10000) := fun i h => by
  obtain ⟨k, l, e⟩ := num_losses (m := windowModel) (fun _ _ k l => ⟨k, l, rfl⟩) F.strip hF co hK inK o2 W e1 e2 kd i h
  rw [cuts_strip] at l
  rw [e]; exact hm _ _ k l

/-- **what a unit still needs** (`Z`: the fitting states) -/
structure UnitWin (R : ℤ) (K₀ : Set Win.Step) (e₀ : Win.Step) (Z : Set Cell) (A : Past) (B : Board) (K : ℕ) (Rs : Fin 7 → Board) : Prop where
  opn : ∀ u ∈ Z, ∀ i, i < (losses K).length → Win.stp (B.stepAt i).1 (B.stepAt i).2 ∉ (u.cuts (B.steps i)).M
  away : ∀ u ∈ Z, ∀ i, i < (losses K).length → FarFrom e₀ ((u.cuts (B.steps i)).win (B.stepAt i))
  keep : ∀ u ∈ Z, ∀ i, i < (losses K).length → ∀ q ∈ K₀, (u.cuts (B.steps i)).Kept (B.stepAt i) q
  arm : ∀ u ∈ Z, ∀ i, i < (losses K).length → ∀ q ∈ armSteps A.p A.e, (u.cuts (B.steps i)).Kept (B.stepAt i) q
  loss : ∀ i : Fin 7, (i : ℕ) < (losses K).length → Geo B (Rs i) i
  off : ∀ i : Fin 7, (i : ℕ) < (losses K).length → (Rs i).Off K₀
  isFine : B.Fine
  win : UnitAway (ball R) K₀ B (losses K).length
  next : ∀ e, e < 6 → ∀ s ∈ fine (B.Γ.p (B.o + 1)) e, s ∉ K₀
  fin : 3 < (losses K).length → ∀ e, e < 6 → ∀ s ∈ fine (B.Γ.fin B.o) e, s ∉ K₀
  corner : K < 2 ↔ B.Γ.D B.o ≠ B.Γ.D (B.o - 1)

/-- **the field `six` of `NeedsF` for line A**, the numbers proved from the windows -/
theorem six_A {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} {c : Params} {lam : ℕ} {x : ℕ → ℤ} {w : ℤ} {I : Inv} {m : Model} (hm : ∀ z w k, LooksW k z w → m.Num z w (seven k))
    (H : ∀ (s : WalkF Gen.lA c lam x w I) (l : List ℕ) (T N : ℕ), s.ph ≤ 5 → ¬ s.start → s.B.Sound l T N → ∀ t : Fin 7 → WalkF Gen.lA c lam x w I, (∀ i : Fin 7, ((i : ℕ) < (Gen.losses Gen.lA (unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → TrT Gen.lA Q s l N i (t i)) → ¬ s.Low →
      UnitWin (radF c) (kSteps x (rowsF c)) m.e₀ (fitEnd (reg (radF c)) (kSteps x (rowsF c)) m s) s.mark.past s.B (unitK ⟨true, l, 0⟩ N) fun i => (t i).B) :
    ∀ (s : WalkF Gen.lA c lam x w I) (l : List ℕ) (T N : ℕ), s.ph ≤ 5 → ¬ s.start → s.B.Sound l T N → ∀ t : Fin 7 → WalkF Gen.lA c lam x w I, (∀ i : Fin 7, ((i : ℕ) < (Gen.losses Gen.lA (unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → TrT Gen.lA Q s l N i (t i)) → ¬ s.Low →
      UnitSix (ball (radF c)) (kSteps x (rowsF c)) m (fitEnd (reg (radF c)) (kSteps x (rowsF c)) m s) s.mark.past s.B ((Gen.losses Gen.lA (unitK ⟨true, l, 0⟩ N)).map fun f : ℕ => (f : ℝ) / 10000) fun i => (t i).B := by
  intro s l T N p st S t ht lo
  have U := H s l T N p st S t ht lo
  obtain ⟨-, -, -, k⟩ := ht 6 (Or.inr rfl)
  obtain ⟨j, hj, D, -⟩ := k rfl
  have len := losses_len Gen.lA (unitK ⟨true, l, 0⟩ N)
  have hR : c.n + 2 ≤ ((radF c : ℤ) : ℝ) := by push_cast; linarith [Int.le_ceil c.n]
  rw [Gen.losses_lA] at D len ⊢
  generalize unitK ⟨true, l, 0⟩ N = K at U D len ⊢
  have two : 3 < (losses K).length → s.B.o + 1 < s.B.n := fun h3 => by rcases D with ⟨a, -⟩ | ⟨-, a, -⟩ | ⟨-, a, -⟩ <;> omega
  have e : ((losses K).map fun f : ℕ => (f : ℝ) / 10000).length = (losses K).length := List.length_map _
  refine ⟨by rw [e]; omega, by rw [e]; exact two, fun i _ => room_ball ((s.legal.1.2.2.1 st (by omega)).2 s.B.o s.B.a_le le_rfl) hR i, by rw [e]; exact U.opn, by rw [e]; exact U.away, by rw [e]; exact U.keep, fun u hu i hi => ?_, by rw [e]; exact U.loss, by rw [e]; exact U.off, by rw [e]; exact U.arm⟩
  have g := end_K lo hu
  have F := g.1
  rw [reg_ball (by omega)] at F
  rw [List.getElem_map]
  exact num_end hm F U.isFine g.2.2.2.1 (whole_k _ _) g.2.1.2 two U.win U.next U.fin U.corner i (by rwa [e] at hi)

/-- **THE FINAL THEOREM, line A alone** -/
theorem plain_half_A {P : Type*} {dep : P → ℝ} {val : P → Set ℝ} {h a₀ : ℝ} (h0 : 0 ≤ h) (ha : 0 < a₀) (lo : ∀ p, ∀ a ∈ val p, a₀ ≤ a) (small : ∀ p, ∀ a ∈ val p, ∀ b ∈ val p, |a - b| ≤ h)
    (tA : KagomeFront.BeginningsK) (cert : Certificate) (ears : Ears) (A : LeftF Gen.lA dep val h) : LogRatios dep val :=
  have e6 : Gen.lA.eta ≤ 1000000 := by rw [numerals.2.2.1]; norm_num
  ratios_of_fills Gen.fulllA Gen.upperlA aboveA numA h0 ha lo small (Gen.beginningsK_lA.2 tA) (fills_of_E Gen.fulllA Gen.upperlA aboveA numA e6 (Gen.beginningsK_lA.2 tA) (leftE_of_F Gen.fulllA Gen.upperlA aboveA e6 cert ears A))

end KagomeFront

#print axioms KagomeFront.six_A
#print axioms KagomeFront.plain_half_A
