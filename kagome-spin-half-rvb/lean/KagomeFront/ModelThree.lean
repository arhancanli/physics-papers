/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.FrontUnit

/-! # The model with the right window condition; the unit that meets `K'` is a run with the number `f₁`; one concrete state

`LocalWin`: Lemma 3.1 for `LooksW`, `LooksWideW` (paper only; no numbers); it implies the two older hypotheses.  `model_three`: Lemma 5.1 from it.  `run_wide`: the tries of a unit are a run with the number `f₁`.
`FitsIn.add_step`: a fitting state stays fitting when a step inside a coarse triangle is cut too, so `FitsIn` alone does not fix the windows: `Coarse` is needed, and it is kept.  `exK`: the chain one edge before `K'`; all premises of `front_wide` hold. -/

namespace KagomeFront

open Win

open Classical in
/-- Lemma 3.1 with translations, rotations and mirror images (paper only; no numbers) -/
def LocalWin (e₀ : Win.Step) (R : Cell → Set ℝ) : Prop := (∀ z w k, z.Free e₀ w → LooksW k z w →
    ∃ X, IsWin k X ∧ Local R z w (form X (std k false (0, 0) 0) (std k false (0, 0) 0)) (form X (std k false (0, 0) 0) (Win.stp (0, 0) 0 :: std k false (0, 0) 0))) ∧
  ∀ z w A B j, z.Free e₀ w → LooksWideW A B j z w →
    ∃ X, IsWide A B j X ∧ Local R z w (form X (wide A B j (0, 0) 0) (wide A B j (0, 0) 0)) (form X (wide A B j (0, 0) 0) (Win.stp (0, 0) 0 :: wide A B j (0, 0) 0))

theorem LocalWin.old {e₀ : Win.Step} {R : Cell → Set ℝ} (h : LocalWin e₀ R) : LocalModel e₀ R ∧ LocalWide e₀ R :=
  ⟨fun z w k F l => h.1 z w k F l.toW, fun z w A B j F l => h.2 z w A B j F l.toW⟩

/-- **Lemma 5.1**: the number of the table, or `f₁`; with the condition that real states satisfy -/
noncomputable def model_three {e₀ : Win.Step} {R : Cell → Set ℝ} (L : LocalWin e₀ R) (C : Certificate) {f₁ : ℝ} (h0 : 0 < f₁) (h1 : f₁ < 1) (E : EarsAt f₁) : Model where
  e₀ := e₀
  R := R
  Num z w f := (∃ k, LooksW k z w ∧ f = seven k) ∨ ((∃ A B j, LooksWideW A B j z w) ∧ f = f₁)
  num z w f h := by
    rcases h with ⟨k, -, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨(seven_pos k).1.le, (seven_pos k).2.le⟩
    · exact ⟨h0.le, h1.le⟩
  split z w f F h x hx := by
    classical
    rcases h with ⟨k, l, rfl⟩ | ⟨⟨A, B, j, l⟩, rfl⟩
    · obtain ⟨X, i, loc⟩ := L.1 z w k F l
      obtain ⟨φ, ψ, a, b, e, g1, g2⟩ := loc x hx
      obtain ⟨w0, σ, s1, s2, s3⟩ := step_split (C k l.1 X i) (seven_pos k).1 (seven_pos k).2 φ ψ a b
      exact ⟨_, g1 w0, _, g2 σ s1 s2, e.trans s3⟩
    · obtain ⟨X, i, loc⟩ := L.2 z w A B j F l
      obtain ⟨φ, ψ, a, b, e, g1, g2⟩ := loc x hx
      obtain ⟨w0, σ, s1, s2, s3⟩ := step_split (E A B j l.1 X i) h0 h1 φ ψ a b
      exact ⟨_, g1 w0, _, g2 σ s1 s2, e.trans s3⟩

/-- **The unit as a run with the number `f₁`** -/
theorem run_wide {m : Model} {f₁ : ℝ} (hm : ∀ z w A C j, LooksWideW A C j z w → m.Num z w f₁) {z : Cell} {B : Board} {n : ℕ} (free : ∀ i, i < n → (z.cuts (B.steps i)).Free m.e₀ (B.stepAt i))
    (win : ∀ i, i < n → ∃ A C j, LooksWideW A C j (z.cuts (B.steps i)) (B.stepAt i)) : m.ens.Run z (B.steps n) (List.replicate n f₁) (z.losts (B.steps n)) (z.cuts (B.steps n)) := by
  refine m.run (B.steps n) (List.replicate n f₁) z (by simp [Board.steps]) fun i h h' => ?_
  have hi : i < n := by simpa using h'
  have t : (B.steps n).take i = B.steps i := by unfold Board.steps; rw [← List.map_take, List.take_range, min_eq_left hi.le]
  have g : (B.steps n)[i] = B.stepAt i := by simp [Board.steps]
  have r : (List.replicate n f₁)[i] = f₁ := by simp
  rw [t, g, r]
  obtain ⟨A, C, j, l⟩ := win i hi
  exact ⟨free i hi, hm _ _ A C j l⟩

/-! ## `Coarse` is kept, and it is not a consequence of `FitsIn` -/

theorem Cell.Coarse.lose {z : Cell} (h : z.Coarse) (w : Try) : (z.lose w).Coarse := fun s hs => h s hs.1

theorem Cell.Coarse.cuts {z : Cell} (h : z.Coarse) (B : Board) (i : ℕ) : (z.cuts (B.steps i)).Coarse := fun s hs => by
  rcases (Cell.mem_cuts _ _).1 hs with a | ⟨w, hw, rfl⟩
  · exact h s a
  · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨_, _, dir6_lt (B.Γ.D B.o), fine_iff.2 ⟨r % 3, Nat.mod_lt _ (by norm_num), rfl⟩⟩

theorem FitsIn.add_step {Ω : Set (ℤ × ℤ)} {K₀ : Set Win.Step} {B : Board} {z : Cell} (F : FitsIn Ω K₀ B z) {s₀ : Win.Step} (h : ∀ X e, e < 6 → s₀ ∉ fine X e) : FitsIn Ω K₀ B ⟨z.U, insert s₀ z.M⟩ := by
  have up : ∀ X d, z.Open X d → (⟨z.U, insert s₀ z.M⟩ : Cell).Open X d := fun X d q t ht => (q t ht).mono rfl fun s hs => hs.imp Or.inr id
  refine ⟨fun s hs => Or.inr (F.chain s hs), fun X d d6 a b s hf hs => ?_, fun a b e => (F.whole a b e).imp (fun q s hs => Or.inr (q s hs)) fun q s hs m => ?_, fun X d p a b => up X d (F.clear X d p a b), fun X d d6 a b o => F.right X d d6 a b fun q => o (up X d q)⟩
  · rcases hs with rfl | hs
    · exact absurd hf (h X d d6)
    · exact F.only X d d6 a b s hf hs
  · rcases m with rfl | m
    · exact h _ _ (dir6_lt _) hs
    · exact q s hs m

/-! ## One concrete state -/

/-- a straight chain of four edges in the row `-2`; its front `(0, -2)` is one edge before `K'` -/
def exK : Board := Board.straight (-4, -2) 1 5 20 le_rfl (by norm_num) (by norm_num)
def xK (j : ℕ) : ℤ := ((j / 2 : ℕ) : ℤ)
def exZ : Cell := ⟨∅, exK.chainCut ∪ kSteps xK 10⟩

theorem kline_xK : KLine xK 1 := ⟨rfl, fun j => by unfold xK; omega, fun j => by unfold xK; omega⟩

theorem exK_p (i : ℕ) : exK.Γ.p i = (-4 + (i : ℤ) - 1, -2) := by
  change ((-4 : ℤ) + (i : ℤ) - ((1 : ℕ) : ℤ), (-2 : ℤ)) = _; norm_num

theorem exK_adv (i : ℕ) : advance exK.g (exK.Γ.p i) = -4 + (i : ℤ) - 1 := by
  rw [exK_p]; change advance 0 _ = _; simp [advance, adv]

theorem exK_fine : exK.Fine where
  a_lt := by change 1 < 5; norm_num
  deep i h _ := by have h : 1 ≤ i := h; rw [exK_adv, exK_adv]; push_cast; omega
  far i h := by have h : i < 5 := h; rw [exK_adv, exK_adv]; change _ ≤ -4 + ((20 : ℕ) : ℤ) - 1; push_cast; omega
  turns _ _ _ := Or.inl rfl
  two _ _ _ h := by change (0 : ℤ) = 0 - 1 at h; omega
  ends_ _ _ _ h := absurd rfl h
  ends_ne _ _ _ _ _ h := absurd rfl h

theorem open_empty {M : Set Win.Step} (X : ℤ × ℤ) (d : ℕ) : (⟨∅, M⟩ : Cell).Open X d := fun _ _ => ⟨fun _ _ h => h.elim, fun _ _ _ h => h.elim⟩

theorem exZ_fits : FitsIn Set.univ (kSteps xK 10) exK exZ where
  chain s h := Or.inl h
  only X d _ _ _ s _ h := h.elim Or.inl fun q => Or.inr (Or.inl q)
  whole _ _ h := by change (0 : ℤ) = 0 + 2 at h; omega
  clear X d _ _ _ := open_empty X d
  right X d _ _ _ h := absurd (open_empty X d) h

theorem exZ_coarse : exZ.Coarse := by
  rintro s (⟨k, -, -, h | ⟨-, h⟩⟩ | h)
  · exact ⟨_, _, dir6_lt _, h⟩
  · exact ⟨_, _, dir6_lt _, h⟩
  · exact (whole_k xK 10).1 s h

theorem exK_away : UnitAway Set.univ (kSteps xK 10) exK 3 where
  front := ⟨trivial, fun _ _ => trivial⟩
  next _ _ := trivial
  far h := absurd h (by norm_num)
  off e e6 s h := by
    rintro ⟨j, d, -, d6, e1, h'⟩
    have p5 : exK.Γ.p exK.o = (0, -2) := by change exK.Γ.p 5 = _; rw [exK_p]; norm_num
    rw [p5] at h
    rcases fine_ends e6 d6 h h' with ⟨a, -⟩ | ⟨a, -⟩
    · have a1 := congrArg Prod.fst a; have a2 := congrArg Prod.snd a
      simp only [kn, xK] at a1 a2; push_cast at a2; omega
    · rw [e1] at a
      have a1 := congrArg Prod.fst a; have a2 := congrArg Prod.snd a
      simp only [kn, xK] at a1 a2; omega
  off' h := absurd h (by norm_num)
  left h := by change (0 : ℤ) = 0 + 1 at h; omega
  tip h := absurd h (by norm_num)

/-- **the premises of `front_wide` hold for a state whose next edge ends on `K'`** -/
theorem exK_wide : ∀ i, i < 3 → ∃ A C j, LooksWideW A C j (exZ.cuts (exK.steps i)) (exK.stepAt i) :=
  front_wide exZ_fits exK_fine exZ_coarse (whole_k xK 10) (fun _ h => Or.inr h) (by norm_num) (fun h => absurd h (by norm_num)) exK_away

/-- its next node is the node number 2 of `K'` -/
theorem exK_ends : exK.Γ.p (exK.o + 1) = kn xK 2 := by change exK.Γ.p 6 = _; rw [exK_p]; simp [kn, xK]

end KagomeFront

#print axioms KagomeFront.model_three
#print axioms KagomeFront.run_wide
#print axioms KagomeFront.exK_wide
#print axioms KagomeFront.FitsIn.add_step
