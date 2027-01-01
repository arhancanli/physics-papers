/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.ModelThree
import KagomeFront.UnitNeeds

/-! # The field `num` with the right premise

`num` of `UnitNeeds` asked for the number of the table at every fitting state.  With `Looks` it is false at left corners (`not_looks`), and `FitsIn` alone admits foreign cut steps.
**`num_losses`**: for a model whose numbers belong to `LooksW` (`model_three`), at every fitting state whose cut steps lie on coarse edges, the tries of a unit off `K'` have the numbers of the table: 140, 220, 300 on the first edge of a ray at a corner, 434 on all others.
**`corner_needs_W`**: a left corner of 120 degrees with an older ray at 60 degrees: no number fits for `Looks`, the number 4 (`W_0`) fits for `LooksW`.  `exL_num`: all premises of `num_losses` hold together at a concrete state. -/

namespace KagomeFront

open Win
open Pic (losses)

variable {Ω : Set (ℤ × ℤ)} {K₀ : Set Win.Step} {B : Board} {z : Cell}

theorem fine_first (X : ℤ × ℤ) (d : ℕ) : Win.stp (org X d 0) d ∈ fine X d := fine_iff.2 ⟨0, by norm_num, rfl⟩

/-- at a corner an edge beside the one behind is cut (the older line goes on) -/
theorem FitsIn.turn_cut (F : FitsIn Ω K₀ B z) (hF : B.Fine) (c : B.Γ.D B.o ≠ B.Γ.D (B.o - 1)) :
    ∃ a, 1 ≤ a ∧ a < 6 ∧ a ≠ 3 ∧ ∀ s ∈ fine (B.Γ.p B.o) ((dir6 (B.Γ.D B.o) + a) % 6), s ∈ z.M := by
  obtain ⟨k, hk⟩ : ∃ k, B.o = k + 1 := ⟨B.o - 1, by have := hF.a_lt; omega⟩
  have al := hF.a_lt
  have on := B.o_lt
  have hk' : B.o - 1 = k := by omega
  rw [hk'] at c
  have ov : ∀ s ∈ fine (B.Γ.p B.o) (dir6 (B.Γ.D k)), s ∈ z.M := fun s h => F.chain s ⟨k, by omega, by omega, Or.inr ⟨hk ▸ c, hk ▸ h⟩⟩
  have tr := hF.turns k (by omega) (by omega)
  rw [← hk] at tr
  rcases tr with t | t | t | t
  · exact absurd t c
  · exact ⟨1, by norm_num, by norm_num, by norm_num, fun s h => ov s (by rwa [show dir6 (B.Γ.D k) = (dir6 (B.Γ.D B.o) + 1) % 6 by unfold dir6; omega])⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, fun s h => ov s (by rwa [show dir6 (B.Γ.D k) = (dir6 (B.Γ.D B.o) + 5) % 6 by unfold dir6; omega])⟩
  · exact ⟨4, by norm_num, by norm_num, by norm_num, fun s h => ov s (by rwa [show dir6 (B.Γ.D k) = (dir6 (B.Γ.D B.o) + 4) % 6 by unfold dir6; omega])⟩

/-- on a straight piece only the edge behind is cut at the front -/
theorem FitsIn.straight_only (F : FitsIn Ω K₀ B z) (hF : B.Fine) (x1 : B.Γ.p B.o ∈ Ω) (x2 : ∀ e, e < 6 → B.Γ.p B.o + U e ∈ Ω) (nk : ∀ e, e < 6 → ∀ s ∈ fine (B.Γ.p B.o) e, s ∉ K₀)
    (c : B.Γ.D B.o = B.Γ.D (B.o - 1)) : ∀ a, 1 ≤ a → a < 6 → a ≠ 3 → ∀ s ∈ fine (B.Γ.p B.o) ((dir6 (B.Γ.D B.o) + a) % 6), s ∉ z.M := by
  obtain ⟨k, hk⟩ : ∃ k, B.o = k + 1 := ⟨B.o - 1, by have := hF.a_lt; omega⟩
  have al := hF.a_lt
  have on := B.o_lt
  have hk' : B.o - 1 = k := by omega
  rw [hk'] at c
  have st : B.Γ.p B.o = B.Γ.p k + U (dir6 (B.Γ.D k)) := by rw [hk, B.Γ.step k (by omega), u_dir6]
  intro a a1 a6 a3 s h m
  have e6 : (dir6 (B.Γ.D B.o) + a) % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have pk : B.Γ.p k = B.Γ.p B.o + U ((dir6 (B.Γ.D k) + 3) % 6) := by
    obtain ⟨a, b⟩ := U3 _ (dir6_lt (B.Γ.D k))
    rw [st]; refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, a, b] <;> ring
  rcases F.cut_node e6 x1 (x2 _ e6) h m (nk _ e6 s h) with ⟨i, i1, i2, ⟨a, -⟩ | ⟨a, b⟩ | ⟨c', ⟨a, b⟩ | ⟨a, -⟩⟩⟩ | ⟨a, b⟩ | ⟨a, -⟩
  · have := B.Γ.same (by omega) (by omega) a; omega
  · have := B.Γ.same (by omega) (by omega) a
    obtain rfl : i = k := by omega
    have q := U_inj _ e6 _ (Nat.mod_lt _ (by norm_num)) (add_left_cancel (b.trans pk))
    rw [c] at q; unfold dir6 at q; omega
  · have := B.Γ.same (by omega) (by omega) a
    obtain rfl : i = k := by omega
    exact c' (hk ▸ c)
  · exact absurd a (hF.ends_ i i1 (by omega) c' _ (by omega))
  · rcases a with a | ⟨i, i1, a, i2⟩
    · exact absurd a (node_right (by omega))
    · rcases i2 with i2 | ⟨-, i2⟩
      · have := B.Γ.same (by omega) (by omega) a; omega
      · rw [hk'] at i2; omega
  · exact absurd a (node_right (by omega))

/-- **Which of the seven**: `S` on a straight piece and on the second edge, `T_i` or `W_i` on the first edge behind a corner -/
theorem front_kind (F : FitsIn Ω K₀ B z) (hF : B.Fine) (co : z.Coarse) (hK : WholeK K₀) (inK : ∀ s ∈ K₀, s ∈ z.M) {len : ℕ} (l6 : len ≤ 6) (o2 : 3 < len → B.o + 1 < B.n) (W : UnitAway Ω K₀ B len)
    (e1 : ∀ e, e < 6 → ∀ s ∈ fine (B.Γ.p (B.o + 1)) e, s ∉ K₀) (e2 : 3 < len → ∀ e, e < 6 → ∀ s ∈ fine (B.Γ.fin B.o) e, s ∉ K₀) :
    ∀ i, i < len → ∃ k, LooksW k (z.cuts (B.steps i)) (B.stepAt i) ∧ (B.Γ.D B.o = B.Γ.D (B.o - 1) ∨ 3 ≤ i → k = 0) ∧ (B.Γ.D B.o ≠ B.Γ.D (B.o - 1) → i < 3 → k = i + 1 ∨ k = i + 4) := fun i hi => by
  by_cases c : i < 3
  · obtain ⟨A, H, h, no, inA, only⟩ := F.at_front hF W.front.1 W.front.2 W.off W.left
    have n1 : B.Γ.p (B.o + 1) ∈ Ω := by rw [next_eq]; exact W.front.2 _ (dir6_lt _)
    obtain ⟨C, c1, c2, c3, c4⟩ := pick_C hK inK (B.Γ.p (B.o + 1)) (dir6 (B.Γ.D B.o)) (F.empty_next hF n1 W.next)
    obtain rfl := c4 e1
    rw [next_eq] at c2 c3
    have r : Around (z.cuts (B.steps i)) (B.Γ.p B.o) (dir6 (B.Γ.D B.o)) i A [] H := around_of (fun s => steps_first c) (dir6_lt _) co no inA c2 only c3
    have sA : B.Γ.D B.o = B.Γ.D (B.o - 1) → ∀ a ∈ A, 1 ≤ a → a < 6 → a = 3 := fun s a ha a1 a6 => by
      by_contra a3
      exact F.straight_only hF W.front.1 W.front.2 W.off s a a1 a6 a3 _ (fine_first _ _) (inA a ha _ (fine_first _ _))
    rw [stepAt_first c]
    by_cases s : B.Γ.D B.o = B.Γ.D (B.o - 1)
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨0, r.line (dir6_lt _) c, fun _ => rfl, fun q => absurd s q⟩
      · exact absurd (sA s 1 (by simp) (by norm_num) (by norm_num)) (by norm_num)
      · exact absurd (sA s 2 (by simp) (by norm_num) (by norm_num)) (by norm_num)
      · exact absurd (sA s 1 (by simp) (by norm_num) (by norm_num)) (by norm_num)
    · have no0 : ¬ (B.Γ.D B.o = B.Γ.D (B.o - 1) ∨ 3 ≤ i) := by rintro (q | q); exacts [s q, by omega]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨a, a1, a6, a3, q⟩ := F.turn_cut hF s
        exact absurd (q _ (fine_first _ _)) (only a a1 a6 (by simpa using a3) (by simp) _ (fine_first _ _))
      · have r' : Around (z.cuts (B.steps i)) (B.Γ.p B.o) (dir6 (B.Γ.D B.o)) i [4, 1] [] [2, 3] :=
          ⟨r.coarse, r.own, r.rest, fun a ha => r.inA a (by simpa [or_comm] using ha), r.inB, fun a a1 a6 h => r.onlyO a a1 a6 (by simpa [and_comm, or_comm] using h), r.onlyB⟩
        exact ⟨i + 1, r'.corner120 (dir6_lt _) c, fun q => absurd q no0, fun _ _ => Or.inl rfl⟩
      · exact ⟨i + 1, r.corner60 (dir6_lt _) c, fun q => absurd q no0, fun _ _ => Or.inl rfl⟩
      · exact ⟨i + 4, r.cornerW (dir6_lt _) c, fun q => absurd q no0, fun _ _ => Or.inr rfl⟩
  · obtain ⟨k, l, k0, -⟩ := front_seven F hF co hK inK l6 o2 W e1 e2 i hi
    exact ⟨k, l, fun _ => k0 (by omega), fun _ q => absurd q c⟩

/-- **The field `num` is a theorem**: `losses K` with `K = 0, 1` behind a corner and `K = 2, 3` straight on -/
theorem num_losses {m : Model} (hm : ∀ z w k, LooksW k z w → m.Num z w (seven k)) (F : FitsIn Ω K₀ B z) (hF : B.Fine) (co : z.Coarse) (hK : WholeK K₀) (inK : ∀ s ∈ K₀, s ∈ z.M) {K : ℕ}
    (o2 : 3 < (losses K).length → B.o + 1 < B.n) (W : UnitAway Ω K₀ B (losses K).length) (e1 : ∀ e, e < 6 → ∀ s ∈ fine (B.Γ.p (B.o + 1)) e, s ∉ K₀)
    (e2 : 3 < (losses K).length → ∀ e, e < 6 → ∀ s ∈ fine (B.Γ.fin B.o) e, s ∉ K₀) (kd : K < 2 ↔ B.Γ.D B.o ≠ B.Γ.D (B.o - 1)) :
    ∀ i (h : i < (losses K).length), m.Num (z.cuts (B.steps i)) (B.stepAt i) (((losses K)[i] : ℕ) / 10000) := fun i h => by
  have l6 : (losses K).length ≤ 6 := by unfold losses; split <;> simp
  obtain ⟨k, l, a, b⟩ := front_kind F hF co hK inK l6 o2 W e1 e2 i h
  have q := hm _ _ k l
  have e : seven k = (((losses K)[i] : ℕ) : ℝ) / 10000 := by
    match K, kd, h with
    | 0, kd, h => simp only [losses, List.length_cons, List.length_nil] at h; rcases b (kd.1 (by norm_num)) (by omega) with rfl | rfl <;> interval_cases i <;> norm_num [seven, losses]
    | 1, kd, h =>
      simp only [losses, List.length_cons, List.length_nil] at h
      by_cases c : i < 3
      · rcases b (kd.1 (by norm_num)) c with rfl | rfl <;> interval_cases i <;> norm_num [seven, losses]
      · obtain rfl := a (Or.inr (by omega)); interval_cases i <;> first | omega | norm_num [seven, losses]
    | 2, kd, h =>
      simp only [losses, List.length_cons, List.length_nil] at h
      obtain rfl := a (Or.inl (by by_contra s; exact absurd (kd.2 s) (by norm_num))); interval_cases i <;> norm_num [seven, losses]
    | K + 3, kd, h =>
      simp only [losses, List.length_cons, List.length_nil] at h
      obtain rfl := a (Or.inl (by by_contra s; exact absurd (kd.2 s) (by omega))); interval_cases i <;> norm_num [seven, losses]
  rwa [e] at q

/-- the same with the list that the field `num` of `UnitNeeds` names, for line A -/
theorem num_losses_A {m : Model} {K : ℕ} (h : ∀ i (h : i < (losses K).length), m.Num (z.cuts (B.steps i)) (B.stepAt i) (((losses K)[i] : ℕ) / 10000)) :
    ∀ i (h : i < (Pic.Gen.losses Pic.Gen.lA K).length), m.Num (z.cuts (B.steps i)) (B.stepAt i) (((Pic.Gen.losses Pic.Gen.lA K)[i] : ℕ) / 10000) := by
  have e := Pic.Gen.losses_lA K
  rw [e]; exact h

/-- the premise `hm` holds for the model of the certificate -/
theorem model_three_num {e₀ : Win.Step} {R : Cell → Set ℝ} (L : LocalWin e₀ R) (C : Certificate) {f₁ : ℝ} (h0 : 0 < f₁) (h1 : f₁ < 1) (E : EarsAt f₁) : ∀ z w k, LooksW k z w → (model_three L C h0 h1 E).Num z w (seven k) := fun _ _ k l => Or.inl ⟨k, l, rfl⟩

/-! ## Two concrete states -/

/-- a left corner of 120 degrees at `(0,0)`: the older line in the directions 1 and 4, an older ray in the direction 5; the new ray goes in the direction 0 -/
def exW : Cell := ⟨∅, {s | s ∈ fine (0, 0) 1 ∨ s ∈ fine (0, 0) 4 ∨ s ∈ fine (0, 0) 5}⟩

theorem exW_around : Around exW (0, 0) 0 0 [1, 5] [] [2, 3, 4] where
  coarse s h := by rcases h with h | h | h; exacts [⟨_, 1, by norm_num, h⟩, ⟨_, 4, by norm_num, h⟩, ⟨_, 5, by norm_num, h⟩]
  own s h := by simp at h
  rest s h m := by
    have key : ∀ s ∈ fine (0, 0) 0, ¬ (s ∈ fine (0, 0) 1 ∨ s ∈ fine (0, 0) 4 ∨ s ∈ fine (0, 0) 5) := by decide
    exact absurd m (key s h)
  inA a ha s h := by
    rcases List.mem_pair.1 ha with rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  inB b hb := by simp at hb
  onlyO a a1 a6 h1 h2 := by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 h2; omega
  onlyB b b6 b3 _ s h m := by
    have key : ∀ b ∈ [0, 1, 2, 4, 5], ∀ s ∈ fine ((0, 0) + U 0) ((0 + b) % 6), ¬ (s ∈ fine (0, 0) 1 ∨ s ∈ fine (0, 0) 4 ∨ s ∈ fine (0, 0) 5) := by decide
    exact key b (by interval_cases b <;> simp_all) s h m

/-- **`Looks` fails for every number, `LooksW` holds for `W_0`** -/
theorem corner_needs_W : (∀ k, ¬ Looks k exW ((0, 0), 0)) ∧ LooksW 4 exW ((0, 0), 0) :=
  ⟨not_looks (Or.inr (Or.inl (by decide))) (Or.inr (Or.inr (by decide))), exW_around.cornerW (by norm_num) (by norm_num)⟩

/-- a straight chain in the row `-2`, its front `(-4, -2)` four edges before `K'` -/
def exL : Board := Board.straight (-8, -2) 1 5 20 le_rfl (by norm_num) (by norm_num)
def exLZ : Cell := ⟨∅, exL.chainCut ∪ kSteps xK 10⟩

theorem exL_p (i : ℕ) : exL.Γ.p i = (-8 + (i : ℤ) - 1, -2) := by
  change ((-8 : ℤ) + (i : ℤ) - ((1 : ℕ) : ℤ), (-2 : ℤ)) = _; norm_num

theorem exL_adv (i : ℕ) : advance exL.g (exL.Γ.p i) = -8 + (i : ℤ) - 1 := by
  rw [exL_p]; change advance 0 _ = _; simp [advance, adv]

theorem exL_fine : exL.Fine where
  a_lt := by change 1 < 5; norm_num
  deep i h _ := by have h : 1 ≤ i := h; rw [exL_adv, exL_adv]; push_cast; omega
  far i h := by have h : i < 5 := h; rw [exL_adv, exL_adv]; change _ ≤ -8 + ((20 : ℕ) : ℤ) - 1; push_cast; omega
  turns _ _ _ := Or.inl rfl
  two _ _ _ h := by change (0 : ℤ) = 0 - 1 at h; omega
  ends_ _ _ _ h := absurd rfl h
  ends_ne _ _ _ _ _ h := absurd rfl h

theorem exLZ_fits : FitsIn Set.univ (kSteps xK 10) exL exLZ where
  chain s h := Or.inl h
  only X d _ _ _ s _ h := h.elim Or.inl fun q => Or.inr (Or.inl q)
  whole _ _ h := by change (0 : ℤ) = 0 + 2 at h; omega
  clear X d _ _ _ := open_empty X d
  right X d _ _ _ h := absurd (open_empty X d) h

theorem exLZ_coarse : exLZ.Coarse := by
  rintro s (⟨k, -, -, h | ⟨-, h⟩⟩ | h)
  · exact ⟨_, _, dir6_lt _, h⟩
  · exact ⟨_, _, dir6_lt _, h⟩
  · exact (whole_k xK 10).1 s h

/-- no edge at a node left of the column of `e_0` belongs to `K'` -/
theorem off_xK {P : ℤ × ℤ} (hP : P.1 < 0) : ∀ e, e < 6 → ∀ s ∈ fine P e, s ∉ kSteps xK 10 := by
  rintro e e6 s h ⟨j, d, -, d6, e1, h'⟩
  rcases fine_ends e6 d6 h h' with ⟨a, -⟩ | ⟨a, -⟩
  · rw [a] at hP; simp only [kn, xK] at hP; omega
  · rw [a, e1] at hP; simp only [kn, xK] at hP; omega

theorem exL_away : UnitAway Set.univ (kSteps xK 10) exL 6 where
  front := ⟨trivial, fun _ _ => trivial⟩
  next _ _ := trivial
  far _ _ _ := trivial
  off := off_xK (by change (exL.Γ.p 5).1 < 0; rw [exL_p]; norm_num)
  off' _ := off_xK (by change (exL.Γ.p 6).1 < 0; rw [exL_p]; norm_num)
  left h := by change (0 : ℤ) = 0 + 1 at h; omega
  tip _ h := absurd rfl h

/-- **all premises of `num_losses` hold together**: a unit of two straight edges, six tries, the number 434 each -/
theorem exL_num {m : Model} (hm : ∀ z w k, LooksW k z w → m.Num z w (seven k)) : ∀ i (h : i < (losses 2).length), m.Num (exLZ.cuts (exL.steps i)) (exL.stepAt i) (((losses 2)[i] : ℕ) / 10000) :=
  num_losses hm exLZ_fits exL_fine exLZ_coarse (whole_k xK 10) (fun _ h => Or.inr h) (fun _ => by change 5 + 1 < 20; norm_num) exL_away
    (off_xK (by change (exL.Γ.p 6).1 < 0; rw [exL_p]; norm_num))
    (fun _ => off_xK (by rw [fin_eq]; change (exL.Γ.p 6 + U 0).1 < 0; rw [exL_p]; norm_num [U]))
    ⟨fun h => absurd h (by norm_num), fun h => absurd rfl h⟩

end KagomeFront

#print axioms KagomeFront.num_losses
#print axioms KagomeFront.model_three_num
#print axioms KagomeFront.corner_needs_W
#print axioms KagomeFront.exL_num
