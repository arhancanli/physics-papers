/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.HolesIn
import KagomeFront.AssembledI

/-! # Fitting states exist: a concrete region, a concrete state

`ball R`: the coarse nodes that count; `outside R`: the triangles that are lost from the beginning (all but finitely many: `region_finite`).  `open_ball`: no window inside touches them.
* **`start_in`**: EVERY start state of the one law is fitted by the same state of the model, `(outside, K₀)`; `start_some`: with `K'` straight down, at the right depth, for every line.
* **`chain_in`**: every state of the walk in the phases 0 to 6 is fitted by a state of the model in which nothing is lost but the outside (premise only for a start to the left by 120 degrees).
So `fitZin` is not empty where the theorem uses it (`FitsB` was: `not_fitsB`).  That a fitting state goes over in a fitting state with every move is NOT shown here. -/

namespace KagomeFront

open Win

/-- the hexagon with the radius `r` round `e_0` -/
def hexa (r : ℤ) (v : ℤ × ℤ) : Prop := v.1 ≤ r ∧ v.1 + v.2 ≤ r ∧ v.2 ≤ r ∧ -r ≤ v.1 ∧ -r ≤ v.1 + v.2 ∧ -r ≤ v.2
def ball (R : ℤ) : Set (ℤ × ℤ) := {v | hexa R v}
/-- what is lost from the beginning: all triangles outside of a finite region -/
def outside (R : ℤ) : Set Tri := {T | ¬ hexa (3 * R + 12) T.1}

theorem region_finite (R : ℤ) : {T | T ∉ outside R}.Finite := by
  refine (((Set.finite_Icc (-(3 * R + 12)) (3 * R + 12)).prod (Set.finite_Icc (-(3 * R + 12)) (3 * R + 12))).prod (Set.finite_univ (α := Bool))).subset fun T hT => ?_
  have h : hexa (3 * R + 12) T.1 := not_not.1 hT
  obtain ⟨h1, -, h3, h4, -, h6⟩ := h
  exact ⟨⟨⟨h4, h1⟩, ⟨h6, h3⟩⟩, Set.mem_univ _⟩

theorem patch_small : ∀ d < 6, ∀ T ∈ patch d, T.1.1 ≤ 6 ∧ T.1.1 + T.1.2 ≤ 6 ∧ T.1.2 ≤ 6 ∧ -6 ≤ T.1.1 ∧ -6 ≤ T.1.1 + T.1.2 ∧ -6 ≤ T.1.2 := by decide +kernel

theorem sides_at {T : Tri} {s : Win.Step} (h : s ∈ sides T) : s.1 = T.1 ∨ s.1 = (T.1.1 + 1, T.1.2) ∨ s.1 = (T.1.1 - 1, T.1.2 + 1) := by
  obtain ⟨p, b⟩ := T
  cases b <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at h <;> rcases h with rfl | rfl | rfl <;> simp

/-- no window of an edge in `ball R` touches the outside -/
theorem open_ball {R : ℤ} {M : Set Win.Step} {X : ℤ × ℤ} {d : ℕ} (hd : d < 6) (hX : X ∈ ball R) : (⟨outside R, M⟩ : Cell).Open X d := by
  intro t ht
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ : hexa R X := hX
  have ud : (U d).1 ≤ 1 ∧ (U d).1 + (U d).2 ≤ 1 ∧ (U d).2 ≤ 1 ∧ -1 ≤ (U d).1 ∧ -1 ≤ (U d).1 + (U d).2 ∧ -1 ≤ (U d).2 := by interval_cases d <;> decide
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := ud
  have near : ∀ T ∈ ((⟨outside R, M⟩ : Cell).add (own X d t)).win (org X d t, d), hexa (3 * R + 8) T.1 := fun T hT => by
    have hT : InWin _ (org X d t) d T := hT
    have n : Near (org X d t) d T := by cases hT <;> assumption
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := patch_small d hd _ n
    have o1 : (org X d t).1 = 3 * X.1 + (t : ℤ) * (U d).1 := rfl
    have o2 : (org X d t).2 = 3 * X.2 + (t : ℤ) * (U d).2 := rfl
    simp only at q1 q2 q3 q4 q5 q6
    rw [o1] at q1 q2 q4 q5
    rw [o2] at q2 q3 q5 q6
    unfold hexa
    interval_cases t <;> push_cast at * <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  refine ⟨fun T hT h => ?_, fun T hT T' h s s1 s2 => ?_⟩
  · have a := near T hT
    have h : ¬ hexa (3 * R + 12) T.1 := h
    unfold hexa at a h
    omega
  · have a := near T hT
    have h : ¬ hexa (3 * R + 12) T'.1 := h
    have b1 := sides_at s1
    have b2 := sides_at s2
    unfold hexa at a h
    have c : T'.1.1 - T.1.1 ≤ 2 ∧ T.1.1 - T'.1.1 ≤ 2 ∧ T'.1.2 - T.1.2 ≤ 1 ∧ T.1.2 - T'.1.2 ≤ 1 ∧ (T'.1.1 + T'.1.2) - (T.1.1 + T.1.2) ≤ 1 ∧ (T.1.1 + T.1.2) - (T'.1.1 + T'.1.2) ≤ 1 := by
      rcases b1 with b1 | b1 | b1 <;> rcases b2 with b2 | b2 | b2 <;> rw [b1] at b2 <;> have e1 := congrArg Prod.fst b2 <;> have e2 := congrArg Prod.snd b2 <;> (try simp only at e1 e2) <;> omega
    omega

section

variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {w W : ℤ} {I : Inv} {m : Model} {K₀ : Set Win.Step} {R : ℤ}

/-- **every start state fits**: the state of the model is `(outside, K₀)`, as in the text -/
theorem start_in {Ω : State c K Kf (lawI c K Kf Λ x W I) → Set (ℤ × ℤ)} (s : State c K Kf (lawI c K Kf Λ x W I)) (st : s.start) (p0 : s.ph = 0) (hΩ : Ω s ⊆ ball R) (held : Cell.Held m.e₀ ⟨outside R, K₀⟩) : (⟨outside R, K₀⟩ : Cell) ∈ fitZin Ω K₀ m s := by
  obtain ⟨-, b2, b3⟩ := s.legal.2.1 st
  exact ⟨(fitsIn_start (Ω := ball R) b2 (by rw [b3, b3]; norm_num) rfl fun X d d6 o _ => open_ball d6 o).mono hΩ, ⟨held, fun _ h => h⟩, fun h => absurd h (by omega)⟩

/-- **every state of the phases 0 to 6 fits** a state of the model in which nothing is lost but the outside -/
theorem chain_in {Ω : State c K Kf Λ → Set (ℤ × ℤ)} (s : State c K Kf Λ) (p7 : s.ph ≠ 7) (hΩ : Ω s ⊆ ball R) (held : Cell.Held m.e₀ ⟨outside R, K₀⟩)
    (hw : s.B.Γ.D s.B.o = s.B.Γ.D (s.B.o - 1) + 2 → ∀ e ∈ fine (s.B.Γ.p s.B.o) (dir6 (s.B.Γ.D s.B.o - 1)), e ∉ K₀ ∪ s.B.chainCut) : (⟨outside R, K₀ ∪ s.B.chainCut⟩ : Cell) ∈ fitZin Ω K₀ m s := by
  have F : FitsIn (ball R) K₀ s.B ⟨outside R, K₀ ∪ s.B.chainCut⟩ :=
    ⟨fun _ h => Or.inr h, fun _ _ _ _ _ _ _ h => h.elim (fun a => Or.inr (Or.inl a)) Or.inl, fun _ _ h => Or.inr (hw h), fun X d p o _ => open_ball (by obtain ⟨k, -, -, e, -⟩ := p; rw [e]; exact dir6_lt _) o, fun X d d6 o _ h => absurd (open_ball d6 o) h⟩
  exact ⟨F.mono hΩ, ⟨held.mono rfl fun _ h => Or.inl h, fun _ h => Or.inl h⟩, fun h => absurd h p7⟩

end

/-- the steps of the first `N` coarse edges of `K'` below `e_0` -/
def kSteps (x : ℕ → ℤ) (N : ℕ) : Set Win.Step := {s | ∃ j d, j < N ∧ d < 6 ∧ kn x (j + 1) + U d = kn x j ∧ s ∈ fine (kn x (j + 1)) d}

theorem held_start {x : ℕ → ℤ} {w : ℤ} (k : KLine x w) {N : ℕ} (N1 : 1 ≤ N) {R : ℤ} (R0 : 0 ≤ R) : Cell.Held ((0, 0), 1) ⟨outside R, kSteps x N⟩ := by
  have far : ∀ (e : Win.Step) (T : Tri), e ∈ sides T → e.1 = (0, -1) ∨ e.1 = (1, -1) ∨ e.1 = (0, 0) → T ∉ outside R := fun e T h he o => by
    have o : ¬ hexa (3 * R + 12) T.1 := o
    have b := sides_at h
    unfold hexa at o
    rcases he with he | he | he <;> rw [he] at b <;> rcases b with b | b | b <;> have e1 := congrArg Prod.fst b <;> have e2 := congrArg Prod.snd b <;> (try simp only at e1 e2) <;> omega
  have z := k.zero
  rcases k.step 0 with h | h <;> rw [Nat.zero_add, z] at h
  · refine ⟨((0, -1), 1), ⟨0, 1, N1, by norm_num, ?_, ?_⟩, by decide, ⟨(0, 0), by decide, by decide⟩, ⟨((0, -1), true), by decide⟩, fun T hT => hT.elim (fun a => far _ T a (Or.inl rfl)) fun a => far _ T a (Or.inr (Or.inr rfl))⟩
    · simp [kn, h, z, U]
    · simp [kn, h, fine, Win.stp, org, go, U]
  · refine ⟨((1, -1), 2), ⟨0, 2, N1, by norm_num, ?_, ?_⟩, by decide, ⟨(0, 0), by decide, by decide⟩, ⟨((1, -1), false), by decide⟩, fun T hT => hT.elim (fun a => far _ T a (Or.inr (Or.inl rfl))) fun a => far _ T a (Or.inr (Or.inr rfl))⟩
    · simp [kn, h, z, U]
    · simp [kn, h, fine, Win.stp, org, go, U]

/-- **One concrete state, one concrete region**: for every line, every model with `e_0` the step from `(0, 0)` upwards, every `K'` and every radius: a start state of the one law at the right depth and a state of the model that fits it; the region is finite -/
theorem start_some {ℓ : Pic.Gen.Line} (e1 : (1 : ℝ) ≤ ℓ.eta) (e6 : (ℓ.eta : ℝ) ≤ 1000000) {J K₃ δ c₂ ps pc n : ℝ} {lam : ℕ} (hn : farL lam ≤ n) {x : ℕ → ℤ} {w : ℤ} (k : KLine x w) (wl : w + 6 ≤ lam) (I : Inv) (m : Model) (me : m.e₀ = ((0, 0), 1))
    {N : ℕ} (N1 : 1 ≤ N) {R : ℤ} (R0 : 0 ≤ R) : ∃ s : LineWalk ℓ (cstL ℓ J K₃ δ c₂ lam ps pc n) (wideL lam) (lawL ℓ (cstL ℓ J K₃ δ c₂ lam ps pc n) lam x w I), s.start ∧ s.ph = 0 ∧ n / 1024 ≤ av 0 (s.B.Γ.p s.B.a) ∧ av 0 (s.B.Γ.p s.B.a) ≤ n / 440 ∧
      s.mark.lost = ∅ ∧ ∃ u ∈ fitZin (fun _ => ball R) (kSteps x N) m s, {T | T ∉ u.U}.Finite := by
  obtain ⟨s, s1, s2, s3, s4, s5⟩ := start_I (ℓ := ℓ) (J := J) (K₃ := K₃) (δ := δ) (c₂ := c₂) (ps := ps) (pc := pc) (I := I) e1 e6 hn k wl
  exact ⟨s, s1, s2, s3, s4, s5, _, start_in (R := R) s s1 s2 subset_rfl (by rw [me]; exact held_start k N1 R0), region_finite R⟩

end KagomeFront

#print axioms KagomeFront.start_in
#print axioms KagomeFront.chain_in
#print axioms KagomeFront.start_some
