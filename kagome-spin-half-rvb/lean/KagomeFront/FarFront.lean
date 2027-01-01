/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.UnitNeeds

/-! # `away` and `keep` of `UnitNeeds` from the distance of the front

A window of a unit lies within 11 fine steps of the front (`near_win`).  `away_of`: the front is not within 4 coarse steps of `e_0`.  `keep_of`: it is far from `K'`; **`farK_text`**: that is so in the phases 1 to 4 (the sectors on the other sides of `e_0`).  **`needs_far`**: there
`UnitNeeds` is only `opn`, `num`, `off`. -/

namespace KagomeFront

open Win Pic

theorem fine_at {X : ℤ × ℤ} {d : ℕ} (hd : d < 6) {s : Win.Step} (h : s ∈ fine X d) : s.2 < 3 ∧ hexa 3 (s.1.1 - 3 * X.1, s.1.2 - 3 * X.2) := by
  interval_cases d <;> simp only [fine, List.mem_cons, List.not_mem_nil, or_false] at h <;> rcases h with rfl | rfl | rfl <;> refine ⟨?_, ?_⟩ <;> (simp [Win.stp, org, go, U, hexa]; try omega)

/-- every window of the unit lies near the front -/
theorem near_win {B : Board} {z : Cell} {i : ℕ} {T : Tri} (h : T ∈ z.win (B.stepAt i)) : hexa 11 (T.1.1 - 3 * (B.Γ.p B.o).1, T.1.2 - 3 * (B.Γ.p B.o).2) := by
  have h : InWin z.M (B.stepAt i).1 (B.stepAt i).2 T := h
  have n : Near (B.stepAt i).1 (B.stepAt i).2 T := by cases h <;> assumption
  have d6 := dir6_lt (B.Γ.D B.o)
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := patch_small (dir6 (B.Γ.D B.o)) d6 _ n
  have t3 : i % 3 < 3 := Nat.mod_lt _ (by decide)
  have ud : ∀ d, d < 6 → (U d).1 ≤ 1 ∧ (U d).1 + (U d).2 ≤ 1 ∧ (U d).2 ≤ 1 ∧ -1 ≤ (U d).1 ∧ -1 ≤ (U d).1 + (U d).2 ∧ -1 ≤ (U d).2 := fun d hd => by interval_cases d <;> decide
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := ud _ d6
  have o1 : (B.stepAt i).1.1 = 3 * (B.Γ.p B.o + if i / 3 = 0 then 0 else u (B.Γ.D B.o)).1 + ((i % 3 : ℕ) : ℤ) * (U (dir6 (B.Γ.D B.o))).1 := rfl
  have o2 : (B.stepAt i).1.2 = 3 * (B.Γ.p B.o + if i / 3 = 0 then 0 else u (B.Γ.D B.o)).2 + ((i % 3 : ℕ) : ℤ) * (U (dir6 (B.Γ.D B.o))).2 := rfl
  rw [u_dir6] at o1 o2
  simp only at q1 q2 q3 q4 q5 q6
  rw [o1] at q1 q2 q4 q5
  rw [o2] at q2 q3 q5 q6
  generalize U (dir6 (B.Γ.D B.o)) = e at *
  generalize B.Γ.p B.o = v at *
  generalize i % 3 = r at *
  unfold hexa
  split_ifs at q1 q2 q3 q4 q5 q6 <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at q1 q2 q3 q4 q5 q6 <;> interval_cases r <;> push_cast at * <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **`away`** -/
theorem away_of {B : Board} {z : Cell} {i : ℕ} (h : ¬ hexa 4 (B.Γ.p B.o)) : FarFrom ((0, 0), 1) (z.win (B.stepAt i)) := by
  rintro s ⟨v, v1, v2⟩ T hT q
  have n := near_win q
  have v2 : v = (0, 0) ∨ v = (0, 1) := by simpa [stepEnds, go, U] using v2
  have k : hexa 3 T.1 := by
    obtain ⟨⟨a, b⟩, t⟩ := T
    cases t <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hT <;> rcases hT with rfl | rfl | rfl <;> simp only [stepEnds, go, U, List.mem_cons, List.not_mem_nil, or_false] at v1 <;> rcases v1 with rfl | rfl <;>
      rcases v2 with v2 | v2 <;> simp only [Prod.mk.injEq] at v2 <;> obtain ⟨e1, e2⟩ := v2 <;> unfold hexa <;> simp only <;> omega
  unfold hexa at h n k
  simp only at n
  omega

/-- all steps of `K₀` are far from the coarse node `v` -/
def FarK (K₀ : Set Win.Step) (v : ℤ × ℤ) : Prop := ∀ e ∈ K₀, e.2 < 3 ∧ ¬ hexa 11 (e.1.1 - 3 * v.1, e.1.2 - 3 * v.2)

/-- **`keep`** -/
theorem keep_of {B : Board} {z : Cell} {i : ℕ} {K₀ : Set Win.Step} (h : FarK K₀ (B.Γ.p B.o)) : ∀ e ∈ K₀, z.Kept (B.stepAt i) e := fun e he => by
  obtain ⟨e3, n⟩ := h e he
  obtain ⟨T, t1, t2⟩ : ∃ T : Tri, e ∈ sides T ∧ T.1 = e.1 := by
    obtain ⟨p, d⟩ := e
    have e3 : d < 3 := e3
    interval_cases d
    exacts [⟨(p, true), by simp [sides], rfl⟩, ⟨(p, true), by simp [sides], rfl⟩, ⟨(p, false), by simp [sides], rfl⟩]
  exact ⟨T, t1, fun q => n (by rw [← t2]; exact near_win q)⟩

/-- **`K'` of the text is far from the front in the phases 1 to 4** -/
theorem farK_text {x : ℕ → ℤ} {w : ℤ} (k : KLine x w) (N : ℕ) {v : ℤ × ℤ} (h : 5 ≤ v.1 + v.2 ∨ 5 ≤ v.2 ∨ 5 ≤ -v.1) : FarK (kSteps x N) v := by
  have lo : ∀ j : ℕ, 0 ≤ x j ∧ x j ≤ j := fun j => by
    induction j with
    | zero => simp [k.zero]
    | succ j ih => have := k.step j; push_cast; omega
  rintro e ⟨j, d, -, d6, -, e2⟩
  obtain ⟨a, b⟩ := fine_at d6 e2
  refine ⟨a, fun q => ?_⟩
  have := lo (j + 1)
  unfold hexa at b q
  simp only [kn] at b q
  push_cast at *
  omega

/-- **in the phases 1 to 4 only `opn`, `num`, `off` are left of `UnitNeeds`**; `hn`, `Sector`: from `Typical` -/
theorem needs_far {c : Params} {K Kf : ℝ} {Λ : Law} {Ω : State c K Kf Λ → Set (ℤ × ℤ)} {m : Model} {s : State c K Kf Λ} {fs : List ℕ} {t : Fin 7 → State c K Kf Λ} {x : ℕ → ℤ} {w : ℤ} (k : KLine x w) (N : ℕ) (me : m.e₀ = ((0, 0), 1)) (hn : 5 * 524288 ≤ c.n)
    (p1 : 1 ≤ s.ph) (p4 : s.ph ≤ 4) (ty : s.Typical)
    (opn : ∀ u ∈ fitZin Ω (kSteps x N) m s, ∀ i, i < fs.length → Win.stp (s.B.stepAt i).1 (s.B.stepAt i).2 ∉ (u.cuts (s.B.steps i)).M)
    (num : ∀ u ∈ fitZin Ω (kSteps x N) m s, ∀ i (h : i < fs.length), m.Num (u.cuts (s.B.steps i)) (s.B.stepAt i) ((fs[i] : ℕ) / 10000)) (off : ∀ i : Fin 7, (i : ℕ) < fs.length → (t i).B.Off (kSteps x N)) :
    UnitNeeds Ω (kSteps x N) m s fs t := by
  obtain ⟨-, S⟩ := ty.2.2 p1
  obtain ⟨S1, S2⟩ := S (show s.ph ≤ 5 by omega)
  have dg : (ruleOf (Coins.still (State c K Kf Λ))).dir s = (s.ph : ℤ) := if_pos (show s.ph ≤ 5 by omega)
  rw [dg] at S1 S2
  have b : (5 : ℝ) ≤ c.n / 524288 := by rw [le_div_iff₀ (by norm_num)]; exact hn
  have S1 : 5 ≤ advance ((s.ph : ℤ) - 1) (s.B.Γ.p s.B.o) := by
    have : (5 : ℝ) ≤ av ((s.ph : ℤ) - 1) (s.B.Γ.p s.B.o) := b.trans S1
    unfold av at this; exact_mod_cast this
  have S2 : 5 ≤ advance (s.ph : ℤ) (s.B.Γ.p s.B.o) := by
    have : (5 : ℝ) ≤ av (s.ph : ℤ) (s.B.Γ.p s.B.o) := b.trans S2
    unfold av at this; exact_mod_cast this
  have h : 5 ≤ (s.B.Γ.p s.B.o).1 + (s.B.Γ.p s.B.o).2 ∨ 5 ≤ (s.B.Γ.p s.B.o).2 ∨ 5 ≤ -(s.B.Γ.p s.B.o).1 := by
    generalize s.ph = p at *
    interval_cases p <;> simp [advance, adv] at S1 S2 <;> omega
  exact ⟨opn, fun _ _ i _ => by rw [me]; exact away_of (by unfold hexa; omega), fun _ _ i _ => keep_of (farK_text k N h), num, off⟩

end KagomeFront

#print axioms KagomeFront.needs_far
