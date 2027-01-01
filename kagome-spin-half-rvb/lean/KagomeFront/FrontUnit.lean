/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.FrontWindow

/-! # Every try of a unit has a window of Lemma 9.2, also where the unit meets `K'`

`K₀` consists of whole coarse edges (`WholeK`; `whole_k`: true for `kSteps`).  `UnitAway`: the unit begins off `K'`; two nodes are not on the right side of the chain (the left neighbour at a left corner of 60 degrees, the end of an overshoot).
**`front_wide`**: every try `i < 6` of the unit whose edge begins off `K'` has a window `wide A C (i % 3)`, in every fitting state.  **`front_seven`**: if the edge ends off `K'` too, it is one of the seven. -/

namespace KagomeFront

open Win

variable {Ω : Set (ℤ × ℤ)} {K₀ : Set Win.Step} {B : Board} {z : Cell}

/-- `K'` is a set of whole coarse edges -/
def WholeK (K₀ : Set Win.Step) : Prop := (∀ s ∈ K₀, ∃ X e, e < 6 ∧ s ∈ fine X e) ∧ ∀ X e, e < 6 → ∀ s ∈ fine X e, s ∈ K₀ → ∀ s' ∈ fine X e, s' ∈ K₀

theorem fine_same {X Y : ℤ × ℤ} {d e : ℕ} (d6 : d < 6) (e6 : e < 6) {s : Win.Step} (h : s ∈ fine X d) (h' : s ∈ fine Y e) : ∀ s' ∈ fine X d, s' ∈ fine Y e := by
  rcases fine_ends d6 e6 h h' with ⟨rfl, b⟩ | ⟨rfl, b⟩
  · obtain rfl := U_inj _ d6 _ e6 (add_left_cancel b); exact fun _ => id
  · have q : d = (e + 3) % 6 := by
      have h0 : U e + U d = 0 := by rw [add_assoc] at b; simpa using b
      have key : ∀ e, e < 6 → ∀ d, d < 6 → U e + U d = 0 → d = (e + 3) % 6 := by decide
      exact key e e6 d d6 h0
    subst q; exact fine_back e6

/-- **the predicate is satisfied by `K'`** -/
theorem whole_k (x : ℕ → ℤ) (N : ℕ) : WholeK (kSteps x N) := by
  refine ⟨fun s ⟨j, d, _, d6, _, h⟩ => ⟨_, d, d6, h⟩, ?_⟩
  rintro X e e6 s h ⟨j, d, j1, d6, j2, h'⟩ s' hs
  exact ⟨j, d, j1, d6, j2, fine_same e6 d6 h h' s' hs⟩

/-- **what the board has to give**, for the first `len` tries (`len = 3` or `6`) -/
structure UnitAway (Ω : Set (ℤ × ℤ)) (K₀ : Set Win.Step) (B : Board) (len : ℕ) : Prop where
  front : B.Γ.p B.o ∈ Ω ∧ ∀ e, e < 6 → B.Γ.p B.o + U e ∈ Ω
  next : ∀ e, e < 6 → B.Γ.p (B.o + 1) + U e ∈ Ω
  far : 3 < len → ∀ e, e < 6 → B.Γ.fin B.o + U e ∈ Ω
  off : ∀ e, e < 6 → ∀ s ∈ fine (B.Γ.p B.o) e, s ∉ K₀
  off' : 3 < len → ∀ e, e < 6 → ∀ s ∈ fine (B.Γ.p (B.o + 1)) e, s ∉ K₀
  left : B.Γ.D B.o = B.Γ.D (B.o - 1) + 1 → ¬ B.Right (B.Γ.p B.o + u (B.Γ.D B.o + 1))
  tip : 3 < len → B.Γ.D (B.o + 1) ≠ B.Γ.D B.o → ¬ B.Right (B.Γ.fin B.o)

theorem next_eq (B : Board) : B.Γ.p (B.o + 1) = B.Γ.p B.o + U (dir6 (B.Γ.D B.o)) := by rw [B.Γ.step B.o B.o_lt, u_dir6]
theorem fin_eq (B : Board) : B.Γ.fin B.o = B.Γ.p (B.o + 1) + U (dir6 (B.Γ.D B.o)) := by unfold Walk.fin; rw [u_dir6]

/-- the steps tried before the step `i < 3` -/
theorem steps_first {i : ℕ} (i3 : i < 3) {s : Win.Step} : s ∈ (z.cuts (B.steps i)).M ↔ s ∈ z.M ∨ s ∈ (fine (B.Γ.p B.o) (dir6 (B.Γ.D B.o))).take i := by
  rw [Cell.mem_cuts, take_iff i3]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨r, r1, rfl⟩ := List.mem_map.1 hw
    have r1 := List.mem_range.1 r1
    refine ⟨r, r1, ?_⟩
    unfold Board.stepAt; rw [if_pos (by omega), add_zero, Nat.mod_eq_of_lt (by omega)]
  · rintro ⟨r, r1, rfl⟩
    refine ⟨B.stepAt r, List.mem_map.2 ⟨r, List.mem_range.2 r1, rfl⟩, ?_⟩
    unfold Board.stepAt; rw [if_pos (by omega), add_zero, Nat.mod_eq_of_lt (by omega)]

/-- the steps tried before the step `3 + j` -/
theorem steps_second {j : ℕ} (j3 : j < 3) {s : Win.Step} : s ∈ (z.cuts (B.steps (3 + j))).M ↔ (s ∈ z.M ∨ s ∈ fine (B.Γ.p B.o) (dir6 (B.Γ.D B.o))) ∨ s ∈ (fine (B.Γ.p (B.o + 1)) (dir6 (B.Γ.D B.o))).take j := by
  have e2 : ∀ r, 3 ≤ r → r < 6 → B.stepAt r = (org (B.Γ.p (B.o + 1)) (dir6 (B.Γ.D B.o)) (r - 3), dir6 (B.Γ.D B.o)) := fun r h1 h2 => by
    unfold Board.stepAt; rw [if_neg (by omega), ← B.Γ.step B.o B.o_lt, show r % 3 = r - 3 by omega]
  have e1 : ∀ r, r < 3 → B.stepAt r = (org (B.Γ.p B.o) (dir6 (B.Γ.D B.o)) r, dir6 (B.Γ.D B.o)) := fun r h1 => by
    unfold Board.stepAt; rw [if_pos (by omega), add_zero, Nat.mod_eq_of_lt h1]
  rw [Cell.mem_cuts, take_iff j3, fine_iff, or_assoc]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨r, r1, rfl⟩ := List.mem_map.1 hw
    have r1 := List.mem_range.1 r1
    by_cases c : r < 3
    · exact Or.inl ⟨r, c, by rw [e1 r c]⟩
    · exact Or.inr ⟨r - 3, by omega, by rw [e2 r (by omega) (by omega)]⟩
  · rintro (⟨r, r1, rfl⟩ | ⟨r, r1, rfl⟩)
    · exact ⟨B.stepAt r, List.mem_map.2 ⟨r, List.mem_range.2 (by omega), rfl⟩, by rw [e1 r r1]⟩
    · exact ⟨B.stepAt (r + 3), List.mem_map.2 ⟨r + 3, List.mem_range.2 (by omega), rfl⟩, by rw [e2 (r + 3) (by omega) (by omega), Nat.add_sub_cancel]⟩

/-- the cut edges of `K'` at the node `Y` -/
theorem pick_C (hK : WholeK K₀) (inK : ∀ s ∈ K₀, s ∈ z.M) (Y : ℤ × ℤ) (d : ℕ) (emp : ∀ e, e < 6 → ∀ s ∈ fine Y e, s ∉ K₀ → s ∉ z.M) :
    ∃ C : List ℕ, C ∈ [0, 1, 2, 4, 5].sublists ∧ (∀ b ∈ C, ∀ s ∈ fine Y ((d + b) % 6), s ∈ z.M) ∧ (∀ b, b < 6 → b ≠ 3 → b ∉ C → ∀ s ∈ fine Y ((d + b) % 6), s ∉ z.M) ∧ ((∀ e, e < 6 → ∀ s ∈ fine Y e, s ∉ K₀) → C = []) := by
  classical
  have m6 : ∀ x : ℕ, x % 6 < 6 := fun x => Nat.mod_lt _ (by norm_num)
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Prop, ∀ b, P b ↔ ∀ s ∈ fine Y ((d + b) % 6), s ∈ K₀ := ⟨_, fun _ => Iff.rfl⟩
  refine ⟨[0, 1, 2, 4, 5].filter fun b => decide (P b), List.mem_sublists.2 List.filter_sublist, fun b h s q => ?_, fun b b6 b3 h s q m => ?_, fun off => ?_⟩
  · exact inK s ((hP b).1 (of_decide_eq_true (List.mem_filter.1 h).2) s q)
  · by_cases c : s ∈ K₀
    · refine h (List.mem_filter.2 ⟨?_, decide_eq_true ((hP b).2 (hK.2 _ _ (m6 _) s q c))⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    · exact emp _ (m6 _) s q c m
  · refine List.filter_eq_nil_iff.2 fun b _ h => ?_
    have t : Win.stp (org Y ((d + b) % 6) 0) ((d + b) % 6) ∈ fine Y ((d + b) % 6) := by simp [fine]
    exact off _ (m6 _) _ t ((hP b).1 (of_decide_eq_true h) _ t)

/-- **The windows of the first edge of a unit** -/
theorem FitsIn.first_around (F : FitsIn Ω K₀ B z) (hF : B.Fine) (co : z.Coarse) (hK : WholeK K₀) (inK : ∀ s ∈ K₀, s ∈ z.M) {len i : ℕ} (W : UnitAway Ω K₀ B len) (i3 : i < 3) :
    ∃ A C H, Fronts A H ∧ C ∈ [0, 1, 2, 4, 5].sublists ∧ ((∀ e, e < 6 → ∀ s ∈ fine (B.Γ.p (B.o + 1)) e, s ∉ K₀) → C = []) ∧ Around (z.cuts (B.steps i)) (B.Γ.p B.o) (dir6 (B.Γ.D B.o)) i A C H := by
  obtain ⟨A, H, h, no, inA, only⟩ := F.at_front hF W.front.1 W.front.2 W.off W.left
  have n1 : B.Γ.p (B.o + 1) ∈ Ω := by rw [next_eq]; exact W.front.2 _ (dir6_lt _)
  obtain ⟨C, c1, c2, c3, c4⟩ := pick_C hK inK (B.Γ.p (B.o + 1)) (dir6 (B.Γ.D B.o)) (F.empty_next hF n1 W.next)
  refine ⟨A, C, H, h, c1, c4, ?_⟩
  rw [next_eq] at c2 c3
  exact around_of (fun s => steps_first i3) (dir6_lt _) co no inA c2 only c3

/-- **The windows of the second edge, or of the overshoot** -/
theorem FitsIn.second_around (F : FitsIn Ω K₀ B z) (hF : B.Fine) (co : z.Coarse) (hK : WholeK K₀) (inK : ∀ s ∈ K₀, s ∈ z.M) {len j : ℕ} (l3 : 3 < len) (o2 : B.o + 1 < B.n) (W : UnitAway Ω K₀ B len) (j3 : j < 3) :
    ∃ C, C ∈ [0, 1, 2, 4, 5].sublists ∧ ((∀ e, e < 6 → ∀ s ∈ fine (B.Γ.fin B.o) e, s ∉ K₀) → C = []) ∧ Around (z.cuts (B.steps (3 + j))) (B.Γ.p (B.o + 1)) (dir6 (B.Γ.D B.o)) j [3] C [] := by
  have d6 := dir6_lt (B.Γ.D B.o)
  have m6 : ∀ x : ℕ, x % 6 < 6 := fun x => Nat.mod_lt _ (by norm_num)
  have n1 : B.Γ.p (B.o + 1) ∈ Ω := by rw [next_eq]; exact W.front.2 _ d6
  have f1 : B.Γ.fin B.o ∈ Ω := by rw [fin_eq]; exact W.next _ d6
  have E1 := F.empty_next hF n1 W.next
  have E2 := F.empty_far hF o2 f1 (W.far l3) (W.tip l3)
  obtain ⟨C, c1, c2, c3, c4⟩ := pick_C hK inK (B.Γ.fin B.o) (dir6 (B.Γ.D B.o)) E2
  refine ⟨C, c1, c4, ?_⟩
  rw [fin_eq] at c2 c3
  -- the state after the first edge
  have far : ∀ e, e < 6 → ∀ s ∈ fine (B.Γ.p (B.o + 1)) ((dir6 (B.Γ.D B.o) + e) % 6), e ≠ 3 → s ∉ fine (B.Γ.p B.o) (dir6 (B.Γ.D B.o)) := fun e e6 s h e3 => by
    rw [next_eq] at h; exact off_own' d6 h e6 e3
  refine around_of (z := ⟨z.U, z.M ∪ {s | s ∈ fine (B.Γ.p B.o) (dir6 (B.Γ.D B.o))}⟩) (fun s => steps_second j3) d6 ?_ ?_ ?_ ?_ ?_ ?_
  · rintro s (h | h)
    exacts [co s h, ⟨_, _, d6, h⟩]
  · rintro s h (m | m)
    · exact E1 _ d6 s h (W.off' l3 _ d6 s h) m
    · exact far 0 (by omega) s (by rwa [add_zero, Nat.mod_eq_of_lt d6]) (by omega) m
  · intro a ha s h
    obtain rfl : a = 3 := by simpa using ha
    rw [next_eq] at h; exact Or.inr (fine_back d6 s h)
  · exact fun b hb s h => Or.inl (c2 b hb s h)
  · rintro a a1 a6 a2 - s h (m | m)
    · exact E1 _ (m6 _) s h (W.off' l3 _ (m6 _) s h) m
    · exact far a a6 s h (by simpa using a2) m
  · rintro b b6 b3 hb s h (m | m)
    · exact c3 b b6 b3 hb s h m
    · rw [next_eq] at h
      rcases fine_ends (m6 _) d6 h m with ⟨e, -⟩ | ⟨e, -⟩
      · rw [add_assoc] at e; exact U_two _ d6 (by simpa using e)
      · exact U_ne _ d6 (by simpa using e)

theorem stepAt_first {i : ℕ} (i3 : i < 3) : B.stepAt i = (org (B.Γ.p B.o) (dir6 (B.Γ.D B.o)) i, dir6 (B.Γ.D B.o)) := by
  unfold Board.stepAt; rw [if_pos (by omega), add_zero, Nat.mod_eq_of_lt i3]
theorem stepAt_second {j : ℕ} (j3 : j < 3) : B.stepAt (3 + j) = (org (B.Γ.p (B.o + 1)) (dir6 (B.Γ.D B.o)) j, dir6 (B.Γ.D B.o)) := by
  unfold Board.stepAt; rw [if_neg (by omega), ← B.Γ.step B.o B.o_lt, show (3 + j) % 3 = j by omega]

/-- **Every try of a unit that begins off `K'` has a window of Lemma 9.2** -/
theorem front_wide (F : FitsIn Ω K₀ B z) (hF : B.Fine) (co : z.Coarse) (hK : WholeK K₀) (inK : ∀ s ∈ K₀, s ∈ z.M) {len : ℕ} (l6 : len ≤ 6) (o2 : 3 < len → B.o + 1 < B.n) (W : UnitAway Ω K₀ B len) :
    ∀ i, i < len → ∃ A C j, LooksWideW A C j (z.cuts (B.steps i)) (B.stepAt i) := fun i hi => by
  by_cases c : i < 3
  · obtain ⟨A, C, H, h, c1, -, r⟩ := F.first_around hF co hK inK W c
    exact ⟨A, C, i, by rw [stepAt_first c]; exact r.wideW (dir6_lt _) c h.shield (h.ok c1 c)⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = 3 + j := ⟨i - 3, by omega⟩
    obtain ⟨C, c1, -, r⟩ := F.second_around hF co hK inK (by omega) (o2 (by omega)) W (j := j) (by omega)
    exact ⟨[3], C, j, by rw [stepAt_second (by omega)]; exact r.wideW (dir6_lt _) (by omega) (Or.inl rfl) (Fronts.ok (A := [3]) (H := []) (Or.inl ⟨rfl, rfl⟩) c1 (by omega))⟩

/-- **one of the seven, if the edge ends off `K'` too** -/
theorem front_seven (F : FitsIn Ω K₀ B z) (hF : B.Fine) (co : z.Coarse) (hK : WholeK K₀) (inK : ∀ s ∈ K₀, s ∈ z.M) {len : ℕ} (l6 : len ≤ 6) (o2 : 3 < len → B.o + 1 < B.n) (W : UnitAway Ω K₀ B len)
    (e1 : ∀ e, e < 6 → ∀ s ∈ fine (B.Γ.p (B.o + 1)) e, s ∉ K₀) (e2 : 3 < len → ∀ e, e < 6 → ∀ s ∈ fine (B.Γ.fin B.o) e, s ∉ K₀) :
    ∀ i, i < len → ∃ k, LooksW k (z.cuts (B.steps i)) (B.stepAt i) ∧ (3 ≤ i → k = 0) ∧ (i < 3 → k = 0 ∨ k = i + 1 ∨ k = i + 4) := fun i hi => by
  by_cases c : i < 3
  · obtain ⟨A, C, H, h, -, c4, r⟩ := F.first_around hF co hK inK W c
    rw [c4 e1] at r
    rw [stepAt_first c]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, r.line (dir6_lt _) c, fun _ => rfl, fun _ => Or.inl rfl⟩
    · have r' : Around (z.cuts (B.steps i)) (B.Γ.p B.o) (dir6 (B.Γ.D B.o)) i [4, 1] [] [2, 3] :=
        ⟨r.coarse, r.own, r.rest, fun a ha => r.inA a (by simpa [or_comm] using ha), r.inB, fun a a1 a6 h => r.onlyO a a1 a6 (by simpa [and_comm, or_comm] using h), r.onlyB⟩
      exact ⟨i + 1, r'.corner120 (dir6_lt _) c, fun h => absurd h (by omega), fun _ => Or.inr (Or.inl rfl)⟩
    · exact ⟨i + 1, r.corner60 (dir6_lt _) c, fun h => absurd h (by omega), fun _ => Or.inr (Or.inl rfl)⟩
    · exact ⟨i + 4, r.cornerW (dir6_lt _) c, fun h => absurd h (by omega), fun _ => Or.inr (Or.inr rfl)⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = 3 + j := ⟨i - 3, by omega⟩
    obtain ⟨C, -, c4, r⟩ := F.second_around hF co hK inK (by omega) (o2 (by omega)) W (j := j) (by omega)
    rw [c4 (e2 (by omega))] at r
    exact ⟨0, by rw [stepAt_second (by omega)]; exact r.line (dir6_lt _) (by omega), fun _ => rfl, fun h => Or.inl rfl⟩

end KagomeFront

#print axioms KagomeFront.front_wide
#print axioms KagomeFront.front_seven
