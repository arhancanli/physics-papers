/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Moves5
import KagomeFront.Side
import KagomeFront.Reduce

/-! # Lemma 7.4 between two boards

`VirtualPlan.legal`: Lemma 7.4 for the first plan `N` in the form of Lemma 7.2 (behind its last node on the chain); what is still asked of `N`: `stub`, `own` (no end of an older line at a left corner, and not
the tip at the start), `rim` (only for a start at the front itself) and that it is short.  `Full.tips_free`, `Full.over_alive`: the last plan has no overshoot at a node of the new path, at a reached dead node or
at the end of an older line; this is the hypothesis `TipsFree` for the new board.  `St.strokes`, `Strokes.of_dirs`: the lengths of the rays. -/

namespace KagomeFront

open Cost

variable {n a o σ m y : ℕ} {P : Walk n} {g : ℤ} {w : Walk m} {Dead : ℤ × ℤ → Prop}

theorem St.strokes (C : Chain P g a o) (S : St P g a o σ w y) : ∃ l, Strokes w y (w.D y) l := by
  have key : ∀ N s, y ≤ s → s < m → m - s ≤ N → ∃ l, Strokes w s (w.D s) l := by
    intro N
    induction N with
    | zero => intro s _ h2 h3; omega
    | succ N ih =>
      intro s h1 h2 h3
      obtain ⟨j, R, -⟩ := S.ray C h1 h2 (Or.inl rfl)
      have r1 := R.lt
      have all : ∀ r, s ≤ r → r < s + (j - s) → w.D r = w.D s := fun r a1 a2 => by
        rcases Nat.eq_or_lt_of_le a1 with e | e
        · rw [e]
        · exact R.dir r e (by omega)
      rcases R.corner with ⟨c1, c2⟩ | ⟨c1, -⟩
      · obtain ⟨l, hl⟩ := ih j (by omega) c1 (by omega)
        refine ⟨(j - s) :: l, by omega, all, ?_⟩
        rw [show s + (j - s) = j by omega, ← c2]; exact hl
      · refine ⟨[j - s], by omega, all, ?_⟩
        change s + (j - s) = m; omega
  exact key _ y le_rfl S.lt le_rfl

/-- rays given by the list `dirs` of the boards and pictures -/
theorem Strokes.of_dirs {l : List ℕ} : ∀ {s : ℕ} {d : ℤ}, (∀ q ∈ l, 1 ≤ q) → s + l.sum = m → (∀ t, t < l.sum → w.D (s + t) = (dirs d l).getD t 0) → Strokes w s d l := by
  induction l with
  | nil => intro s d _ h _; change s = m; simpa using h
  | cons q l ih =>
    intro s d h1 h2 h3
    rw [List.sum_cons] at h2 h3
    have len : (List.replicate q d).length = q := List.length_replicate
    refine ⟨h1 q List.mem_cons_self, fun r r1 r2 => ?_, ih (fun p hp => h1 p (List.mem_cons_of_mem _ hp)) (by omega) (fun t ht => ?_)⟩
    · have := h3 (r - s) (by omega)
      rw [show s + (r - s) = r by omega] at this
      rw [this]
      change (List.replicate q d ++ dirs (d - 1) l).getD (r - s) 0 = d
      rw [List.getD_append _ _ _ _ (by rw [len]; omega)]
      simp [List.getD, List.getElem?_replicate, show r - s < q by omega]
    · have := h3 (q + t) (by omega)
      rw [show s + q + t = s + (q + t) by omega, this]
      change (List.replicate q d ++ dirs (d - 1) l).getD (q + t) 0 = _
      rw [List.getD_append_right _ _ _ _ (by rw [len]; omega), len, Nat.add_sub_cancel_left]

theorem Cost.Rel.start {wt : List ℕ} {c : ℕ} {x : Fin 6} {Λ : ℕ} {r : List ℕ} (ex : ℕ) (h : plan wt x Λ r ≤ c) (h1 : 1 ≤ Λ) (h2 : x.val = 1 → 2 ≤ Λ) (h3 : ∀ q ∈ r, 2 ≤ q) :
    Rel wt c x ex ((Λ + ex) :: r) := ⟨x, Λ, r, 0, h, h1, h2, h3, Or.inl ⟨rfl, rfl⟩⟩

namespace Full

/-- **The overshoots of the last plan do not end on the new path.** -/
theorem tips_free (L : Lost P g a o Dead) (F : Full P g a o Dead σ w y) (cl : Clean P a o w y) {k : ℕ} (h1 : y ≤ k) (h2 : k + 1 < m) (h3 : w.D (k + 1) = w.D k - 1) :
    ∀ i, i ≤ m → w.p i ≠ w.p (k + 1) + u (w.D k) := by
  have C := L.toChain; have S := F.toSt
  intro i hi e
  rcases Nat.lt_or_ge i y with h | h
  · refine (cl (k + 1)).2 ⟨by omega, h2, by rw [Nat.add_sub_cancel]; exact h3, Or.inl ⟨i, by have := S.y_le; omega, ?_⟩⟩
    rw [Nat.add_sub_cancel, ← e]; exact (S.same_p i h.le).symm
  · refine S.beside_off C (r := k + 1) (d := w.D (k + 1)) (by omega) h2 (Or.inl rfl) (fun h => S.right _ (by omega) h) h hi ?_
    rw [e, w.step (k + 1) h2, (u_mid _ _).1, show w.D (k + 1) + 1 = w.D k by omega]

/-- they do not end at a reached dead node, and not at the end of an older line of the chain -/
theorem over_alive (L : Lost P g a o Dead) (F : Full P g a o Dead σ w y) (cl : Clean P a o w y) {k : ℕ} (h1 : y ≤ k) (h2 : k + 1 < m) (h3 : w.D (k + 1) = w.D k - 1) :
    ¬ Reach P o Dead (w.p (k + 1) + u (w.D k)) ∧ ∀ κ, a ≤ κ → κ + 1 ≤ o → (P.D κ < P.D (κ + 1) ∨ P.D (κ + 1) = P.D κ - 1) → w.p (k + 1) + u (w.D k) ≠ P.fin κ := by
  constructor
  · refine F.beside_alive L h1 (by omega) (fun _ => by omega) (by omega) (fun i hi e => ?_)
    exact (cl (k + 1)).2 ⟨by omega, h2, by rw [Nat.add_sub_cancel]; exact h3, Or.inl ⟨i, hi, by rw [Nat.add_sub_cancel]; exact e⟩⟩
  · intro κ k1 k2 k3 e
    rcases k3 with k3 | k3
    · exact F.stub_beside L k1 k2 k3 h1 (by omega) (fun _ => by omega) (by omega) e.symm
    · exact (cl (k + 1)).2 ⟨by omega, h2, by rw [Nat.add_sub_cancel]; exact h3, Or.inr ⟨κ, k1, k2, k3, by rw [Nat.add_sub_cancel]; exact e⟩⟩

end Full

namespace VirtualPlan

variable {n₁ n₂ : ℕ} (f : VirtualPlan g n₁ n₂ y o)

/-- the virtual plan of Lemma 7.2 behind its last node on the chain, in the form that the procedure keeps -/
theorem full (hR : f.RightN) (L : Lost f.v g a o Dead) (ay : a < y) (short : (n₂ : ℤ) - y + advance g (f.v.p a) + σ < advance g (f.v.p n₁))
    (alive : ∀ j, y < j → j ≤ n₂ → ¬ Reach f.v o Dead (f.w.p j))
    (rim : y = o → ∀ e, Dead (f.v.p o + u e) → (∃ i, i ≤ o ∧ f.v.p i = f.v.p o + u e) ∨ ∃ e', u e' = u e ∧ -2 ≤ e' - f.v.D (o - 1) ∧ e' - f.v.D (o - 1) ≤ 2 ∧ e' < f.w.D o)
    (stub : ∀ k, a ≤ k → k + 1 ≤ o → f.v.D k < f.v.D (k + 1) → ∀ j, y < j → j ≤ n₂ → f.w.p j ≠ f.v.fin k)
    (own : f.v.D (y - 1) < f.w.D y → f.v.D y = f.v.D (y - 1) - 1 → ∀ j, y < j → j ≤ n₂ → f.w.p j ≠ f.v.fin (y - 1)) : Full f.v g a o Dead σ f.w y := by
  have lt := f.lt_w
  have yo := f.y_le
  have on := f.o_lt
  have left : f.v.D y < f.w.D y := by
    refine f.leaves_to_the_left fun h => ?_
    rcases Nat.lt_or_ge y o with h' | h'
    · exact f.last_contact (y + 1) (y + 1) (by omega) (by omega) (by omega) h.symm
    · have yo' : y = o := by omega
      refine alive (y + 1) (by omega) (by omega) ?_
      have e : f.v.p y + u (f.v.D y) = f.v.p o + u (f.v.D o) := congrArg (fun i => f.v.p i + u (f.v.D i)) yo'
      rw [h, f.v.step y (by omega), e]; exact Reach.first _ L.one
  exact ⟨⟨ay, yo, lt, f.same_p, f.same_D, left, f.last_contact, hR, fun k hk => f.counted_direction hk, f.only_end, f.same_target, short, f.end_moves_left⟩, alive, rim, stub, own⟩

end VirtualPlan

end KagomeFront
