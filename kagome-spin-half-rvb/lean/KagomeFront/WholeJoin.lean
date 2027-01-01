/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Use
import KagomeFront.Base
import KagomeFront.Spiral

/-! # The new plan and the usable rest are one path

`joined_free`: `joining_plan` without its hypothesis `behind` (no node of the new plan lies on or beyond the target line), which no finite list can give.  Proof: prolong the last ray of the old plan by so many
edges that the new plan is behind the new target line; the prolonged path is still simple, so the lemma applies to it.  Then the counted directions are the assigned ones, and the first node of the new plan on the old
target line would be entered with the direction `g` or `g - 1` (`end_sheet`); but the directions of a plan that joins an earlier ray are at least `g + 1`. -/

namespace KagomeFront

/-- the first `c` edges of a walk -/
def Walk.upTo {n : ℕ} (w : Walk n) (c : ℕ) (hc : c ≤ n) : Walk c where
  p := w.p
  D := w.D
  step i h := w.step i (by omega)
  simple i j h1 h2 := w.simple i j h1 (by omega)
  turn i h := w.turn i (by omega)

namespace Setting

variable {n₁ a o : ℕ} {g : ℤ} {F : List ℤ}

/-- the last ray of the old plan, longer by `M` edges -/
theorem exists_long (S : Setting n₁ a o g F) (strict : ∀ i, i < n₁ → advance g (S.Γ.p i) < advance g (S.Γ.p n₁)) (lastD : ∀ k, k + 1 = n₁ → S.Γ.D k = g) (M : ℕ) :
    ∃ S' : Setting (n₁ + M) a o g F, (∀ i, i ≤ n₁ → S'.Γ.p i = S.Γ.p i) ∧ (∀ t : ℕ, S'.Γ.p (n₁ + t) = S.Γ.p n₁ + ku t g) ∧ (∀ i, i < n₁ → S'.Γ.D i = S.Γ.D i) ∧ ∀ i, n₁ ≤ i → S'.Γ.D i = g := by
  have e1 := S.a_pos
  have e2 := S.a_le
  have e3 := S.fits_in
  have e4 := S.posF
  obtain ⟨v, v1, v2, v3, v4⟩ := S.Γ.exists_prolong (i := 0) (c := n₁) M (e := g) (by omega) (by omega) (by rw [show 0 + n₁ - 1 = n₁ - 1 by omega, lastD (n₁ - 1) (by omega)]; omega) (fun m hm t ht c => by
    have a1 := strict m hm
    rw [zero_add, zero_add] at c
    rw [c, (adv_ku_self g _ t).1] at a1; omega)
  simp only [zero_add] at v1 v2 v3
  have up : ∀ t : ℕ, advance g (v.p (n₁ + t)) = advance g (S.Γ.p n₁) + t := fun t => by rw [v2, (adv_ku_self g _ t).1]
  refine ⟨{ Γ := v, a_pos := e1, a_le := e2, front := by rw [v1 o (by omega)]; exact S.front, known := fun t ht => by rw [v3 (o + t) (by omega)]; exact S.known t ht, fits_in := by omega
            posF := e4, rightF := ?_, base := ?_, target := ?_ }, v1, v2, v3, v4⟩
  · intro k h1 h2
    rcases Nat.lt_trichotomy (k + 1) n₁ with h | h | h
    · rw [v3 _ h, v3 k (by omega)]; exact S.rightF k h1 h
    · left; rw [v4 (k + 1) (by omega), v3 k (by omega), lastD k h]
    · left; rw [v4 _ (by omega), v4 _ (by omega)]
  · intro i hi
    rw [v1 0 (by omega)]
    rcases le_or_gt i n₁ with h | h
    · rw [v1 i h]; exact S.base i h
    · obtain ⟨t, rfl⟩ : ∃ t, i = n₁ + t := ⟨i - n₁, by omega⟩
      rw [up]; have := S.base n₁ le_rfl; omega
  · intro i hi
    rw [up M]
    rcases le_or_gt i n₁ with h | h
    · rw [v1 i h]; have := S.target i h; omega
    · obtain ⟨t, rfl⟩ : ∃ t, i = n₁ + t := ⟨i - n₁, by omega⟩
      rw [up]; omega

/-- the plan `Q, ds` and the rest of the old plan are one path: node `s` of the new plan is its last contact with the chain (node `A + 1`); behind it the plan meets `Γ` only on the known rays of `F`, leaves the
chain to the left with the counted direction equal to the assigned one, no overshoot of the rest ends on it and none of its overshoots on the rest, and it stays behind the target line -/
abbrev JoinedAt (S : Setting n₁ a o g F) (Q : ℤ × ℤ) (ds : List ℤ) (s A : ℕ) : Prop :=
    (s < ds.length ∧ a ≤ A + 1 ∧ A + 1 ≤ o ∧ S.Γ.p (A + 1) = node Q ds s ∧
      (∀ t, s < t → t ≤ ds.length → ∀ i, i ≤ n₁ → node Q ds t = S.Γ.p i → o < i ∧ i ≤ o + F.length) ∧
      (node Q ds (s + 1) ≠ S.Γ.p (A + 1 + 1) → S.Γ.D (A + 1) < ds.getD s 0 ∧ ds.getD s 0 ≤ S.Γ.D A + 2) ∧
      (∀ k, o + F.length ≤ k + 1 → k + 1 < n₁ → S.Γ.D (k + 1) = S.Γ.D k - 1 → ∀ t, s < t → t ≤ ds.length → node Q ds t ≠ S.Γ.p (k + 1) + u (S.Γ.D k)) ∧
      (∀ t, s ≤ t → t + 1 < ds.length → ds.getD (t + 1) 0 = ds.getD t 0 - 1 → ∀ i, o + F.length < i → i ≤ n₁ → S.Γ.p i ≠ node Q ds (t + 1) + u (ds.getD t 0))) ∧
      ∀ t, s ≤ t → t ≤ ds.length → advance g (node Q ds t) < advance g (S.Γ.p n₁)

/-- **A plan that joins `F`, wherever the target line is.**  As `joining_plan`; in addition no node behind the last contact lies on or beyond the target line. -/
theorem joined_free {N ds : List ℤ} {P Q : ℤ × ℤ} {d : ℤ} (h : Fits false F P N) (hd : N.getD 0 0 = d) (S : Setting n₁ a o g F) (more : o + F.length < n₁) (st : S.Starts P d N Q ds) (cl : S.Clear P N)
    (strict : ∀ i, i < n₁ → advance g (S.Γ.p i) < advance g (S.Γ.p n₁)) (lastD : ∀ k, k + 1 = n₁ → S.Γ.D k = g) (low : ∀ t, t < N.length → g + 1 ≤ N.getD t 0)
    (tips : ∀ k, o ≤ k → k + 1 < n₁ → S.Γ.D (k + 1) = S.Γ.D k - 1 → ∀ i, i ≤ n₁ → S.Γ.p i ≠ S.Γ.p (k + 1) + u (S.Γ.D k)) :
    ∃ s A, S.JoinedAt Q ds s A := by
  have pF := S.posF
  have ap := S.a_pos
  have al := S.a_le
  have hN := h.posN
  obtain ⟨M, hM, M2⟩ : ∃ M : ℕ, advance g P + N.length + 2 ≤ advance g (S.Γ.p n₁) + M ∧ 2 ≤ M :=
    ⟨(advance g P + N.length + 2 - advance g (S.Γ.p n₁)).toNat + 2, by push_cast; omega, by omega⟩
  obtain ⟨S', p1, p2, D1, D2⟩ := S.exists_long strict lastD M
  have up : ∀ t : ℕ, advance g (S'.Γ.p (n₁ + t)) = advance g (S.Γ.p n₁) + t := fun t => by rw [p2, (adv_ku_self g _ t).1]
  have st' : S'.Starts P d N Q ds := by
    rcases st with ⟨q1, q2, i, i1, i2, i3⟩ | ⟨q1, q2, ⟨i, i1, i2, i3⟩, q4⟩
    · exact Or.inl ⟨q1, q2, i, i1, i2, by rw [p1 i (by omega)]; exact i3⟩
    · refine Or.inr ⟨q1, q2, ⟨i, i1, i2, by rw [p1 i (by omega)]; exact i3⟩, fun j hj => ?_⟩
      rcases Nat.lt_or_ge n₁ j with c | c
      · obtain ⟨t, rfl⟩ : ∃ t, j = n₁ + t := ⟨j - n₁, by omega⟩
        intro z
        have z1 := congrArg (advance g) z
        rw [up, q1, advance_add, ← i3] at z1
        have := strict i (by omega)
        have := (adv_unit_le g d).2
        omega
      · rw [p1 j c]; exact q4 j c
  have cl' : S'.Clear P N := fun t ht => by
    obtain ⟨c1, c2⟩ := cl t ht
    exact ⟨fun i hi => by rw [p1 i (by omega)]; exact c1 i hi, by rw [p1 0 (by omega)]; exact c2⟩
  have beh : ∀ t, t ≤ N.length → advance g (node P N t) < advance g (S'.Γ.p (n₁ + M)) := fun t ht => by
    have := edges_needed g P N 0 t (by omega)
    rw [zero_add, node_zero] at this
    rw [up]; omega
  have far' : ∀ i, i ≤ o → advance g (S'.Γ.p i) + 1 < advance g (S'.Γ.p (n₁ + M)) := fun i hi => by
    rw [p1 i (by omega), up]; have := strict i (by omega); omega
  have tips' : ∀ k, o ≤ k → k + 1 < n₁ + M → S'.Γ.D (k + 1) = S'.Γ.D k - 1 → ∀ i, i ≤ n₁ + M → S'.Γ.p i ≠ S'.Γ.p (k + 1) + u (S'.Γ.D k) := by
    intro k k1 k2 k3 i hi
    have kn : k + 1 < n₁ := by
      by_contra c
      rw [D2 (k + 1) (by omega)] at k3
      rcases Nat.lt_or_ge k n₁ with c' | c'
      · rw [D1 k c', lastD k (by omega)] at k3; omega
      · rw [D2 k c'] at k3; omega
    rw [D1 _ kn, D1 k (by omega)] at k3
    rw [p1 (k + 1) (by omega), D1 k (by omega)]
    rcases Nat.lt_or_ge n₁ i with c | c
    · obtain ⟨t, rfl⟩ : ∃ t, i = n₁ + t := ⟨i - n₁, by omega⟩
      intro z
      have z1 := congrArg (advance g) z
      rw [up, advance_add] at z1
      have := strict (k + 1) kn
      have := (adv_unit_le g (S.Γ.D k)).2
      omega
    · rw [p1 i c]; exact tips k k1 kn k3 i c
  obtain ⟨s, A, j1, j2, j3, j4, j5, j6, j7, j8⟩ := joining_plan h hd S' (by omega) st' cl' far' beh tips'
  obtain ⟨e1, e2, e3⟩ := S'.ds_end hN st'
  have beh' : ∀ t, t ≤ ds.length → advance g (node Q ds t) < advance g (S'.Γ.p (n₁ + M)) := by
    intro t ht
    rcases e3 t ht with ⟨t', a1, a2, -⟩ | ⟨a1, -, -⟩
    · rw [a2]; exact beh t' a1
    · rw [a1]
      rcases st' with ⟨q1, -, i, -, b2, b3⟩ | ⟨-, -, ⟨i, -, b2, b3⟩, -⟩
      · rw [q1, ← b3]; have := far' i b2; omega
      · rw [← b3]; have := far' i b2; omega
  obtain ⟨s₁, A₁, h1, h2, h3, h4, f, fv, -, w1, w2, w3⟩ := S'.joins (S'.newPlan h hd st' cl') (by omega) (by rw [e1]; exact h.arrive rfl) (by rw [e2]; exact h.same) beh'
  have lowd : ∀ t, t < ds.length → g + 1 ≤ ds.getD t 0 := by
    intro t ht
    rcases st with ⟨-, q2, -⟩ | ⟨-, q2, -⟩
    · rw [q2] at ht ⊢; exact low t ht
    · rw [q2] at ht ⊢
      cases t with
      | zero => rw [List.getD_cons_zero, ← hd]; exact low 0 hN
      | succ t => rw [List.getD_cons_succ]; exact low t (by simpa using ht)
  refine ⟨s, A, ⟨j1, j2, j3, by rw [← p1 (A + 1) (by omega)]; exact j4, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t a1 a2 i a3 a4; exact j5 t a1 a2 i (by omega) (by rw [p1 i a3]; exact a4)
  · intro hne
    rw [p1 (A + 1 + 1) (by omega), D1 (A + 1) (by omega), D1 A (by omega)] at j6
    exact j6 hne
  · intro k a1 a2 a3 t a4 a5
    have := j7 k a1 (by omega) (by rw [D1 _ a2, D1 k (by omega)]; exact a3) t a4 a5
    rwa [p1 _ (by omega), D1 k (by omega)] at this
  · intro t a1 a2 a3 i a4 a5
    have := j8 t a1 a2 a3 i a4 (by omega)
    rwa [p1 i a5] at this
  · intro t a1 a2
    by_contra c
    have s1 : s₁ ≤ s := by
      by_contra c'
      have := j5 s₁ (by omega) h1.le (A₁ + 1) (by omega) h4.symm
      omega
    have ex : ∃ j, advance g (S.Γ.p n₁) ≤ advance g (node Q ds (s₁ + j)) := ⟨t - s₁, by rw [show s₁ + (t - s₁) = t by omega]; omega⟩
    obtain ⟨j, J1, J2⟩ : ∃ j, advance g (S.Γ.p n₁) ≤ advance g (node Q ds (s₁ + j)) ∧ ∀ i, i < j → ¬ advance g (S.Γ.p n₁) ≤ advance g (node Q ds (s₁ + i)) := by
      classical
      exact ⟨Nat.find ex, Nat.find_spec ex, fun i hi => Nat.find_min ex hi⟩
    have jt : j ≤ t - s₁ := by
      by_contra c'
      exact J2 (t - s₁) (by omega) (by rw [show s₁ + (t - s₁) = t by omega]; omega)
    have j0 : j ≠ 0 := by
      rintro rfl
      rw [add_zero, ← h4, p1 _ (by omega)] at J1
      have := strict (A₁ + 1) (by omega); omega
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have J3 := J2 j' (by omega)
    have wp : ∀ m, m ≤ A₁ + 1 → f.w.p (A₁ + 1 - m) = S'.Γ.p (A₁ + 1 - m) := by
      intro m
      induction m with
      | zero => intro _; rw [Nat.sub_zero]; have := f.start; rw [fv] at this; exact this
      | succ m ih =>
        intro hm
        have q1 := f.w.step (A₁ + 1 - (m + 1)) (by omega)
        have q2 := S'.Γ.step (A₁ + 1 - (m + 1)) (by omega)
        rw [show A₁ + 1 - (m + 1) + 1 = A₁ + 1 - m by omega] at q1 q2
        rw [ih (by omega), q2, w3 _ (by omega)] at q1
        exact (add_right_cancel q1).symm
    have wq : ∀ i, i ≤ A₁ + 1 → f.w.p i = S.Γ.p i := fun i hi => by
      have := wp (A₁ + 1 - i) (by omega)
      rw [show A₁ + 1 - (A₁ + 1 - i) = i by omega] at this
      rw [this, p1 i (by omega)]
    have len : A₁ + 1 + (j' + 1) ≤ A₁ + 1 + (ds.length - s₁) := by omega
    have lo : ∀ i, i ≤ A₁ + 1 + (j' + 1) → advance g (f.w.p 0) ≤ advance g (f.w.p i) := by
      intro i hi
      rw [wq 0 (by omega)]
      rcases le_or_gt i (A₁ + 1) with c' | c'
      · rw [wq i c']; exact S.base i (by omega)
      · have := f.base_w i (by omega) (by omega)
        rwa [fv, p1 0 (by omega)] at this
    have hi' : ∀ i, i ≤ A₁ + 1 + (j' + 1) → advance g (f.w.p i) ≤ advance g (f.w.p (A₁ + 1 + (j' + 1))) := by
      intro i hi
      rw [w1 (j' + 1)]
      rcases le_or_gt i (A₁ + 1) with c' | c'
      · rw [wq i c']; have := strict i (by omega); omega
      · obtain ⟨m, rfl⟩ : ∃ m, i = A₁ + 1 + m := ⟨i - (A₁ + 1), by omega⟩
        rw [w1 m]
        rcases Nat.lt_or_ge m (j' + 1) with c2 | c2
        · have := J2 m c2; omega
        · rw [show m = j' + 1 by omega]
    obtain ⟨Θ, L⟩ := (f.w.upTo _ len).exists_lift
    have z := end_sheet (f.w.upTo _ len) L g lo hi' (A₁ + 1 + j') (by omega)
    have l1 : Θ (A₁ + 1 + j') (A₁ + 1 + (j' + 1)) = 2 * f.w.D (A₁ + 1 + j') := L.1 _ (by omega)
    have d0 : (f.w.upTo _ len).D 0 = S.Γ.D 0 := by change f.w.D 0 = _; rw [w3 0 (by omega), D1 0 (by omega)]
    obtain ⟨Θ₂, L₂⟩ := S.Γ.exists_lift
    have z2 := end_sheet S.Γ L₂ g S.base S.target (n₁ - 1) (by omega)
    have l2 := L₂.1 (n₁ - 1) (by omega)
    rw [show n₁ - 1 + 1 = n₁ by omega, lastD (n₁ - 1) (by omega)] at l2
    rw [l1, d0] at z
    rw [l2] at z2
    have lw := lowd (s₁ + j') (by omega)
    rw [← w2 j'] at lw
    have stp : advance g (f.w.p (A₁ + 1 + j' + 1)) = advance g (f.w.p (A₁ + 1 + j')) + advance g (u (f.w.D (A₁ + 1 + j'))) := by rw [f.w.step _ (by omega), advance_add]
    rw [show A₁ + 1 + j' + 1 = A₁ + 1 + (j' + 1) by omega, w1 (j' + 1), w1 j'] at stp
    generalize f.w.D (A₁ + 1 + j') = e₀ at *
    have eg : e₀ = g + 1 := by omega
    have v0 := (adv_values (g + 1)).2.2.2.2
    rw [add_sub_cancel_right] at v0
    rw [eg] at stp
    have stp : advance g (node Q ds (s₁ + (j' + 1))) = advance g (node Q ds (s₁ + j')) + adv g (ux (g + 1)) (uy (g + 1)) := stp
    omega

end Setting

end KagomeFront
