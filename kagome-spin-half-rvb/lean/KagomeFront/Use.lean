/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Listed
import KagomeFront.Link
import KagomeFront.Overshoot

/-! # What the lemmas say about a listed plan, for every chain

`joining_plan`: a plan that joins `F` at the end of its known rays (Lemmas 8.2, 8.4).  `ending_plan`: a plan that ends on the target line (Lemma 7.2).
Hypotheses on the chain that no finite list can give, all visible in the statements: the base path is not met and nothing lies behind its beginning (`Setting.base`, `clear`);
the chain is at least eight steps before the target line; the tips of `F` and the tip at which `N` starts are not on `Γ`. -/

namespace KagomeFront

namespace Setting

variable {n₁ a o : ℕ} {g : ℤ} {F : List ℤ} (S : Setting n₁ a o g F)

/-- The two kinds of starts.  `Q`, `ds`: first node and directions; at a tip the overshoot is counted as the first edge. -/
def Starts (P : ℤ × ℤ) (d : ℤ) (N : List ℤ) (Q : ℤ × ℤ) (ds : List ℤ) : Prop :=
  (Q = P ∧ ds = N ∧ ∃ i, a ≤ i ∧ i ≤ o ∧ S.Γ.p i = P) ∨
  (P = Q + u d ∧ ds = d :: N ∧ (∃ i, a ≤ i ∧ i ≤ o ∧ S.Γ.p i = Q) ∧ ∀ i, i ≤ n₁ → S.Γ.p i ≠ P)

/-- the base path is not met by `N`, and no node of `N` is behind its beginning -/
def Clear (P : ℤ × ℤ) (N : List ℤ) : Prop :=
  ∀ t, t ≤ N.length → (∀ i, i < a → S.Γ.p i ≠ node P N t) ∧ advance g (S.Γ.p 0) ≤ advance g (node P N t)

theorem newPlan {last : Bool} {P Q : ℤ × ℤ} {d : ℤ} {N ds : List ℤ} (h : Fits last F P N) (hd : N.getD 0 0 = d) (st : S.Starts P d N Q ds) (cl : S.Clear P N) :
    NewPlan S Q ds := by
  rcases st with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1, h2⟩
  · exact S.start_left h h1 cl
  · exact S.start_tip h hd h1 h2 cl

theorem ds_end {P Q : ℤ × ℤ} {d : ℤ} {N ds : List ℤ} (hN : 0 < N.length) (st : S.Starts P d N Q ds) :
    node Q ds ds.length = node P N N.length ∧ ds.getD (ds.length - 1) 0 = N.getD (N.length - 1) 0 ∧
    ∀ t, t ≤ ds.length → (∃ t', t' ≤ N.length ∧ node Q ds t = node P N t' ∧ (t < ds.length → t' < N.length)) ∨ (node Q ds t = Q ∧ P = Q + u d ∧ t < ds.length) := by
  rcases st with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1, h2⟩
  · exact ⟨rfl, rfl, fun t ht => Or.inl ⟨t, ht, rfl, id⟩⟩
  · refine ⟨by simp [node], ?_, ?_⟩
    · obtain ⟨n, hn⟩ : ∃ n, N.length = n + 1 := ⟨N.length - 1, by omega⟩
      rw [List.length_cons, Nat.add_sub_cancel, hn]; simp
    · rintro (_ | t) ht
      · right; exact ⟨by simp, rfl, by simp⟩
      · left; simp only [List.length_cons] at ht ⊢; exact ⟨t, by omega, by simp [node], fun _ => by omega⟩

/-- What Lemma 8.2 says of a plan that joins `F` at the end of its known rays.  Behind its last contact `p (A+1)` with the chain it meets `Γ` only on the known rays of `F`;
it leaves the chain to the left, with the counted direction equal to the assigned one; no overshoot of the rest of `F` (or of the corner itself) ends on `N`, and none of `N` on this rest. -/
abbrev Joined (Q : ℤ × ℤ) (ds : List ℤ) : Prop :=
    ∃ s A, s < ds.length ∧ a ≤ A + 1 ∧ A + 1 ≤ o ∧ S.Γ.p (A + 1) = node Q ds s ∧
      (∀ t, s < t → t ≤ ds.length → ∀ i, i ≤ n₁ → node Q ds t = S.Γ.p i → o < i ∧ i ≤ o + F.length) ∧
      (node Q ds (s + 1) ≠ S.Γ.p (A + 1 + 1) → S.Γ.D (A + 1) < ds.getD s 0 ∧ ds.getD s 0 ≤ S.Γ.D A + 2) ∧
      (∀ k, o + F.length ≤ k + 1 → k + 1 < n₁ → S.Γ.D (k + 1) = S.Γ.D k - 1 → ∀ t, s < t → t ≤ ds.length → node Q ds t ≠ S.Γ.p (k + 1) + u (S.Γ.D k)) ∧
      (∀ t, s ≤ t → t + 1 < ds.length → ds.getD (t + 1) 0 = ds.getD t 0 - 1 → ∀ i, o + F.length < i → i ≤ n₁ → S.Γ.p i ≠ node Q ds (t + 1) + u (ds.getD t 0))

/-- What Lemma 7.2 says of a plan that ends on the target line; `g` is its final direction.  Behind its last contact it does not meet the chain; it leaves the chain to the left;
whenever it leaves `Γ`, then to the left; its end is not on the right of the end of `F`. -/
abbrev Ended (Q : ℤ × ℤ) (ds : List ℤ) : Prop :=
    ∃ s A, s < ds.length ∧ a ≤ A + 1 ∧ A + 1 ≤ o ∧ S.Γ.p (A + 1) = node Q ds s ∧
      (∀ t, s < t → t ≤ ds.length → ∀ i, i ≤ o → S.Γ.p i ≠ node Q ds t) ∧
      (node Q ds (s + 1) ≠ S.Γ.p (A + 1 + 1) → S.Γ.D (A + 1) < ds.getD s 0) ∧
      (∀ t i, s ≤ t → t < ds.length → i < n₁ → node Q ds t = S.Γ.p i → node Q ds (t + 1) ≠ S.Γ.p (i + 1) → S.Γ.D i < ds.getD t 0) ∧
      advance (g + 2) (S.Γ.p n₁) ≤ advance (g + 2) (node Q ds ds.length)

end Setting

/-- **A plan that joins `F`.**  Behind its last contact `p (A+1)` with the chain it meets `Γ` only on the known rays of `F`; it leaves the chain to the left, with the counted
direction equal to the assigned one; no overshoot of `N` ends on the unknown rest of `F`, and none of the rest (or of the corner itself) on `N`. -/
theorem joining_plan {n₁ a o : ℕ} {g : ℤ} {F N ds : List ℤ} {P Q : ℤ × ℤ} {d : ℤ} (h : Fits false F P N) (hd : N.getD 0 0 = d) (S : Setting n₁ a o g F)
    (more : o + F.length < n₁) (st : S.Starts P d N Q ds) (cl : S.Clear P N) (far : ∀ i, i ≤ o → advance g (S.Γ.p i) + 1 < advance g (S.Γ.p n₁))
    (behind : ∀ t, t ≤ N.length → advance g (node P N t) < advance g (S.Γ.p n₁))
    (tips : ∀ k, o ≤ k → k + 1 < n₁ → S.Γ.D (k + 1) = S.Γ.D k - 1 → ∀ i, i ≤ n₁ → S.Γ.p i ≠ S.Γ.p (k + 1) + u (S.Γ.D k)) :
    S.Joined Q ds := by
  have hN := h.posN
  obtain ⟨e1, e2, e3⟩ := S.ds_end hN st
  have hF := h.posF
  have beh : ∀ t, t ≤ ds.length → advance g (node Q ds t) < advance g (S.Γ.p n₁) := by
    intro t ht
    rcases e3 t ht with ⟨t', a1, a2, -⟩ | ⟨a1, -, -⟩
    · rw [a2]; exact behind t' a1
    · rw [a1]
      rcases st with ⟨rfl, _, i, _, b2, b3⟩ | ⟨_, _, ⟨i, _, b2, b3⟩, _⟩ <;> (rw [← b3]; have := far i b2; omega)
  obtain ⟨s, A, h1, h2, h3, h4, f, rfl_v, δ0, w1, w2, w3⟩ := S.joins (S.newPlan h hd st cl) more (by rw [e1]; exact h.arrive rfl) (by rw [e2]; exact h.same) beh
  have hs := f.C_lt
  have vp : ∀ i, f.v.p i = S.Γ.p i := fun i => by rw [rfl_v]
  have vD : ∀ i, f.v.D i = S.Γ.D i := fun i => by rw [rfl_v]
  have w1' : ∀ t, s ≤ t → f.w.p (A + 1 + (t - s)) = node Q ds t := fun t ht => by rw [w1, show s + (t - s) = t by omega]
  have w2' : ∀ t, s ≤ t → f.w.D (A + 1 + (t - s)) = ds.getD t 0 := fun t ht => by rw [w2, show s + (t - s) = t by omega]
  have w10 : f.w.p (A + 1) = node Q ds s := w1 0
  have w11 : f.w.p (A + 1 + 1) = node Q ds (s + 1) := w1 1
  have w20 : f.w.D (A + 1) = ds.getD s 0 := w2 0
  refine ⟨s, A, h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩
  · intro t a1 a2 i a3 a4
    have := f.no_meeting_behind (A + 1 + (t - s)) (by omega) (by omega) i a3 (by rw [w1' t a1.le, vp]; exact a4)
    omega
  · intro hne
    have := f.departs_to_the_left (i := A) (j := A + 1) le_rfl (by omega) (by omega) (by rw [w10, vp]; exact h4.symm) (by rw [w11, vp]; exact hne)
    rw [vD, vD, δ0, w20] at this
    omega
  · intro k a1 a2 a3 t a4 a5
    have := f.tip_of_F_not_on_N (k := k) (by omega) (by omega) (fun i hi => by rw [vp, vp, vD]; exact tips k (by omega) a2 a3 i hi)
      (A + 1 + (t - s)) (by omega) (by omega)
    rw [w1' t a4.le, vp, vD] at this
    exact this
  · intro t a1 a2 a3 i a4 a5
    have e : A + 1 + (t - s) + 1 = A + 1 + (t + 1 - s) := by omega
    have := f.tip_of_N_not_behind (j := A + 1 + (t - s)) (by omega) (by omega) (by rw [e, w2' _ (by omega), w2' t a1]; exact a3)
      (fun k b1 b2 b3 i hi => by rw [vp, vp, vD]; exact tips k b1 (by omega) (by rw [← vD, ← vD]; exact b3) i hi) i (by omega) a5
    rw [e, w1' _ (by omega), w2' t a1, vp] at this
    exact this

/-- **A plan that ends on the target line** (Lemma 7.2): it leaves the chain at its last contact to the left; whenever it leaves `Γ`, then to the left; its end is not on the
right of the end of `F`; the counted direction is the assigned one. -/
theorem ending_plan {n₁ a o : ℕ} {F N ds : List ℤ} {P Q : ℤ × ℤ} {d : ℤ} (h : Fits true F P N) (hd : N.getD 0 0 = d)
    (S : Setting n₁ a o (F.getD (F.length - 1) 0) F) (all : o + F.length = n₁) (st : S.Starts P d N Q ds) (cl : S.Clear P N)
    (far : ∀ i, i ≤ o → advance (F.getD (F.length - 1) 0) (S.Γ.p i) < advance (F.getD (F.length - 1) 0) (S.Γ.p n₁)) :
    S.Ended Q ds := by
  have hN := h.posN
  obtain ⟨e1, e2, e3⟩ := S.ds_end hN st
  obtain ⟨t1, t2⟩ := h.target rfl
  have eT : node (0, 0) F F.length = S.Γ.p n₁ := by rw [← S.node_F _ le_rfl, all]
  obtain ⟨s, A, h1, h2, h3, h4, f, rfl_v, hr, w1, w2⟩ := S.ends (S.newPlan h hd st cl) all rfl (by rw [e2]; exact h.same) (by rw [e1]; exact t1)
    (by
      intro t ht
      rw [e1]
      rcases e3 t (by omega) with ⟨t', a1, a2, a3⟩ | ⟨a1, -, -⟩
      · rw [a2]; exact t2 t' (a3 ht)
      · rw [a1, t1, eT]
        rcases st with ⟨rfl, _, i, _, b2, b3⟩ | ⟨_, _, ⟨i, _, b2, b3⟩, _⟩ <;> (rw [← b3]; exact far i b2)) far
  have ho := f.o_lt
  have vp : ∀ i, f.v.p i = S.Γ.p i := fun i => by rw [rfl_v]
  have vD : ∀ i, f.v.D i = S.Γ.D i := fun i => by rw [rfl_v]
  have w1' : ∀ t, s ≤ t → f.w.p (A + 1 + (t - s)) = node Q ds t := fun t ht => by rw [w1, show s + (t - s) = t by omega]
  have w2' : ∀ t, s ≤ t → f.w.D (A + 1 + (t - s)) = ds.getD t 0 := fun t ht => by rw [w2, show s + (t - s) = t by omega]
  have w11 : f.w.p (A + 1 + 1) = node Q ds (s + 1) := w1 1
  have w20 : f.w.D (A + 1) = ds.getD s 0 := w2 0
  refine ⟨s, A, h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩
  · intro t a1 a2 i a3
    have := f.last_contact i (A + 1 + (t - s)) a3 (by omega) (by omega)
    rw [w1' t a1.le, vp] at this
    exact this
  · intro hne
    have := f.leaves_to_the_left (by rw [w11, vp]; exact hne)
    rw [vD, w20] at this
    exact this
  · intro t i a1 a2 a3 a4 a5
    have e : A + 1 + (t - s) + 1 = A + 1 + (t + 1 - s) := by omega
    have := f.departs_to_the_left hr (i := i) (j := A + 1 + (t - s)) (by omega) (by omega) a3 (by rw [w1' t a1, vp]; exact a4)
      (by rw [e, w1' _ (by omega), vp]; exact a5)
    rw [w2' t a1, vD] at this
    exact this
  · have := f.end_moves_left
    rw [w1' _ (by omega), vp] at this
    exact this

/-! ## Numbers of the list -/

/-- the known rays of the old plan, and the rays of the new one, of the plan `i` with its long rays (if any) longer by `q` -/
def Item.old (i : Item) (q : ℕ) : List ℤ := if i.long = 0 then dirs 0 i.F else dirs 0 (raise (i.long - 1) q i.F)
def Item.new (i : Item) (q : ℕ) : List ℤ := if i.long = 0 then dirs i.d i.N else dirs i.d (raise (i.d + (i.long - 1 : ℕ)).toNat q i.N)

theorem head_raise {l : List ℕ} (h : 1 ≤ l.headD 0) (k q : ℕ) : 1 ≤ (raise k q l).headD 0 := by
  cases l with
  | nil => simp at h
  | cons m l =>
    simp only [List.headD_cons] at h
    cases k with
    | zero => simp [raise]; omega
    | succ k => simpa [raise] using h

theorem raise_pos {l : List ℕ} (h : ∀ x ∈ l, 1 ≤ x) {k : ℕ} (hk : k < l.length) (q : ℕ) : (raise k q l).length = l.length ∧ ∀ x ∈ raise k q l, 1 ≤ x := by
  unfold raise
  refine ⟨by simp; omega, fun x hx => ?_⟩
  rcases List.mem_append.1 hx with h1 | h1
  · exact h x (List.mem_of_mem_take h1)
  · rcases List.mem_cons.1 h1 with h2 | h2
    · have := h _ (List.getElem_mem hk)
      rw [h2, List.getD_eq_getElem _ _ hk]; omega
    · exact h x (List.mem_of_mem_drop h2)

theorem Item.use {i : Item} (h : i.passes = true) (q : ℕ) : Fits i.last (i.old q) i.P (i.new q) ∧ (i.new q).getD 0 0 = i.d := by
  obtain ⟨h1, h2, h3⟩ := Item.sound h
  unfold Item.old Item.new
  by_cases h0 : i.long = 0
  · rw [ite_eq_left h0, ite_eq_left h0]; exact ⟨h2, (head_dirs h1 _).2⟩
  · rw [ite_eq_right h0, ite_eq_right h0]
    exact ⟨h3 (i.long - 1) (by omega) q, (head_dirs (head_raise h1 _ _) _).2⟩

/-- The final direction of a void picture is `1 - (number of rays)`, for all lengths. -/
theorem Item.void_last {i : Item} (h : i.void = true) (q : ℕ) : (i.old q).getD ((i.old q).length - 1) 0 = 1 - i.F.length := by
  obtain ⟨_, h1, _, _, h4, h5⟩ := Item.void_sound h
  have key : ∀ l : List ℕ, l.length = i.F.length → (∀ x ∈ l, 1 ≤ x) → (dirs 0 l).getD ((dirs 0 l).length - 1) 0 = 1 - i.F.length := by
    intro l h2 h3
    rw [dirs_last l 0 (by rintro rfl; simp at h2; omega) h3, h2]; ring
  unfold Item.old
  by_cases h0 : i.long = 0
  · rw [ite_eq_left h0]; exact key _ rfl h4
  · rw [ite_eq_right h0]
    have := raise_pos h4 (k := i.long - 1) (by omega) q
    exact key _ this.1 this.2

/-- **A void picture does not occur:** its plan cannot start at a node or a tip of a chain that is eight steps before the target line. -/
theorem Item.void_use {i : Item} (h : i.void = true) (q : ℕ) {n₁ a o : ℕ} (S : Setting n₁ a o ((i.old q).getD ((i.old q).length - 1) 0) (i.old q)) (all : o + (i.old q).length = n₁)
    {N ds : List ℤ} {Q : ℤ × ℤ} (st : S.Starts i.P i.d N Q ds)
    (far : ∀ j, j ≤ o → advance ((i.old q).getD ((i.old q).length - 1) 0) (S.Γ.p j) + 8 ≤ advance ((i.old q).getD ((i.old q).length - 1) 0) (S.Γ.p n₁)) : False := by
  obtain ⟨_, h1, h2, h3, _, h5⟩ := Item.void_sound h
  have eT : lastNode (0, 0) (i.old q) = S.Γ.p n₁ := by rw [lastNode_eq, ← S.node_F _ le_rfl, all]
  have hg := Item.void_last h q
  generalize (i.old q).getD ((i.old q).length - 1) 0 = g at *
  subst hg
  have e : advance (1 - (i.F.length : ℤ)) (S.Γ.p n₁) ≤ advance (1 - (i.F.length : ℤ)) i.P + 3 := by
    rw [← eT]
    unfold Item.old
    by_cases h0 : i.long = 0
    · rw [ite_eq_left h0]; exact h2
    · rw [ite_eq_right h0]; exact h3 (i.long - 1) (by omega) q
  rcases st with ⟨_, _, j, _, b2, b3⟩ | ⟨b0, _, ⟨j, _, b2, b3⟩, _⟩
  · have := far j b2
    rw [b3] at this; omega
  · have f := far j b2
    rw [b0, advance_add] at e
    have := adv_le_one (1 - (i.F.length : ℤ)) i.d
    change _ ≤ _ + adv (1 - (i.F.length : ℤ)) (ux i.d) (uy i.d) + 3 at e
    rw [b3] at f
    omega

end KagomeFront
