/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.SeenEdge
import KagomeFront.FreshAll
import KagomeFront.NewSides
import KagomeFront.FitsSome

/-! # The windows of one unit, from the board and a fitting state

`FitsIn.cut_node`: which cut steps lie on the edges at a node.  **`front_wide`**: in every fitting state (with `Coarse`), while the begin of the tried edge is not on `K'`, every try of the unit, the overshoot included, looks like one of the windows of Lemma 9.2.
**`front_seven`**: if the end is not on `K'` either, it looks like one of the seven. -/

namespace KagomeFront

open Win

variable {Ω : Set (ℤ × ℤ)} {K₀ : Set Win.Step} {B : Board} {z : Cell} {O : ℤ × ℤ} {d j : ℕ} {A C H : List ℕ}

/-- a node of the path is not on its right side -/
theorem node_right {j : ℕ} (hj : j ≤ B.n) : ¬ B.Right (B.Γ.p j) := fun ⟨_, _, _, M, _, F⟩ => F.off M F.lt le_rfl j hj F.ends.symm

theorem go_U (X : ℤ × ℤ) (d : ℕ) : Win.go X d 1 = X + U d := by unfold Win.go; refine Prod.ext ?_ ?_ <;> simp

theorem U_ne : ∀ d, d < 6 → U d ≠ 0 := by decide
theorem U_add : ∀ d, d < 6 → ∀ b, b < 6 → b ≠ 3 → U d + U ((d + b) % 6) ≠ 0 := by decide
theorem U_two : ∀ d, d < 6 → U d + U d ≠ 0 := by decide

theorem fine_back {X : ℤ × ℤ} {d : ℕ} (d6 : d < 6) : ∀ s ∈ fine (X + U d) ((d + 3) % 6), s ∈ fine X d := by
  have h := fine_rev (X := X) d6
  rwa [go_U] at h

theorem take_iff {X : ℤ × ℤ} {d j : ℕ} (j3 : j < 3) {s : Win.Step} : s ∈ (fine X d).take j ↔ ∃ r, r < j ∧ s = Win.stp (org X d r) d := by
  refine ⟨fine_take j3, ?_⟩
  rintro ⟨r, r1, rfl⟩
  interval_cases j <;> interval_cases r <;> simp [fine]

theorem fine_iff {X : ℤ × ℤ} {d : ℕ} {s : Win.Step} : s ∈ fine X d ↔ ∃ r, r < 3 ∧ s = Win.stp (org X d r) d := by
  constructor
  · intro h
    simp only [fine, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    exacts [⟨0, by omega, h⟩, ⟨1, by omega, h⟩, ⟨2, by omega, h⟩]
  · rintro ⟨r, r1, rfl⟩; interval_cases r <;> simp [fine]

/-- a step of an edge at `O` is a step of the tried edge only if it is that edge -/
theorem off_own {b : ℕ} (d6 : d < 6) {s : Win.Step} (h : s ∈ fine O ((d + b) % 6)) (b0 : 1 ≤ b) (b6 : b < 6) : s ∉ fine O d := fun q => by
  rcases fine_ends (Nat.mod_lt _ (by norm_num)) d6 h q with ⟨-, e⟩ | ⟨e, -⟩
  · have := U_inj _ (Nat.mod_lt _ (by norm_num)) _ d6 (add_left_cancel e); omega
  · exact U_ne d d6 (by simpa using e)

theorem off_own' {b : ℕ} (d6 : d < 6) {s : Win.Step} (h : s ∈ fine (O + U d) ((d + b) % 6)) (b6 : b < 6) (b3 : b ≠ 3) : s ∉ fine O d := fun q => by
  rcases fine_ends (Nat.mod_lt _ (by norm_num)) d6 h q with ⟨e, -⟩ | ⟨-, e⟩
  · exact U_ne d d6 (by simpa using e)
  · rw [add_assoc] at e; exact U_add d d6 b b6 b3 (by simpa using e)

/-- **`Around` from a state before the edge is tried** -/
theorem around_of {z z' : Cell} (hz : ∀ s, s ∈ z'.M ↔ s ∈ z.M ∨ s ∈ (fine O d).take j) (d6 : d < 6) (co : z.Coarse) (no : ∀ s ∈ fine O d, s ∉ z.M) (inA : ∀ a ∈ A, ∀ s ∈ fine O ((d + a) % 6), s ∈ z.M)
    (inC : ∀ b ∈ C, ∀ s ∈ fine (O + U d) ((d + b) % 6), s ∈ z.M) (onlyO : ∀ a, 1 ≤ a → a < 6 → a ∉ A → a ∉ H → ∀ s ∈ fine O ((d + a) % 6), s ∉ z.M)
    (onlyC : ∀ b, b < 6 → b ≠ 3 → b ∉ C → ∀ s ∈ fine (O + U d) ((d + b) % 6), s ∉ z.M) : Around z' O d j A C H where
  coarse s h := ((hz s).1 h).elim (co s) fun q => ⟨O, d, d6, List.mem_of_mem_take q⟩
  own s h := (hz s).2 (Or.inr h)
  rest s h m := ((hz s).1 m).elim (fun q => absurd q (no s h)) id
  inA a h s q := (hz s).2 (Or.inl (inA a h s q))
  inB b h s q := (hz s).2 (Or.inl (inC b h s q))
  onlyO a a1 a6 h1 h2 s q m := ((hz s).1 m).elim (onlyO a a1 a6 h1 h2 s q) fun r => off_own d6 q a1 a6 (List.mem_of_mem_take r)
  onlyB b b6 b3 h s q m := ((hz s).1 m).elim (onlyC b b6 b3 h s q) fun r => off_own' d6 q b6 b3 (List.mem_of_mem_take r)

/-- **what is cut at a node** of a fitting state, `K'` apart -/
theorem FitsIn.cut_node (F : FitsIn Ω K₀ B z) {X : ℤ × ℤ} {e : ℕ} (e6 : e < 6) (x1 : X ∈ Ω) (x2 : X + U e ∈ Ω) {s : Win.Step} (h : s ∈ fine X e) (m : s ∈ z.M) (nk : s ∉ K₀) :
    (∃ k, B.a ≤ k ∧ k < B.o ∧ ((X = B.Γ.p k ∧ X + U e = B.Γ.p (k + 1)) ∨ (X = B.Γ.p (k + 1) ∧ X + U e = B.Γ.p k) ∨ B.Γ.D (k + 1) ≠ B.Γ.D k ∧ ((X = B.Γ.p (k + 1) ∧ X + U e = B.Γ.fin k) ∨ (X = B.Γ.fin k ∧ X + U e = B.Γ.p (k + 1))))) ∨
      (B.OnSide X ∧ B.Right (X + U e)) ∨ (B.Right X ∧ B.OnSide (X + U e)) := by
  rcases F.only X e e6 x1 x2 s h m with ⟨k, k1, k2, c | ⟨c0, c⟩⟩ | c | ⟨Y, e', e6', c, o1, o2⟩
  · have st : B.Γ.p (k + 1) = B.Γ.p k + U (dir6 (B.Γ.D k)) := by rw [B.Γ.step k (by have := B.o_lt; omega), u_dir6]
    refine Or.inl ⟨k, k1, k2, ?_⟩
    rcases fine_ends e6 (dir6_lt _) h c with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a, b.trans st.symm⟩
    · exact Or.inr (Or.inl ⟨a.trans st.symm, b⟩)
  · have st : B.Γ.fin k = B.Γ.p (k + 1) + U (dir6 (B.Γ.D k)) := by unfold Walk.fin; rw [u_dir6]
    refine Or.inl ⟨k, k1, k2, Or.inr (Or.inr ⟨c0, ?_⟩)⟩
    rcases fine_ends e6 (dir6_lt _) h c with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a, b.trans st.symm⟩
    · exact Or.inr ⟨a.trans st.symm, b⟩
  · exact absurd c nk
  · rcases fine_ends e6 e6' h c with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inr (Or.inl ⟨a ▸ o1, b ▸ o2⟩)
    · exact Or.inr (Or.inr ⟨a ▸ o2, b ▸ o1⟩)

theorem Walk.same {n : ℕ} (w : Walk n) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (h : w.p i = w.p j) : i = j := by
  rcases Nat.lt_trichotomy i j with k | k | k
  · exact absurd h (w.simple i j k hj)
  · exact k
  · exact absurd h.symm (w.simple j i k hi)

/-- a node that is not on the chain, no tip and not on the right side: no edge at it is cut but those of `K'` -/
theorem FitsIn.empty (F : FitsIn Ω K₀ B z) {X : ℤ × ℤ} (x1 : X ∈ Ω) (x2 : ∀ e, e < 6 → X + U e ∈ Ω) (np : ∀ k, k ≤ B.o → X ≠ B.Γ.p k) (nf : ∀ k, B.a ≤ k → k < B.o → B.Γ.D (k + 1) ≠ B.Γ.D k → X ≠ B.Γ.fin k) (nr : ¬ B.Right X) :
    ∀ e, e < 6 → ∀ s ∈ fine X e, s ∉ K₀ → s ∉ z.M := fun e e6 s h nk m => by
  rcases F.cut_node e6 x1 (x2 e e6) h m nk with ⟨k, k1, k2, ⟨a, -⟩ | ⟨a, -⟩ | ⟨c, ⟨a, -⟩ | ⟨a, -⟩⟩⟩ | ⟨a, -⟩ | ⟨a, -⟩
  · exact np k k2.le a
  · exact np (k + 1) k2 a
  · exact np (k + 1) k2 a
  · exact nf k k1 k2 c a
  · rcases a with a | ⟨k, k1, a, k2⟩
    · exact nr a
    · exact np k (by omega) a
  · exact nr a

/-- the next node of the plan -/
theorem FitsIn.empty_next (F : FitsIn Ω K₀ B z) (hF : B.Fine) (x1 : B.Γ.p (B.o + 1) ∈ Ω) (x2 : ∀ e, e < 6 → B.Γ.p (B.o + 1) + U e ∈ Ω) : ∀ e, e < 6 → ∀ s ∈ fine (B.Γ.p (B.o + 1)) e, s ∉ K₀ → s ∉ z.M := by
  have on := B.o_lt
  refine F.empty x1 x2 (fun k k1 h => ?_) (fun k k1 k2 c => ?_) (node_right (by omega))
  · have := B.Γ.same (by omega) (by omega) h; omega
  · exact hF.ends_ k k1 (by omega) c _ (by omega)

/-- the end of the overshoot, or the second node of the plan -/
theorem FitsIn.empty_far (F : FitsIn Ω K₀ B z) (hF : B.Fine) (o2 : B.o + 1 < B.n) (x1 : B.Γ.fin B.o ∈ Ω) (x2 : ∀ e, e < 6 → B.Γ.fin B.o + U e ∈ Ω) (nr : B.Γ.D (B.o + 1) ≠ B.Γ.D B.o → ¬ B.Right (B.Γ.fin B.o)) :
    ∀ e, e < 6 → ∀ s ∈ fine (B.Γ.fin B.o) e, s ∉ K₀ → s ∉ z.M := by
  have al := hF.a_lt
  by_cases c : B.Γ.D (B.o + 1) = B.Γ.D B.o
  · have q : B.Γ.fin B.o = B.Γ.p (B.o + 1 + 1) := by unfold Walk.fin; rw [B.Γ.step (B.o + 1) o2, c]
    rw [q] at x1 x2 ⊢
    refine F.empty x1 x2 (fun k k1 h => ?_) (fun k k1 k2 c => ?_) (node_right (by omega))
    · have := B.Γ.same (by omega) (by omega) h; omega
    · exact hF.ends_ k k1 (by omega) c _ (by omega)
  · refine F.empty x1 x2 (fun k k1 h => ?_) (fun k k1 k2 c' h => ?_) (nr c)
    · exact hF.ends_ B.o al.le o2 c k (by omega) h.symm
    · exact hF.ends_ne k B.o k1 k2 o2 c' c h.symm

/-- the four ways in which the front can look: inside a ray; a right corner or a left one of 120 degrees; a left corner of 60 degrees; one of 120 degrees with the edge at 60 degrees cut -/
def Fronts (A H : List ℕ) : Prop := (A = [3] ∧ H = []) ∨ (A = [1, 4] ∧ H = [2, 3]) ∨ (A = [2, 5] ∧ H = [3, 4]) ∨ (A = [1, 5] ∧ H = [2, 3, 4])

theorem Fronts.shield (h : Fronts A H) : Shield A H := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Or.inl rfl, Or.inr ⟨1, by decide, by decide, by decide, by decide⟩, Or.inr ⟨0, by decide, by decide, by decide, by decide⟩, Or.inr ⟨2, by decide, by decide, by decide, by decide⟩]

theorem Fronts.ok (h : Fronts A H) {C : List ℕ} (hC : C ∈ [0, 1, 2, 4, 5].sublists) (j3 : j < 3) : WideOK A C j := by
  refine ⟨?_, ?_, hC, j3⟩ <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- **the edges at the front** -/
theorem FitsIn.at_front (F : FitsIn Ω K₀ B z) (hF : B.Fine) (x1 : B.Γ.p B.o ∈ Ω) (x2 : ∀ e, e < 6 → B.Γ.p B.o + U e ∈ Ω) (nk : ∀ e, e < 6 → ∀ s ∈ fine (B.Γ.p B.o) e, s ∉ K₀)
    (lf : B.Γ.D B.o = B.Γ.D (B.o - 1) + 1 → ¬ B.Right (B.Γ.p B.o + u (B.Γ.D B.o + 1))) :
    ∃ A H, Fronts A H ∧ (∀ s ∈ fine (B.Γ.p B.o) (dir6 (B.Γ.D B.o)), s ∉ z.M) ∧ (∀ a ∈ A, ∀ s ∈ fine (B.Γ.p B.o) ((dir6 (B.Γ.D B.o) + a) % 6), s ∈ z.M) ∧
      ∀ a, 1 ≤ a → a < 6 → a ∉ A → a ∉ H → ∀ s ∈ fine (B.Γ.p B.o) ((dir6 (B.Γ.D B.o) + a) % 6), s ∉ z.M := by
  obtain ⟨k, hk⟩ : ∃ k, B.o = k + 1 := ⟨B.o - 1, by have := hF.a_lt; omega⟩
  have al := hF.a_lt
  have on := B.o_lt
  have hk' : B.o - 1 = k := by omega
  have st : B.Γ.p B.o = B.Γ.p k + U (dir6 (B.Γ.D k)) := by rw [hk, B.Γ.step k (by omega), u_dir6]
  have bk : ∀ s ∈ fine (B.Γ.p B.o) ((dir6 (B.Γ.D k) + 3) % 6), s ∈ z.M := fun s h => F.chain s ⟨k, by omega, by omega, Or.inl (fine_back (dir6_lt _) s (st ▸ h))⟩
  have ov : B.Γ.D B.o ≠ B.Γ.D k → ∀ s ∈ fine (B.Γ.p B.o) (dir6 (B.Γ.D k)), s ∈ z.M := fun c s h => F.chain s ⟨k, by omega, by omega, Or.inr ⟨hk ▸ c, hk ▸ h⟩⟩
  -- a cut step at the front: the edge back, the older line, or the right side of a left corner
  have only : ∀ e, e < 6 → ∀ s ∈ fine (B.Γ.p B.o) e, s ∈ z.M → e = (dir6 (B.Γ.D k) + 3) % 6 ∨ (B.Γ.D B.o ≠ B.Γ.D k ∧ e = dir6 (B.Γ.D k)) ∨ (B.Γ.D k < B.Γ.D B.o ∧ B.Right (B.Γ.p B.o + U e)) := fun e e6 s h m => by
    have inj : ∀ e', e' < 6 → B.Γ.p B.o + U e = B.Γ.p B.o + U e' → e = e' := fun e' h' q => U_inj e e6 e' h' (add_left_cancel q)
    have pk : B.Γ.p k = B.Γ.p B.o + U ((dir6 (B.Γ.D k) + 3) % 6) := by
      obtain ⟨a, b⟩ := U3 _ (dir6_lt (B.Γ.D k))
      rw [st]; refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, a, b] <;> ring
    rcases F.cut_node e6 x1 (x2 e e6) h m (nk e e6 s h) with ⟨i, i1, i2, ⟨a, -⟩ | ⟨a, b⟩ | ⟨c, ⟨a, b⟩ | ⟨a, -⟩⟩⟩ | ⟨a, b⟩ | ⟨a, -⟩
    · have := B.Γ.same (by omega) (by omega) a; omega
    · have := B.Γ.same (by omega) (by omega) a
      obtain rfl : i = k := by omega
      exact Or.inl (inj _ (Nat.mod_lt _ (by norm_num)) (b.trans pk))
    · have := B.Γ.same (by omega) (by omega) a
      obtain rfl : i = k := by omega
      refine Or.inr (Or.inl ⟨hk ▸ c, inj _ (dir6_lt _) (b.trans ?_)⟩)
      unfold Walk.fin; rw [u_dir6, hk]
    · exact absurd a (hF.ends_ i i1 (by omega) c _ (by omega))
    · rcases a with a | ⟨i, i1, a, i2⟩
      · exact absurd a (node_right (by omega))
      · refine Or.inr (Or.inr ⟨?_, b⟩)
        rcases i2 with i2 | ⟨-, i2⟩
        · have := B.Γ.same (by omega) (by omega) a; omega
        · rwa [hk'] at i2
    · exact absurd a (node_right (by omega))
  have nx : ¬ B.Right (B.Γ.p B.o + U (dir6 (B.Γ.D B.o))) := by rw [← u_dir6, ← B.Γ.step B.o on]; exact node_right (by omega)
  have d6 := dir6_lt (B.Γ.D B.o)
  have tr := hF.turns k (by omega) (by omega)
  rw [← hk] at tr
  rw [hk'] at lf
  have m6 : ∀ x : ℕ, x % 6 < 6 := fun x => Nat.mod_lt _ (by norm_num)
  have tried : ∀ s ∈ fine (B.Γ.p B.o) (dir6 (B.Γ.D B.o)), s ∉ z.M := fun s h m => by
    rcases only _ d6 s h m with q | ⟨c, q⟩ | ⟨-, q⟩
    · unfold dir6 at q; omega
    · unfold dir6 at q; omega
    · exact nx q
  rcases tr with t | t | t | t
  · refine ⟨[3], [], Or.inl ⟨rfl, rfl⟩, tried, fun a ha s h => ?_, fun a a1 a6 a2 _ s h m => ?_⟩
    · obtain rfl : a = 3 := by simpa using ha
      rw [t] at h; exact bk s h
    · rcases only _ (m6 _) s h m with q | ⟨c, -⟩ | ⟨c, -⟩
      · refine a2 (List.mem_singleton.2 ?_); rw [t] at q; unfold dir6 at q; omega
      · exact c t
      · omega
  · refine ⟨[1, 4], [2, 3], Or.inr (Or.inl ⟨rfl, rfl⟩), tried, fun a ha s h => ?_, fun a a1 a6 a2 a3 s h m => ?_⟩
    · rcases List.mem_pair.1 ha with rfl | rfl
      · exact ov (by omega) s (by rwa [show dir6 (B.Γ.D k) = (dir6 (B.Γ.D B.o) + 1) % 6 by unfold dir6; omega])
      · exact bk s (by rwa [show (dir6 (B.Γ.D k) + 3) % 6 = (dir6 (B.Γ.D B.o) + 4) % 6 by unfold dir6; omega])
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at a2 a3
      rcases only _ (m6 _) s h m with q | ⟨-, q⟩ | ⟨c, -⟩
      · unfold dir6 at q; omega
      · unfold dir6 at q; omega
      · omega
  · refine ⟨[2, 5], [3, 4], Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), tried, fun a ha s h => ?_, fun a a1 a6 a2 a3 s h m => ?_⟩
    · rcases List.mem_pair.1 ha with rfl | rfl
      · exact bk s (by rwa [show (dir6 (B.Γ.D k) + 3) % 6 = (dir6 (B.Γ.D B.o) + 2) % 6 by unfold dir6; omega])
      · exact ov (by omega) s (by rwa [show dir6 (B.Γ.D k) = (dir6 (B.Γ.D B.o) + 5) % 6 by unfold dir6; omega])
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at a2 a3
      obtain rfl : a = 1 := by omega
      rcases only _ (m6 _) s h m with q | ⟨-, q⟩ | ⟨-, q⟩
      · unfold dir6 at q; omega
      · unfold dir6 at q; omega
      · refine lf t ?_
        rw [u_dir6, show dir6 (B.Γ.D B.o + 1) = (dir6 (B.Γ.D B.o) + 1) % 6 by unfold dir6; omega]; exact q
  · have e5 : dir6 (B.Γ.D B.o - 1) = (dir6 (B.Γ.D B.o) + 5) % 6 := by unfold dir6; omega
    have wh := F.whole x1 (x2 _ (dir6_lt _)) (by rw [hk']; exact t)
    rw [e5] at wh
    rcases wh with wh | wh
    · refine ⟨[1, 5], [2, 3, 4], Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), tried, fun a ha s h => ?_, fun a a1 a6 a2 a3 s h m => ?_⟩
      · rcases List.mem_pair.1 ha with rfl | rfl
        · exact bk s (by rwa [show (dir6 (B.Γ.D k) + 3) % 6 = (dir6 (B.Γ.D B.o) + 1) % 6 by unfold dir6; omega])
        · exact wh s h
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at a2 a3; omega
    · refine ⟨[1, 4], [2, 3], Or.inr (Or.inl ⟨rfl, rfl⟩), tried, fun a ha s h => ?_, fun a a1 a6 a2 a3 s h m => ?_⟩
      · rcases List.mem_pair.1 ha with rfl | rfl
        · exact bk s (by rwa [show (dir6 (B.Γ.D k) + 3) % 6 = (dir6 (B.Γ.D B.o) + 1) % 6 by unfold dir6; omega])
        · exact ov (by omega) s (by rwa [show dir6 (B.Γ.D k) = (dir6 (B.Γ.D B.o) + 4) % 6 by unfold dir6; omega])
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at a2 a3
        obtain rfl : a = 5 := by omega
        exact wh s h m

end KagomeFront

#print axioms KagomeFront.around_of
#print axioms KagomeFront.FitsIn.at_front
#print axioms KagomeFront.FitsIn.empty_far
