/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.FitArm
import KagomeFront.Jump

/-! # When a circuit of cut steps makes a state of the model closed

`fitArm` says nothing about WHERE the lost triangles of a fitting state are (`arm_more_lost` in CloseArm); so a circuit of the walk (`Surrounds`, lost POINTS outside) does not give `Cell.Closed` (no lost TRIANGLE can be reached from `e_0`).
* `windT`: the winding number round a triangle.  `windT_cross`: it does not change across a step that the curve does not use; `windT_corner`: it is the winding number round a corner that is not on the curve.
* `Moored z L n`: every lost triangle is joined, through lost triangles and across steps that are not cut, with one that has a corner in `L` or outside of the region.  `moored_cut`, `moored_lose`, `moored_start`: kept by every try.
* **`closed_arm`**: circuit + `Moored` + the steps of the arm and of `K'` cut: the state is closed. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Finset Win

/-- signed crossings of the half-row that begins in the triangle `T` -/
def crossT (T : Tri) (v w : ℤ × ℤ) : ℤ := cross T.1 v w + if T.2 then 0 else thru T.1 (T.1.1, T.1.2 + 1) v w
/-- the winding number round a triangle -/
def windT (T : Tri) (q : ℕ → ℤ × ℤ) (M : ℕ) : ℤ := ∑ i ∈ range M, crossT T (q i) (q (i + 1))
/-- the corners of a triangle -/
def corners (T : Tri) : Set (ℤ × ℤ) := {y | y = T.1 ∨ y = (T.1.1, T.1.2 + 1) ∨ y = if T.2 then (T.1.1 + 1, T.1.2) else (T.1.1 - 1, T.1.2 + 1)}
/-- the move from `v` to `w` runs along the step `s`, in one of the two senses -/
def Uses (s : Win.Step) (v w : ℤ × ℤ) : Prop := (v = s.1 ∧ w = go s.1 s.2 1) ∨ (w = s.1 ∧ v = go s.1 s.2 1)

theorem crossT_rev (T : Tri) (v w : ℤ × ℤ) : crossT T w v = -crossT T v w := by
  unfold crossT; rw [cross_rev, thru_rev]; split_ifs <;> ring

theorem crossT_0 (a b x y : ℤ) (t : Bool) : crossT ((a, b), t) (x, y) (x + 1, y) = 0 := by
  cases t <;> simp only [crossT, cross_h, thru, Prod.mk.injEq] <;> split_ifs <;> first | rfl | omega
theorem crossT_1 (a b x y : ℤ) (t : Bool) : crossT ((a, b), t) (x, y) (x, y + 1) = if y = b ∧ (if t then a < x else a ≤ x) then 1 else 0 := by
  cases t <;> simp only [crossT, cross_u, thru, Prod.mk.injEq] <;> simp <;> split_ifs <;> first | rfl | omega
theorem crossT_2 (a b x y : ℤ) (t : Bool) : crossT ((a, b), t) (x, y) (x - 1, y + 1) = if y = b ∧ a < x then 1 else 0 := by
  cases t <;> simp only [crossT, cross_u, thru, Prod.mk.injEq] <;> simp <;> split_ifs <;> first | rfl | omega

/-- it is enough to look at three of the six directions -/
theorem three_dirs {G : ℤ × ℤ → ℤ × ℤ → ℤ} {F : ℤ × ℤ → ℤ} {P : ℤ × ℤ → ℤ × ℤ → Prop} (Ps : ∀ v w, P v w → P w v) (Gr : ∀ v w, G w v = -G v w) (h0 : ∀ x y, P (x, y) (x + 1, y) → G (x, y) (x + 1, y) = F (x + 1, y) - F (x, y))
    (h1 : ∀ x y, P (x, y) (x, y + 1) → G (x, y) (x, y + 1) = F (x, y + 1) - F (x, y)) (h2 : ∀ x y, P (x, y) (x - 1, y + 1) → G (x, y) (x - 1, y + 1) = F (x - 1, y + 1) - F (x, y)) :
    ∀ v w, Nb v w → P v w → G v w = F w - F v := by
  rintro ⟨v1, v2⟩ ⟨w1, w2⟩ n p
  rcases nb_cases n with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp only at a b
  · subst a; subst b; exact h0 _ _ p
  · subst a; subst b; exact h1 _ _ p
  · subst a; subst b; exact h2 _ _ p
  · obtain rfl : v1 = w1 + 1 := by omega
    subst b; rw [Gr]; have := h0 _ _ (Ps _ _ p); rw [this]; ring
  · obtain rfl : v2 = w2 + 1 := by omega
    subst a; rw [Gr]; have := h1 _ _ (Ps _ _ p); rw [this]; ring
  · obtain rfl : v1 = w1 - 1 := by omega
    obtain rfl : v2 = w2 + 1 := by omega
    rw [Gr]; have := h2 _ _ (Ps _ _ p); rw [this]; ring

theorem sides_cases {a b p r : ℤ} {t : Bool} {k : ℕ} (h : ((p, r), k) ∈ sides ((a, b), t)) :
    (t = true ∧ r = b ∧ (k = 0 ∧ p = a ∨ k = 1 ∧ p = a ∨ k = 2 ∧ p = a + 1)) ∨ (t = false ∧ (k = 1 ∧ p = a ∧ r = b ∨ k = 2 ∧ p = a ∧ r = b ∨ k = 0 ∧ p = a - 1 ∧ r = b + 1)) := by
  cases t <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h <;> rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ <;> simp [h1, h2, h3]

/-- across a step that is not used the crossings change by a sum that vanishes for a closed curve -/
theorem jumpT {T T' : Tri} {s : Win.Step} (h : s ∈ sides T) (h' : s ∈ sides T') : ∃ F : ℤ × ℤ → ℤ, ∀ v w, Nb v w → ¬ Uses s v w → crossT T v w - crossT T' v w = F w - F v := by
  obtain ⟨⟨a, b⟩, t⟩ := T; obtain ⟨⟨a', b'⟩, t'⟩ := T'; obtain ⟨⟨p, r⟩, k⟩ := s
  have c := sides_cases h
  have c' := sides_cases h'
  refine ⟨fun z => (if k = 0 then (if t then -1 else 0) - (if t' then -1 else 0) else 0) * (if z.2 = r ∧ p < z.1 then 1 else 0), three_dirs (G := fun v w => crossT ((a, b), t) v w - crossT ((a', b'), t') v w) (P := fun v w => ¬ Uses ((p, r), k) v w)
    (fun v w n m => n (Or.symm m)) (fun v w => by rw [crossT_rev, crossT_rev ((a', b'), t')]; ring) (fun x y n => ?_) (fun x y n => ?_) (fun x y n => ?_)⟩
  · have n : ¬ (k = 0 ∧ x = p ∧ y = r) := fun ⟨e1, e2, e3⟩ => n (Or.inl (by subst e1 e2 e3; exact ⟨rfl, by simp [go, U]⟩))
    simp only [crossT_0]
    rcases c with ⟨rfl, e, c⟩ | ⟨rfl, c⟩ <;> rcases c' with ⟨rfl, e', c'⟩ | ⟨rfl, c'⟩ <;> simp <;> split_ifs <;> omega
  · have n : ¬ (k = 1 ∧ x = p ∧ y = r) := fun ⟨e1, e2, e3⟩ => n (Or.inl (by subst e1 e2 e3; exact ⟨rfl, by simp [go, U]⟩))
    simp only [crossT_1]
    rcases c with ⟨rfl, e, c⟩ | ⟨rfl, c⟩ <;> rcases c' with ⟨rfl, e', c'⟩ | ⟨rfl, c'⟩ <;> simp <;> split_ifs <;> omega
  · have n : ¬ (k = 2 ∧ x = p ∧ y = r) := fun ⟨e1, e2, e3⟩ => n (Or.inl (by subst e1 e2 e3; exact ⟨rfl, by simp [go, U]; try omega⟩))
    simp only [crossT_2]
    rcases c with ⟨rfl, e, c⟩ | ⟨rfl, c⟩ <;> rcases c' with ⟨rfl, e', c'⟩ | ⟨rfl, c'⟩ <;> simp <;> split_ifs <;> omega

/-- the same for a corner that is not on the curve -/
theorem jumpC {T : Tri} {y : ℤ × ℤ} (h : y ∈ corners T) : ∃ F : ℤ × ℤ → ℤ, ∀ v w, Nb v w → v ≠ y ∧ w ≠ y → crossT T v w - cross y v w = F w - F v := by
  obtain ⟨⟨a, b⟩, t⟩ := T; obtain ⟨c1, c2⟩ := y
  have c : (c1 = a ∧ c2 = b) ∨ (c1 = a ∧ c2 = b + 1) ∨ (t = true ∧ c1 = a + 1 ∧ c2 = b) ∨ (t = false ∧ c1 = a - 1 ∧ c2 = b + 1) := by
    cases t <;> simp only [corners, Set.mem_setOf_eq, Prod.mk.injEq] at h <;> simp at h ⊢ <;> tauto
  refine ⟨fun z => if c2 = b + 1 ∧ z.2 = b + 1 ∧ c1 < z.1 then 1 else 0, three_dirs (G := fun v w => crossT ((a, b), t) v w - cross (c1, c2) v w) (P := fun v w => v ≠ (c1, c2) ∧ w ≠ (c1, c2))
    (fun v w n => n.symm) (fun v w => by rw [crossT_rev, cross_rev (c1, c2) w v]; ring) (fun x y n => ?_) (fun x y n => ?_) (fun x y n => ?_)⟩ <;>
  · have n1 := ne_pair n.1; have n2 := ne_pair n.2
    simp only at n1 n2
    simp only [crossT_0, crossT_1, crossT_2, cross_h, cross_u]
    rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> first | (cases t <;> simp <;> split_ifs <;> omega) | (simp <;> split_ifs <;> omega)

variable {q : ℕ → ℤ × ℤ} {M : ℕ}

theorem sum_zero {G : ℤ × ℤ → ℤ × ℤ → ℤ} {F : ℤ × ℤ → ℤ} (cl : q M = q 0) (h : ∀ i, i < M → G (q i) (q (i + 1)) = F (q (i + 1)) - F (q i)) : ∑ i ∈ range M, G (q i) (q (i + 1)) = 0 := by
  rw [Finset.sum_congr rfl fun i hi => h i (mem_range.1 hi), Finset.sum_range_sub (fun i => F (q i)), cl, sub_self]

/-- **the winding number does not change across a step that the curve does not use** -/
theorem windT_cross (st : ∀ i, i < M → Nb (q i) (q (i + 1))) (cl : q M = q 0) {T T' : Tri} {s : Win.Step} (h : s ∈ sides T) (h' : s ∈ sides T') (no : ∀ i, i < M → ¬ Uses s (q i) (q (i + 1))) : windT T q M = windT T' q M := by
  obtain ⟨F, hF⟩ := jumpT h h'
  have := sum_zero (G := fun v w => crossT T v w - crossT T' v w) cl fun i hi => hF _ _ (st i hi) (no i hi)
  rw [Finset.sum_sub_distrib] at this
  exact sub_eq_zero.1 this

/-- **round a triangle as round a corner that is not on the curve** -/
theorem windT_corner (st : ∀ i, i < M → Nb (q i) (q (i + 1))) (cl : q M = q 0) {T : Tri} {y : ℤ × ℤ} (h : y ∈ corners T) (no : ∀ i, i ≤ M → q i ≠ y) : windT T q M = wind y q M := by
  obtain ⟨F, hF⟩ := jumpC h
  have := sum_zero (G := fun v w => crossT T v w - cross y v w) cl fun i hi => hF _ _ (st i hi) ⟨no i (by omega), no (i + 1) (by omega)⟩
  rw [Finset.sum_sub_distrib] at this
  exact sub_eq_zero.1 this

/-! ## Lost triangles and recorded points -/

/-- from a lost triangle to a lost neighbour, across a step that is not cut -/
def Linked (z : Cell) (A B : Tri) : Prop := B ∈ z.U ∧ ∃ s, s ∈ sides A ∧ s ∈ sides B ∧ s ∉ z.M

/-- **every lost triangle hangs on a recorded point or on the outside** -/
def Moored (z : Cell) (L : Set (ℤ × ℤ)) (n : ℝ) : Prop := ∀ T ∈ z.U, ∃ T', Relation.ReflTransGen (Linked z) T T' ∧ ∃ y ∈ corners T', y ∈ L ∨ ∃ j, n < av j y

theorem Moored.mono {z : Cell} {L L' : Set (ℤ × ℤ)} {n : ℝ} (h : Moored z L n) (l : L ⊆ L') : Moored z L' n := fun T hT => by
  obtain ⟨T', a, y, b, e⟩ := h T hT
  exact ⟨T', a, y, b, e.imp (fun q => l q) id⟩

/-- **A circuit of cut steps with all recorded points outside closes the state** -/
theorem closed_of {z : Cell} {cut : ℤ × ℤ → ℤ × ℤ → Prop} {L : Set (ℤ × ℤ)} {n : ℝ} (H : Surrounds cut L n M q) (hc : ∀ i, i < M → ∀ s : Win.Step, s.2 < 3 → Uses s (q i) (q (i + 1)) → s ∈ z.M) (Mo : Moored z L n) : z.Closed ((0, 0), 1) := by
  have st := fun i hi => (H.edge i hi).1
  have k3 : ∀ (T : Tri) (s : Win.Step), s ∈ sides T → s.2 < 3 := by
    rintro ⟨⟨a, b⟩, t⟩ ⟨⟨p, r⟩, k⟩ h
    have := sides_cases h
    change k < 3; omega
  have over : ∀ (T T' : Tri) (s : Win.Step), s ∈ sides T → s ∈ sides T' → s ∉ z.M → windT T q M = windT T' q M := fun T T' s a b c => windT_cross st H.closed a b fun i hi e => c (hc i hi s (k3 T s a) e)
  have one : ∀ T, Cell.Inside ((0, 0), 1) z T → windT T q M = 1 := fun T hT => by
    induction hT with
    | seed T h =>
      have h0 : ((0, 0) : ℤ × ℤ) ∈ corners T := by
        obtain ⟨⟨a, b⟩, t⟩ := T
        have := sides_cases h
        rcases this with ⟨-, e, q⟩ | ⟨-, q⟩
        · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
          exact Or.inl rfl
        · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
          exact Or.inl rfl
      rw [windT_corner st H.closed h0 H.off, H.round]
    | pass T T' s _ a b c ih => rw [← over T T' s a c b]; exact ih
  intro T hT hU
  obtain ⟨T', way, y, hy, e⟩ := Mo T hU
  have same : windT T q M = windT T' q M := by
    clear hy
    induction way with
    | refl => rfl
    | tail _ h ih => obtain ⟨-, s, a, b, c⟩ := h; rw [ih, over _ _ s a b c]
  have zero : wind y q M = 0 ∧ ∀ i, i ≤ M → q i ≠ y := by
    rcases e with e | ⟨j, hj⟩
    · exact H.outside y e
    · have lt : ∀ i, i ≤ M → advance j (q i) < advance j y := fun i hi => by
        have := lt_of_le_of_lt (H.size i hi j) hj
        unfold av at this; exact_mod_cast this
      exact ⟨wind_far st H.closed lt, fun i hi e => by have := lt i hi; rw [e] at this; exact lt_irrefl _ this⟩
  have := windT_corner st H.closed hy zero.2
  rw [← same, one T hT, zero.1] at this
  exact one_ne_zero this

end KagomeFront
