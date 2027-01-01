/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.DeadLow
import KagomeFront.Moored
import KagomeFront.Jump

/-! # The coarse triangle of a triangle, and the jump of the winding number across an edge

* `co T`: the coarse triangle that contains the small triangle `T`.  `co_pass`: a pass over a step stays in the coarse triangle or goes over a step of a coarse edge that is a side of both.
* `jumpS`: across an edge the winding number of a closed path changes by the number of times the path uses the edge, up to one sign. -/

namespace KagomeFront

open Win Finset

theorem jump0 (a b : ℤ) : ∀ v w, Nb v w → crossT ((a, b), true) v w - crossT ((a + 1, b - 1), false) v w - thru (a, b) (a + 1, b) v w =
    (fun z : ℤ × ℤ => if z.2 = b ∧ a < z.1 then (-1 : ℤ) else 0) w - (fun z : ℤ × ℤ => if z.2 = b ∧ a < z.1 then (-1 : ℤ) else 0) v := by
  intro v w n
  refine three_dirs (G := fun v w => crossT ((a, b), true) v w - crossT ((a + 1, b - 1), false) v w - thru (a, b) (a + 1, b) v w) (F := fun z : ℤ × ℤ => if z.2 = b ∧ a < z.1 then (-1 : ℤ) else 0)
    (P := fun _ _ => True) (fun _ _ _ => trivial) (fun v w => by
      have h1 := crossT_rev ((a, b), true) v w; have h2 := crossT_rev ((a + 1, b - 1), false) v w; have h3 := thru_rev (a, b) (a + 1, b) w v
      show _ - _ - _ = -(_ - _ - _); linarith) (fun x y _ => ?_) (fun x y _ => ?_) (fun x y _ => ?_) v w n trivial
  · simp only [crossT_0, thru, Prod.mk.injEq]; split_ifs <;> omega
  · simp only [crossT_1, thru, Prod.mk.injEq, if_true, Bool.false_eq_true, if_false]; split_ifs <;> omega
  · simp only [crossT_2, thru, Prod.mk.injEq]; split_ifs <;> omega

theorem jump1 (a b : ℤ) : ∀ v w, Nb v w → crossT ((a, b), true) v w - crossT ((a, b), false) v w + thru (a, b) (a, b + 1) v w = (fun _ : ℤ × ℤ => (0 : ℤ)) w - (fun _ : ℤ × ℤ => (0 : ℤ)) v := by
  intro v w n
  refine three_dirs (G := fun v w => crossT ((a, b), true) v w - crossT ((a, b), false) v w + thru (a, b) (a, b + 1) v w) (F := fun _ => 0)
    (P := fun _ _ => True) (fun _ _ _ => trivial) (fun v w => by
      have h1 := crossT_rev ((a, b), true) v w; have h2 := crossT_rev ((a, b), false) v w; have h3 := thru_rev (a, b) (a, b + 1) w v
      show _ - _ + _ = -(_ - _ + _); linarith) (fun x y _ => ?_) (fun x y _ => ?_) (fun x y _ => ?_) v w n trivial
  · simp only [crossT_0, thru, Prod.mk.injEq]; split_ifs <;> omega
  · simp only [crossT_1, thru, Prod.mk.injEq, if_true, Bool.false_eq_true, if_false]; split_ifs <;> omega
  · simp only [crossT_2, thru, Prod.mk.injEq]; split_ifs <;> omega

theorem jump2 (a b : ℤ) : ∀ v w, Nb v w → crossT ((a, b), true) v w - crossT ((a + 1, b), false) v w - thru (a + 1, b) (a, b + 1) v w = (fun _ : ℤ × ℤ => (0 : ℤ)) w - (fun _ : ℤ × ℤ => (0 : ℤ)) v := by
  intro v w n
  refine three_dirs (G := fun v w => crossT ((a, b), true) v w - crossT ((a + 1, b), false) v w - thru (a + 1, b) (a, b + 1) v w) (F := fun _ => 0)
    (P := fun _ _ => True) (fun _ _ _ => trivial) (fun v w => by
      have h1 := crossT_rev ((a, b), true) v w; have h2 := crossT_rev ((a + 1, b), false) v w; have h3 := thru_rev (a + 1, b) (a, b + 1) w v
      show _ - _ - _ = -(_ - _ - _); linarith) (fun x y _ => ?_) (fun x y _ => ?_) (fun x y _ => ?_) v w n trivial
  · simp only [crossT_0, thru, Prod.mk.injEq]; split_ifs <;> omega
  · simp only [crossT_1, thru, Prod.mk.injEq, if_true, Bool.false_eq_true, if_false]; split_ifs <;> omega
  · simp only [crossT_2, thru, Prod.mk.injEq]; split_ifs <;> omega

theorem jumpUD {a b a' b' : ℤ} {s : Win.Step} (h : s ∈ sides ((a, b), true)) (h' : s ∈ sides ((a', b'), false)) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∃ F : ℤ × ℤ → ℤ, ∀ v w, Nb v w → crossT ((a, b), true) v w - crossT ((a', b'), false) v w = σ * thru s.1 (go s.1 s.2 1) v w + (F w - F v) := by
  obtain ⟨⟨p, r⟩, k⟩ := s
  rcases sides_cases h with ⟨-, e, c⟩ | ⟨t, -⟩
  swap
  · exact absurd t (by decide)
  rcases sides_cases h' with ⟨t, -⟩ | ⟨-, c'⟩
  · exact absurd t (by decide)
  rcases c with ⟨rfl, c⟩ | ⟨rfl, c⟩ | ⟨rfl, c⟩
  · obtain rfl : a' = a + 1 := by omega
    obtain rfl : b' = b - 1 := by omega
    obtain rfl : p = a := by omega
    obtain rfl : r = b := by omega
    refine ⟨1, .inl rfl, fun z => if z.2 = r ∧ p < z.1 then (-1 : ℤ) else 0, fun v w n => ?_⟩
    have j := jump0 p r v w n
    have g : go (p, r) 0 1 = (p + 1, r) := by simp [go, U]
    simp only [g]; linarith
  · obtain rfl : a' = a := by omega
    obtain rfl : b' = b := by omega
    obtain rfl : p = a' := by omega
    obtain rfl : r = b' := by omega
    refine ⟨-1, .inr rfl, fun _ => 0, fun v w n => ?_⟩
    have j := jump1 p r v w n
    have g : go (p, r) 1 1 = (p, r + 1) := by simp [go, U]
    simp only [g]; linarith
  · obtain rfl : a' = a + 1 := by omega
    obtain rfl : b' = b := by omega
    obtain rfl : p = a + 1 := by omega
    obtain rfl : r = b' := by omega
    refine ⟨1, .inl rfl, fun _ => 0, fun v w n => ?_⟩
    have j := jump2 a r v w n
    have g : go (a + 1, r) 2 1 = (a, r + 1) := by simp [go, U]
    simp only [g]; linarith

/-- the jump across the edge `s` -/
theorem jumpS {T T' : Tri} {s : Win.Step} (h : s ∈ sides T) (h' : s ∈ sides T') (ne : T ≠ T') :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∃ F : ℤ × ℤ → ℤ, ∀ v w, Nb v w → crossT T v w - crossT T' v w = σ * thru s.1 (go s.1 s.2 1) v w + (F w - F v) := by
  obtain ⟨⟨a, b⟩, t⟩ := T; obtain ⟨⟨a', b'⟩, t'⟩ := T'
  cases t <;> cases t'
  · obtain ⟨⟨p, r⟩, k⟩ := s
    rcases sides_cases h with ⟨t, -⟩ | ⟨-, c⟩
    · exact absurd t (by decide)
    rcases sides_cases h' with ⟨t, -⟩ | ⟨-, c'⟩
    · exact absurd t (by decide)
    obtain rfl : a = a' := by omega
    obtain rfl : b = b' := by omega
    exact absurd rfl ne
  · obtain ⟨σ, q, F, H⟩ := jumpUD h' h
    refine ⟨-σ, by omega, fun z => -F z, fun v w n => ?_⟩
    have j := H v w n
    show _ = -σ * _ + (-F w - -F v)
    linarith
  · exact jumpUD h h'
  · obtain ⟨⟨p, r⟩, k⟩ := s
    rcases sides_cases h with ⟨-, e, c⟩ | ⟨t, -⟩
    swap
    · exact absurd t (by decide)
    rcases sides_cases h' with ⟨-, e', c'⟩ | ⟨t, -⟩
    swap
    · exact absurd t (by decide)
    obtain rfl : a = a' := by omega
    obtain rfl : b = b' := by omega
    exact absurd rfl ne

theorem thru_zero {s : Win.Step} {v w : ℤ × ℤ} (h : ¬ Uses s v w) : thru s.1 (go s.1 s.2 1) v w = 0 := by
  unfold thru
  rw [if_neg (fun c => h (.inl c)), if_neg (fun c => h (.inr ⟨c.2, c.1⟩)), sub_zero]

theorem thru_one {s : Win.Step} {v w : ℤ × ℤ} (h : Uses s v w) (ne : v ≠ w) : thru s.1 (go s.1 s.2 1) v w = 1 ∨ thru s.1 (go s.1 s.2 1) v w = -1 := by
  unfold thru
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · left; rw [if_pos ⟨a, b⟩, if_neg (fun c => ne (by rw [a, c.2])), sub_zero]
  · right; rw [if_neg (fun c => ne (by rw [a, c.1])), if_pos ⟨b, a⟩, zero_sub]

/-- a closed path whose last move runs along `s`, and no other one: the winding numbers on the two sides differ by one -/
theorem windT_jump {q : ℕ → ℤ × ℤ} {M : ℕ} (st : ∀ i, i < M + 1 → Nb (q i) (q (i + 1))) (cl : q (M + 1) = q 0) {T T' : Tri} {s : Win.Step} (h : s ∈ sides T) (h' : s ∈ sides T') (ne : T ≠ T')
    (no : ∀ i, i < M → ¬ Uses s (q i) (q (i + 1))) (one : Uses s (q M) (q (M + 1))) (nq : q M ≠ q (M + 1)) : windT T q (M + 1) - windT T' q (M + 1) = 1 ∨ windT T q (M + 1) - windT T' q (M + 1) = -1 := by
  obtain ⟨σ, hσ, F, H⟩ := jumpS h h' ne
  have e : windT T q (M + 1) - windT T' q (M + 1) = σ * thru s.1 (go s.1 s.2 1) (q M) (q (M + 1)) := by
    unfold windT
    rw [← sum_sub_distrib, sum_congr rfl (fun i hi => H _ _ (st i (mem_range.1 hi))), sum_add_distrib, sum_range_sub (fun i => F (q i)), cl, sub_self, add_zero, ← mul_sum, sum_range_succ,
      sum_eq_zero (fun i hi => thru_zero (no i (mem_range.1 hi))), zero_add, cl]
  rw [e]
  rcases hσ with rfl | rfl <;> rcases thru_one one nq with k | k <;> rw [k] <;> omega

/-- the coarse triangle that contains `T` -/
def co (T : Tri) : Tri :=
  if T.2 = true then (if T.1.1 % 3 + T.1.2 % 3 ≤ 2 then ((T.1.1 / 3, T.1.2 / 3), true) else ((T.1.1 / 3 + 1, T.1.2 / 3), false))
  else if T.1.1 % 3 = 0 then ((T.1.1 / 3, T.1.2 / 3), false) else if T.1.1 % 3 + T.1.2 % 3 ≤ 2 then ((T.1.1 / 3, T.1.2 / 3), true) else ((T.1.1 / 3 + 1, T.1.2 / 3), false)

theorem co_up (x y : ℤ) : co ((x, y), true) = if x % 3 + y % 3 ≤ 2 then ((x / 3, y / 3), true) else ((x / 3 + 1, y / 3), false) := by
  unfold co; rw [if_pos rfl]

theorem co_dn (x y : ℤ) : co ((x, y), false) = if x % 3 = 0 then ((x / 3, y / 3), false) else if x % 3 + y % 3 ≤ 2 then ((x / 3, y / 3), true) else ((x / 3 + 1, y / 3), false) := by
  unfold co; rw [if_neg Bool.false_ne_true]

theorem mem_up {a b : ℤ} {v : ℤ × ℤ} : v ∈ corners ((a, b), true) ↔ (v.1 = a ∧ v.2 = b) ∨ (v.1 = a ∧ v.2 = b + 1) ∨ (v.1 = a + 1 ∧ v.2 = b) := by
  unfold corners; simp [Prod.ext_iff]

theorem mem_dn {a b : ℤ} {v : ℤ × ℤ} : v ∈ corners ((a, b), false) ↔ (v.1 = a ∧ v.2 = b) ∨ (v.1 = a ∧ v.2 = b + 1) ∨ (v.1 = a - 1 ∧ v.2 = b + 1) := by
  unfold corners; simp [Prod.ext_iff]

theorem at_co {T : Tri} {v : ℤ × ℤ} (h : CornerAt T v) : v ∈ corners (co T) := by
  obtain ⟨⟨x, y⟩, t⟩ := T
  cases t
  · rw [at_down] at h
    rw [co_dn]
    split_ifs
    · rw [mem_dn]; omega
    · rw [mem_up]; omega
    · rw [mem_dn]; omega
  · rw [at_up] at h
    rw [co_up]
    split_ifs
    · rw [mem_up]; omega
    · rw [mem_dn]; omega

theorem fine_ex {X : ℤ × ℤ} {d : ℕ} {s : Win.Step} : s ∈ fine X d ↔ ∃ t : ℕ, t < 3 ∧ s = Win.stp (org X d t) d := by
  unfold fine
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | h | h)
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
  · rintro ⟨t, t3, h⟩
    interval_cases t
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

theorem co_passUD {a b a' b' : ℤ} {s : Win.Step} (h : s ∈ sides ((a, b), true)) (h' : s ∈ sides ((a', b'), false)) :
    co ((a, b), true) = co ((a', b'), false) ∨ ∃ X : ℤ × ℤ, ∃ d < 3, s ∈ fine X d ∧ ((X, d) : Win.Step) ∈ sides (co ((a, b), true)) ∧ ((X, d) : Win.Step) ∈ sides (co ((a', b'), false)) := by
  obtain ⟨⟨p, r⟩, k⟩ := s
  rcases sides_cases h with ⟨-, e, c⟩ | ⟨t, -⟩
  swap
  · exact absurd t (by decide)
  rcases sides_cases h' with ⟨t, -⟩ | ⟨-, c'⟩
  · exact absurd t (by decide)
  rcases c with ⟨rfl, c⟩ | ⟨rfl, c⟩ | ⟨rfl, c⟩
  · by_cases z : r % 3 = 0
    · refine .inr ⟨(p / 3, r / 3), 0, by omega, fine_ex.2 ⟨(p % 3).toNat, by omega, ?_⟩, ?_, ?_⟩
      · simp [Win.stp, org, go, U] <;> omega
      · rw [co_up]; split_ifs <;> simp [sides] <;> omega
      · rw [co_dn]; split_ifs <;> simp [sides] <;> omega
    · left; rw [co_up, co_dn]; split_ifs <;> simp <;> omega
  · by_cases z : p % 3 = 0
    · refine .inr ⟨(p / 3, r / 3), 1, by omega, fine_ex.2 ⟨(r % 3).toNat, by omega, ?_⟩, ?_, ?_⟩
      · simp [Win.stp, org, go, U] <;> omega
      · rw [co_up]; split_ifs <;> simp [sides] <;> omega
      · rw [co_dn]; split_ifs <;> simp [sides] <;> omega
    · left; rw [co_up, co_dn]; split_ifs <;> simp <;> omega
  · by_cases z : (p + r) % 3 = 0
    · refine .inr ⟨((p + r % 3) / 3, r / 3), 2, by omega, fine_ex.2 ⟨(r % 3).toNat, by omega, ?_⟩, ?_, ?_⟩
      · simp [Win.stp, org, go, U] <;> omega
      · rw [co_up]; split_ifs <;> simp [sides] <;> omega
      · rw [co_dn]; split_ifs <;> simp [sides] <;> omega
    · left; rw [co_up, co_dn]; split_ifs <;> simp <;> omega

/-- a pass over a step stays in the coarse triangle, or goes over a step of a coarse edge that is a side of both coarse triangles -/
theorem co_pass {T T' : Tri} {s : Win.Step} (h : s ∈ sides T) (h' : s ∈ sides T') :
    co T = co T' ∨ ∃ X : ℤ × ℤ, ∃ d < 3, s ∈ fine X d ∧ ((X, d) : Win.Step) ∈ sides (co T) ∧ ((X, d) : Win.Step) ∈ sides (co T') := by
  obtain ⟨⟨a, b⟩, t⟩ := T; obtain ⟨⟨a', b'⟩, t'⟩ := T'
  cases t <;> cases t'
  · obtain ⟨⟨p, r⟩, k⟩ := s
    rcases sides_cases h with ⟨t, -⟩ | ⟨-, c⟩
    · exact absurd t (by decide)
    rcases sides_cases h' with ⟨t, -⟩ | ⟨-, c'⟩
    · exact absurd t (by decide)
    obtain rfl : a = a' := by omega
    obtain rfl : b = b' := by omega
    exact .inl rfl
  · rcases co_passUD h' h with k | ⟨X, d, d3, k1, k2, k3⟩
    · exact .inl k.symm
    · exact .inr ⟨X, d, d3, k1, k3, k2⟩
  · exact co_passUD h h'
  · obtain ⟨⟨p, r⟩, k⟩ := s
    rcases sides_cases h with ⟨-, e, c⟩ | ⟨t, -⟩
    swap
    · exact absurd t (by decide)
    rcases sides_cases h' with ⟨-, e', c'⟩ | ⟨t, -⟩
    swap
    · exact absurd t (by decide)
    obtain rfl : a = a' := by omega
    obtain rfl : b = b' := by omega
    exact .inl rfl

end KagomeFront
#print axioms KagomeFront.windT_jump
#print axioms KagomeFront.at_co
#print axioms KagomeFront.co_pass
