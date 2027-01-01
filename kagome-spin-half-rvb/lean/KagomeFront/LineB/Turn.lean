/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LineB.Law

/-! # Step (b) and the step after a failed try, for every line

`turned_f`: `TurnedF`.  `fails_f`: `FailsF` (needs nothing of the cost). -/

namespace KagomeFront

open Pic Cost

/-- **Step (b)**: if the raise is due there is a next state. -/
theorem turned_lawF {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} (P : Fare f η) {c : Params} {K Kf : ℝ} (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (K3 : 0 ≤ c.K₃) (hf : K ≤ c.η * Kf) (h2 : 8 + K ≤ c.K₂) {ι : Type*} [Fintype ι]
    (C : Coins (State c K Kf (lawF f c.n)) ι) {s : State c K Kf (lawF f c.n)} (h4 : s.ph ≤ 4) (ns : ¬ s.start) (tn : s.turn) (sf : (ruleOf C).safe c s) (R : Round s) (S : (ruleOf C).Sector c s) (d : Due s) :
    ∃ t : State c K Kf (lawF f c.n), TurnMove s t := by
  obtain ⟨E, U, Sm, tu, l, T, N, So, -⟩ := s.legal.2 ns (by omega)
  have rd := (tu.1 tn).2.2
  have e1 := P.nonneg
  have e0 : (η : ℝ) ≠ 0 := by have := P.pos; exact_mod_cast this.ne'
  obtain ⟨B', tag', e, y, F', g', en, last', tg, BB, ⟨o1, o2, yn, dn, last, he, fr, m, m0, m1, m2, mD⟩, H⟩ :=
    ready_move Rm K3 hf (K' := 6 * (η : ℝ)) (by linarith) (by rw [hη, mul_div_assoc, div_self e0]; linarith) h4 tn ns sf S R d E U So.fine rd
  obtain ⟨l', T', N', a1, a2, a3, a4, a5, a6, a7⟩ := Board.turn_rays So.rays So.pos So.pos' So.kind So.odd g' en last' dn yn last he m0 m1 m2 mD
  have nl : ¬ 2 * av (B'.g - 1) (B'.Γ.p B'.o) ≤ av B'.g (B'.Γ.p B'.o) := by
    rw [fr, g', show s.B.g + 1 - 1 = s.B.g by ring]; exact not_late Rm (by omega) S o1 o2
  have on := B'.o_lt
  have so := s.B.o_lt
  have am := F'.a_lt
  have hT : T' < 2 := by have := a4.small.1; omega
  have ln := a1.1
  rw [dirs_sum] at ln
  have cn : ((B'.n - B'.o : ℕ) : ℝ) = (B'.n : ℝ) - B'.o := by rw [Nat.cast_sub on.le]
  -- the cost
  have up := P.le l' T' N' a4.small.1 a4.small.2
  rw [ln] at up
  have few : l'.length ≤ e + 1 := by
    rcases Nat.eq_zero_or_pos e with e0 | e0
    · rw [a6 e0]; simp
    · obtain ⟨r, L, q, r1, r2, r3⟩ := a7 e0
      have := List.length_le_sum_of_one_le (r ++ [L]) (fun x hx => So.pos x (by rw [r1]; exact List.mem_append_left _ hx))
      rw [List.length_append, List.sum_append, List.length_singleton, List.sum_singleton] at this
      rw [r2, List.length_append, List.length_singleton]; omega
  clear a7
  have up1 : (f l' T' N' : ℕ) ≤ η * (B'.n - B'.o) + 6 * η * (e + 1) := le_trans up (Nat.add_le_add_left (Nat.mul_le_mul_left _ few) _)
  have up1 : ((f l' T' N' : ℕ) : ℝ) ≤ η * ((B'.n - B'.o : ℕ) : ℝ) + 6 * η * ((e : ℝ) + 1) := by exact_mod_cast up1
  -- the chain
  have nodes := Walk.back_nodes (P := s.B.Γ) (P' := B'.Γ) (y := y) (y' := B'.o) (m := m) (by omega) on.le (by omega) (by omega) fr mD
  have Sm' : B'.Small c.n := by
    refine ⟨fun i i1 i2 j => ?_, fun j => ?_⟩
    · have := nodes (B'.o - i) (by omega)
      rw [show B'.o - (B'.o - i) = i by omega] at this
      rw [this]; exact Sm.chain _ (by omega) (by omega) j
    · rw [fr]
      rcases Nat.lt_or_ge y s.B.o with q | q
      · have := Sm.chain y (by omega) q j; linarith
      · rw [show y = s.B.o by omega]; exact Sm.front j
  have v1 : c.η * ((B'.n : ℝ) - B'.o) ≤ ((f l' T' N' : ℕ) : ℝ) + K := by
    have a := P.ge l' T' N' a4.small.1 a3
    have a : (η : ℝ) * (l'.sum : ℕ) ≤ (f l' T' N' : ℕ) + 14 * η := by exact_mod_cast a
    rw [hη, ← cn, ← ln]; linarith
  have v2 : ((f l' T' N' : ℕ) : ℝ) ≤ c.η * ((B'.n : ℝ) - B'.o) + K + 6 * η * e := by rw [hη, ← cn]; linarith
  have v3 : (∀ k, B'.o + 1 ≤ k → k < B'.n → B'.Γ.D k = B'.g) → ((f l' T' N' : ℕ) : ℝ) ≤ c.η * ((B'.n : ℝ) - B'.o) + K := fun h => by
    have two := Board.two_rays a1 a2 h
    have a := le_trans up (Nat.add_le_add_left (Nat.mul_le_mul_left (6 * η) two) _)
    have a : ((f l' T' N' : ℕ) : ℝ) ≤ η * ((B'.n - B'.o : ℕ) : ℝ) + 6 * η * 2 := by exact_mod_cast a
    rw [hη, ← cn]; linarith
  have leg : (lawF f c.n).legal (s.ph + 1) (s.clock + 1) False False False ((f l' T' N' : ℕ) : ℝ) B' tag' () :=
    ⟨fun h => by first | exact h.elim | exact h.elim False.elim (fun h => absurd h (Nat.succ_ne_zero _)), fun _ _ => ⟨tg, BB, Sm', ⟨fun h => h.elim, fun h => h.1⟩, l', T', N', ⟨F', a1, a2, a3, a4, a5⟩, rfl⟩⟩
  obtain ⟨t, M, -⟩ := H _ False () v1 v2 v3 (iff_of_false id nl) leg
  exact ⟨t, M⟩

/-- **`TurnedF`** (Law): the constants are those of `Room`, `K` at least fourteen edges, `K <= η Kf`, `8 + K <= K_2` -/
theorem turned_f {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} (P : Fare f η) {c : Params} {K Kf : ℝ} (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (K3 : 0 ≤ c.K₃) (hf : K ≤ c.η * Kf) (h2 : 8 + K ≤ c.K₂) (ι : Type) [Fintype ι] : TurnedF f c K Kf ι :=
  fun C s h4 ns _ tn sf R S d => by
    obtain ⟨t, M⟩ := turned_lawF P Rm hη hK K3 hf h2 C h4 ns tn sf R S d
    exact ⟨{ C with next := fun _ _ => t }, fun _ => M⟩

/-- a new start after a failed try -/
theorem fails_f {f : List ℕ → ℕ → ℕ → ℕ} {c : Params} {K Kf : ℝ} {ι : Type} [Fintype ι] : FailsF f c K Kf ι := by
  intro C s fa
  have p0 : s.ph = 0 := fa.1
  obtain ⟨i, i', e, hi⟩ := s.below (by omega)
  have hi := hi p0
  have B := s.legal.1 (Or.inr p0)
  rw [e] at B
  have b5 : ((i : ℝ) + i') ≤ c.n / 4 := by
    have a : advance 5 ((i' : ℤ), -(i : ℤ) - i') = i + i' := by unfold advance adv; norm_num; ring
    have h := (abs_le.1 (B 5)).2
    unfold av at h
    rw [a] at h
    exact_mod_cast h
  have m1 : min i i' ≤ i := min_le_left _ _
  have m2 : min i i' ≤ i' := min_le_right _ _
  have m3 : min i i' = i ∨ min i i' = i' := by omega
  generalize min i i' = m at m1 m2 m3
  have K0 : 0 ≤ c.K₂ := (abs_nonneg _).trans hi
  obtain ⟨t, t1, -, t3⟩ := lawF_start (f := f) (c := c) (K := K) (Kf := Kf) (i := m) (i' := m) (by simpa using K0) (fun j => by
    have h : advance j ((m : ℤ), -(m : ℤ) - m) ≤ i + i' ∧ -((i : ℤ) + i') ≤ advance j ((m : ℤ), -(m : ℤ) - m) := by
      change adv j (m : ℤ) (-(m : ℤ) - m) ≤ _ ∧ _ ≤ adv j (m : ℤ) (-(m : ℤ) - m)
      unfold adv
      split_ifs <;> constructor <;> omega
    have h1 : av j ((m : ℤ), -(m : ℤ) - m) ≤ i + i' := by unfold av; exact_mod_cast h.1
    have h2 : -((i : ℝ) + i') ≤ av j ((m : ℤ), -(m : ℤ) - m) := by unfold av; exact_mod_cast h.2
    rw [abs_le]; constructor <;> linarith)
  have x0 : ∀ x y : ℤ, av 0 (x, y) = x := fun x y => by unfold av advance adv; simp
  refine ⟨{ C with next := fun _ _ => t }, fun _ => ⟨t1, ?_, ?_⟩⟩
  · change av 0 (s.B.Γ.p s.B.a) - c.K₂ * (s.clock + 1) ≤ av 0 (t.B.Γ.p t.B.a)
    rw [t3, e, x0, x0]
    have k : (0 : ℝ) ≤ c.K₂ * s.clock := mul_nonneg K0 (Nat.cast_nonneg _)
    have d := (abs_le.1 hi).1
    push_cast
    rcases m3 with rfl | rfl <;> nlinarith
  · change av 0 (t.B.Γ.p t.B.a) ≤ av 0 (s.B.Γ.p s.B.a)
    rw [t3, e, x0, x0]
    exact_mod_cast m2

end KagomeFront
