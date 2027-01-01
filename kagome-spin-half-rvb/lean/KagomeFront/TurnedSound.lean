/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.TurnedReady
import KagomeFront.LegalRays

/-! # Step (b): the plan of the new board, its class and its parity

`Board.turn_rays`: the new plan is `[n - o]` (start at the front or before it) or the old list of rays with the last two rays `L, q` replaced by the one ray `L + M`; its class exists, and the parity that Section 8 uses (one edge
of the present ray cut and more rays ahead: an odd number of its edges is left) is inherited.  `not_late`: after a raise the next raise is not due at once.  `ready_sound`: this together with `ready_move`. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Pic

/-- every board has a class -/
theorem Board.kind_ex (B : Board) : ∃ T N, B.Kind T N := by
  classical
  by_cases h : ∃ r, r < B.o - B.a ∧ B.back r ≠ 0
  · refine ⟨if B.back (Nat.find h) = 1 then 1 else 0, min (Nat.find h) 3, Or.inl ⟨Nat.find h, (Nat.find_spec h).1, ⟨fun j hj => ?_, (Nat.find_spec h).2, rfl, rfl⟩⟩⟩
    by_contra q
    exact Nat.find_min h hj ⟨by have := (Nat.find_spec h).1; omega, q⟩
  · exact ⟨0, min (B.o - B.a) 3, Or.inr ⟨fun j hj => by_contra fun q => h ⟨j, hj, q⟩, by omega, rfl⟩⟩

private theorem part_left (a b : List ℤ) {t : ℕ} (h : t < a.length) : (a ++ b).getD t 0 = a.getD t 0 := List.getD_append _ _ _ _ h
private theorem part_right (a b : List ℤ) {t : ℕ} (h : a.length ≤ t) : (a ++ b).getD t 0 = b.getD (t - a.length) 0 := List.getD_append_right _ _ _ _ h

private theorem part_one (d : ℤ) (q : ℕ) {t : ℕ} (h : t < q) : (dirs d [q]).getD t 0 = d := dirs_short (by simp) d t (by rw [dirs_sum]; simpa using h)

theorem Board.turn_rays {B B' : Board} {l : List ℕ} {T N e y m : ℕ} (Ry : B.Rays l) (pos : ∀ q ∈ l, 1 ≤ q) (pos' : ∀ q ∈ l.tail, 2 ≤ q) (Kd : B.Kind T N) (odd : N = 1 → l.tail ≠ [] → l.headD 0 % 2 = 1)
    (hg : B'.g = B.g + 1) (en : B'.o + e < B'.n) (last' : ∀ k, B'.o + e ≤ k → k < B'.n → B'.Γ.D k = B'.g) (dn : ∀ i, i < e → B'.Γ.D (B'.o + i) = B.Γ.D (y + i)) (yn : y + e < B.n)
    (last : ∀ k, y + e ≤ k → k < B.n → B.Γ.D k = B.g) (he : 0 < e → y = B.o ∧ B.Γ.D (y + e - 1) = B.g + 1) (m0 : B'.o = B'.a + m) (m1 : m ≤ y - B.a) (m2 : 0 < e → 2 ≤ m)
    (mD : ∀ j, j < m → B'.Γ.D (B'.o - 1 - j) = B.Γ.D (y - 1 - j)) :
    ∃ (l' : List ℕ) (T' N' : ℕ), B'.Rays l' ∧ (∀ q ∈ l', 1 ≤ q) ∧ (∀ q ∈ l'.tail, 2 ≤ q) ∧ B'.Kind T' N' ∧ (N' = 1 → l'.tail ≠ [] → l'.headD 0 % 2 = 1) ∧
      (e = 0 → l' = [B'.n - B'.o]) ∧ (0 < e → ∃ (r : List ℕ) (L q : ℕ), l = r ++ [L] ++ [q] ∧ l' = r ++ [L + (B'.n - B'.o - e)] ∧ r.sum + L = e) := by
  obtain ⟨T', N', K'⟩ := B'.kind_ex
  rcases Nat.eq_zero_or_pos e with e0 | e0
  · refine ⟨[B'.n - B'.o], T', N', ⟨by rw [dirs_sum]; simp, fun t ht => ?_⟩, fun q hq => ?_, fun q hq => by simp at hq, K', fun _ h => absurd rfl h, fun _ => rfl, fun h => by omega⟩
    · rw [part_one 0 _ ht, last' _ (by omega) (by omega), last' B'.o (by omega) (by omega), add_zero]
    · rw [List.mem_singleton] at hq; omega
  · obtain ⟨hy, he1⟩ := he e0
    subst hy
    have ln := Ry.1
    rw [dirs_sum] at ln
    have ne : l ≠ [] := by rintro rfl; simp at ln; omega
    have v0 := Ry.2 (e - 1) (by omega)
    have v1 := Ry.2 e (by omega)
    have v2 := Ry.2 (B.n - B.o - 1) (by omega)
    rw [show B.o + (e - 1) = B.o + e - 1 by omega, he1] at v0
    rw [last _ le_rfl yn] at v1
    rw [show B.o + (B.n - B.o - 1) = B.n - 1 by omega, last _ (by omega) (by omega)] at v2
    obtain ⟨s, q, rfl⟩ : ∃ s q, l = s ++ [q] := ⟨l.dropLast, l.getLast ne, (List.dropLast_append_getLast ne).symm⟩
    have ls : (dirs 0 s).length = s.sum := dirs_sum _ _
    have q1 : 1 ≤ q := pos q (by simp)
    rw [List.sum_append, List.sum_singleton] at ln
    rw [dirs_append] at v0 v1 v2
    rw [part_right _ _ (by omega), part_one _ _ (by omega)] at v2
    -- the last ray begins at the place `e`
    have es : s.sum = e := by
      rcases lt_trichotomy s.sum e with w | w | w
      · rw [part_right _ _ (by omega), part_one _ _ (by omega)] at v0; omega
      · exact w
      · rw [part_left _ _ (by omega)] at v1
        have a := dirs_gt s 0 e (by omega)
        omega
    have se : s ≠ [] := by rintro rfl; simp at es; omega
    obtain ⟨r, L, rfl⟩ : ∃ r L, s = r ++ [L] := ⟨s.dropLast, s.getLast se, (List.dropLast_append_getLast se).symm⟩
    rw [List.sum_append, List.sum_singleton] at es ls
    have lr : (dirs 0 r).length = r.sum := dirs_sum _ _
    set M := B'.n - B'.o - e with hM
    have L1 : 1 ≤ L := pos L (by simp)
    have split : dirs 0 (r ++ [L + M]) = dirs 0 (r ++ [L]) ++ dirs (0 - (r.length : ℤ)) [M] := by
      have one : ∀ d : ℤ, dirs d [L + M] = dirs d [L] ++ dirs d [M] := fun d => by
        show List.replicate (L + M) d ++ [] = (List.replicate L d ++ []) ++ (List.replicate M d ++ [])
        simp only [List.append_nil, List.replicate_add]
      rw [dirs_append, dirs_append, one, List.append_assoc]
    rw [part_left _ _ (by omega), dirs_append, part_right _ _ (by omega), part_one _ _ (by omega)] at v0
    have d0 : B'.Γ.D B'.o = B.Γ.D B.o := by have := dn 0 e0; rwa [Nat.add_zero, Nat.add_zero] at this
    refine ⟨r ++ [L + M], T', N', ⟨?_, fun t ht => ?_⟩, fun q' hq => ?_, fun q' hq => ?_, K', fun n1 tl => ?_, fun h => by omega, fun _ => ⟨r, L, q, rfl, rfl, es⟩⟩
    · rw [dirs_sum, List.sum_append, List.sum_singleton]; omega
    · rw [d0, split]
      rcases Nat.lt_or_ge t e with w | w
      · have o := Ry.2 t (by omega)
        rw [dirs_append, part_left _ _ (by omega)] at o
        rw [part_left _ _ (by omega), dn t w, o]
      · rw [part_right _ _ (by omega), part_one _ _ (by omega), last' _ (by omega) (by omega), hg]; exact v0
    · rcases List.mem_append.1 hq with w | w
      · exact pos q' (by simp [w])
      · rw [List.mem_singleton] at w; omega
    · cases r with
      | nil => simp at hq
      | cons x r' =>
        rcases List.mem_append.1 (show q' ∈ r' ++ [L + M] from hq) with w | w
        · exact pos' q' (by simp [w])
        · have := pos' L (by simp)
          rw [List.mem_singleton] at w; omega
    · cases r with
      | nil => exact absurd rfl tl
      | cons x r' =>
        refine odd ?_ (by simp)
        have m3 := m2 e0
        have bk : ∀ j, j < m → B'.back j = B.back j := fun j hj => by unfold Board.back; rw [mD j hj, d0]
        rcases K' with ⟨r₁, h1, C1⟩ | ⟨-, -, hN⟩
        · have r1 : r₁ = 1 := by have := C1.N; omega
          subst r1
          have z0 := C1.straight 0 (by omega)
          have z1 := C1.corner
          rw [bk 0 (by omega)] at z0
          rw [bk 1 (by omega)] at z1
          rcases Kd with ⟨r₂, h2, C2⟩ | ⟨z, -, -⟩
          · have r2 : r₂ = 1 := by
              rcases lt_trichotomy r₂ 1 with w | w | w
              · obtain rfl : r₂ = 0 := by omega
                exact absurd z0 C2.corner
              · exact w
              · exact absurd (C2.straight 1 w) z1
            rw [C2.N, r2]; rfl
          · exact absurd (z 1 (by omega)) z1
        · omega

section

variable {c : Params} {K Kf : ℝ} {Λ : Law} {ι : Type*} [Fintype ι] {C : Coins (State c K Kf Λ) ι} (h : Room c K Kf)

include h

/-- **After a raise the next one is not due at once**, at the front and at the node before it. -/
theorem not_late {s : State c K Kf Λ} (h5 : s.ph ≤ 5) (S : (ruleOf C).Sector c s) {y : ℕ} (o1 : y ≤ s.B.o) (o2 : s.B.o ≤ y + 1) : ¬ 2 * av s.B.g (s.B.Γ.p y) ≤ av (s.B.g + 1) (s.B.Γ.p y) := by
  intro q
  have hn := h.n; have hf := h.Kf2
  obtain ⟨S1, S2⟩ := S (by change s.ph ≤ 5; exact h5)
  rw [dir_g] at S1 S2
  change c.n / 524288 ≤ av (s.B.g - 1) (s.B.Γ.p s.B.o) at S1
  change c.n / 524288 ≤ av s.B.g (s.B.Γ.p s.B.o) at S2
  have l1 := (s.B.Γ.lip (s.B.g - 1) y (s.B.o - y) (by have := s.B.o_lt; omega)).2
  have l2 := (s.B.Γ.lip s.B.g y (s.B.o - y) (by have := s.B.o_lt; omega)).2
  rw [show y + (s.B.o - y) = s.B.o by omega] at l1 l2
  have t := advance_next s.B.g (s.B.Γ.p y)
  unfold av at S1 S2 q
  have a1 : (4 : ℤ) ≤ advance (s.B.g - 1) (s.B.Γ.p s.B.o) := by
    have : (4 : ℝ) ≤ ((advance (s.B.g - 1) (s.B.Γ.p s.B.o) : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  have a2 : (4 : ℤ) ≤ advance s.B.g (s.B.Γ.p s.B.o) := by
    have : (4 : ℝ) ≤ ((advance s.B.g (s.B.Γ.p s.B.o) : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  have q' : 2 * advance s.B.g (s.B.Γ.p y) ≤ advance (s.B.g + 1) (s.B.Γ.p y) := by exact_mod_cast q
  omega

/-- **Step (b) for the law:** the new board is `Fine` and `Tagged` with the base path of the phase, its plan has the rays `l'`, its class is `(T', N')` with the right parity, and the next raise is not due.  With the cost `V'` of
this plan this is `TurnMove`. -/
theorem ready_sound (K3 : 0 ≤ c.K₃) (hK : K ≤ c.η * Kf) {K' : ℝ} (hK' : 0 ≤ K') (hK2 : 2 + K' / c.η + K ≤ c.K₂) {s : State c K Kf Λ} (h4 : s.ph ≤ 4) (tn : s.turn) (ns : ¬ s.start) (sf : (ruleOf C).safe c s)
    (S : (ruleOf C).Sector c s) (R : Round s) (d : Due s) (E : s.B.Tagged s.tag) (U : s.B.Base s.ph) (F : s.B.Fine) (rd : s.B.Ready) {l : List ℕ} {T N : ℕ} (Ry : s.B.Rays l) (pos : ∀ q ∈ l, 1 ≤ q)
    (pos' : ∀ q ∈ l.tail, 2 ≤ q) (Kd : s.B.Kind T N) (odd : N = 1 → l.tail ≠ [] → l.headD 0 % 2 = 1) :
    ∃ (B' : Board) (tag' : ℕ → ℕ) (e : ℕ) (l' : List ℕ) (T' N' : ℕ), B'.g = s.B.g + 1 ∧ B'.o + e < B'.n ∧ B'.Tagged tag' ∧ B'.Base (s.ph + 1) ∧ B'.Fine ∧ B'.Rays l' ∧ (∀ q ∈ l', 1 ≤ q) ∧ (∀ q ∈ l'.tail, 2 ≤ q) ∧
      B'.Kind T' N' ∧ (N' = 1 → l'.tail ≠ [] → l'.headD 0 % 2 = 1) ∧ (e = 0 → l' = [B'.n - B'.o]) ∧ (0 < e → ∃ (r : List ℕ) (L q : ℕ), l = r ++ [L] ++ [q] ∧ l' = r ++ [L + (B'.n - B'.o - e)] ∧ r.sum + L = e) ∧
      ¬ 2 * av (B'.g - 1) (B'.Γ.p B'.o) ≤ av B'.g (B'.Γ.p B'.o) ∧
      ∀ (V' : ℝ) (mk : Λ.Mark), c.η * ((B'.n : ℝ) - B'.o) ≤ V' + K → V' ≤ c.η * ((B'.n : ℝ) - B'.o) + K + K' * e →
        ((∀ k, B'.o + 1 ≤ k → k < B'.n → B'.Γ.D k = B'.g) → V' ≤ c.η * ((B'.n : ℝ) - B'.o) + K) → Λ.legal (s.ph + 1) (s.clock + 1) False False False V' B' tag' mk →
        ∃ t : State c K Kf Λ, TurnMove s t ∧ t.B = B' ∧ t.tag = tag' ∧ t.V = V' := by
  obtain ⟨B', tag', e, y, F', g', en, last', tg, BB, ⟨o1, o2, yn, dn, last, he, fr, m, m0, m1, m2, mD⟩, H⟩ := ready_move h K3 hK hK' hK2 h4 tn ns sf S R d E U F rd
  obtain ⟨l', T', N', a1, a2, a3, a4, a5, a6, a7⟩ := Board.turn_rays Ry pos pos' Kd odd g' en last' dn yn last he m0 m1 m2 mD
  have nl : ¬ 2 * av (B'.g - 1) (B'.Γ.p B'.o) ≤ av B'.g (B'.Γ.p B'.o) := by
    rw [fr, g', show s.B.g + 1 - 1 = s.B.g by ring]; exact not_late h (by omega) S o1 o2
  exact ⟨B', tag', e, l', T', N', g', en, tg, BB, F', a1, a2, a3, a4, a5, a6, a7, nl, fun V' mk v1 v2 v3 leg => H V' False mk v1 v2 v3 (iff_of_false id nl) leg⟩

end

end KagomeFront
