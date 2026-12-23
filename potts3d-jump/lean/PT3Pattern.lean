/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Nodup
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Patterns of colours

Up to a renaming of the colours `≠ none` the colours of `k` sites are one of finitely many lists of numbers in which every new colour gets the next number (`0` is the
favoured colour). `chk P m k 0 []` evaluates `P` on all these lists (`m` = number of other colours); `pattern_of_chk`: then `P` holds for the renamed list.
-/

open Finset Function

namespace Potts

/-- Runs through all patterns; the last site comes first in the list. -/
def chk (P : List ℕ → Bool) (m : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, d => P d
  | k + 1, M, d => (List.range (M + 1)).all (fun c => chk P m k M (c :: d)) && (decide (m ≤ M) || chk P m k (M + 1) ((M + 1) :: d))

section
variable {T : Type*}

/-- Colour number `k`. -/
def gl (l : List T) : ℕ → Option T
  | 0 => none
  | k + 1 => l[k]?

theorem chk_sound [Fintype T] [DecidableEq T] {P : List ℕ → Bool} {m : ℕ} (hm : Fintype.card T = m) : ∀ (k M : ℕ) (d : List ℕ), chk P m k M d = true →
    ∀ l : List T, l.Nodup → l.length = M → (∀ i ∈ d, i ≤ M) → ∀ y : List (Option T), y.length = k →
      ∃ (l' : List T) (d' : List ℕ), l'.Nodup ∧ P d' = true ∧ (∀ i ∈ d', i ≤ l'.length) ∧ y.reverse ++ d.map (gl l) = d'.map (gl l') := by
  intro k
  induction k with
  | zero =>
    intro M d h l hl hM hd y hy
    rw [List.length_eq_zero_iff] at hy
    subst hy
    exact ⟨l, d, hl, h, fun i hi => hM ▸ hd i hi, by simp⟩
  | succ k ih =>
    intro M d h l hl hM hd y hy
    obtain ⟨a, as, rfl⟩ : ∃ a as, y = a :: as := by cases y with | nil => simp at hy | cons a as => exact ⟨a, as, rfl⟩
    have has : as.length = k := by simpa using hy
    simp only [chk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    by_cases ha : ∃ c ≤ M, a = gl l c
    · obtain ⟨c, hc, rfl⟩ := ha
      obtain ⟨l', d', q1, q2, q3, q4⟩ := ih M (c :: d) (h1 c (by omega)) l hl hM (by simpa using ⟨hc, hd⟩) as has
      exact ⟨l', d', q1, q2, q3, by rw [← q4]; simp⟩
    · push Not at ha
      obtain ⟨t, rfl⟩ : ∃ t, a = some t := by
        rcases a with _ | t
        · exact absurd rfl (ha 0 (Nat.zero_le _))
        · exact ⟨t, rfl⟩
      have ht : t ∉ l := fun hmem => by
        obtain ⟨i, hi, hi'⟩ := List.mem_iff_getElem.1 hmem
        exact ha (i + 1) (by omega) (by simp [gl, List.getElem?_eq_getElem hi, hi'])
      have hl' : (l ++ [t]).Nodup := by
        rw [List.nodup_append]; exact ⟨hl, by simp, fun a' ha' b' hb' => by
          rw [List.mem_singleton] at hb'; subst hb'; exact fun h => ht (h ▸ ha')⟩
      have hlen : (l ++ [t]).length = M + 1 := by simp [hM]
      have hcard : M + 1 ≤ m := by rw [← hm, ← hlen]; exact hl'.length_le_card
      have h3 := h2.resolve_left (by omega)
      obtain ⟨l', d', q1, q2, q3, q4⟩ := ih (M + 1) ((M + 1) :: d) h3 (l ++ [t]) hl' hlen
        (by simpa using fun i hi => (hd i hi).trans (Nat.le_succ M)) as has
      refine ⟨l', d', q1, q2, q3, ?_⟩
      rw [← q4]
      have e1 : gl (l ++ [t]) (M + 1) = some t := by simp [gl, ← hM]
      have e2 : d.map (gl (l ++ [t])) = d.map (gl l) := List.map_congr_left fun i hi => by
        have := hd i hi
        rcases i with _ | i
        · rfl
        · simp only [gl]; rw [List.getElem?_append_left (by omega)]
      simp [e1, e2]

/-- **Renaming.** -/
theorem pattern_of_chk {P : List ℕ → Bool} {m k : ℕ} (h : chk P m k 0 [] = true) (y : List (Option (Fin m))) (hy : y.length = k) :
    ∃ e : Option (Fin m) → ℕ, Injective e ∧ e none = 0 ∧ (∀ F : ℕ → ℝ, ∑ c, F (e c) = ∑ i ∈ range (m + 1), F i) ∧ P (y.map e).reverse = true := by
  obtain ⟨l, d, q1, q2, q3, q4⟩ := chk_sound (T := Fin m) (Fintype.card_fin m) k 0 [] h [] List.nodup_nil rfl (by simp) y hy
  set L := l ++ (univ.toList.filter fun t => t ∉ l) with hL
  have hmem : ∀ t, t ∈ L := fun t => by by_cases ht : t ∈ l <;> simp [hL, ht]
  have hnd : L.Nodup := by
    rw [hL, List.nodup_append]
    refine ⟨q1, (nodup_toList _).filter _, fun a ha b hb => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq] at hb
    exact fun h => hb.2 (h ▸ ha)
  have hlen : L.length = m := by
    have h1 : L.toFinset = univ := by ext t; simp [hmem t]
    rw [← List.toFinset_card_of_nodup hnd, h1, card_univ, Fintype.card_fin]
  refine ⟨fun c => match c with | none => 0 | some t => L.idxOf t + 1, ?_, rfl, fun F => ?_, ?_⟩
  · intro a b hab
    rcases a with _ | a <;> rcases b with _ | b <;> simp only [Nat.add_right_cancel_iff] at hab
    · rfl
    · omega
    · omega
    · exact congrArg some ((List.idxOf_inj (hmem a)).1 hab)
  · rw [Fintype.sum_option, sum_range_succ', add_comm]
    congr 1
    refine sum_bij (fun t _ => L.idxOf t) (fun t _ => ?_) (fun a _ b _ hab => (List.idxOf_inj (hmem a)).1 hab) (fun i hi => ?_) fun _ _ => rfl
    · exact mem_range.2 ((List.idxOf_lt_length_of_mem (hmem t)).trans_eq hlen)
    · have hi' : i < L.length := by rw [hlen]; exact mem_range.1 hi
      exact ⟨L[i], mem_univ _, hnd.idxOf_getElem i hi'⟩
  · have h1 : ∀ i ∈ d, (fun c : Option (Fin m) => match c with | none => 0 | some t => L.idxOf t + 1) (gl l i) = i := fun i hi => by
      have h2 := q3 i hi
      rcases i with _ | i
      · rfl
      · have h3 : i < l.length := by omega
        have h4 : i < L.length := by rw [hL, List.length_append]; omega
        have h5 : l[i] = L[i] := by simp only [hL]; rw [List.getElem_append_left h3]
        simp only [gl, List.getElem?_eq_getElem h3]
        rw [h5, hnd.idxOf_getElem i h4]
    rw [← List.map_reverse, show y.reverse = d.map (gl l) by simpa using q4, List.map_map]
    refine Eq.mp (congrArg (fun z => P z = true) ?_) q2
    exact ((List.map_congr_left (g := id) h1).trans (List.map_id d)).symm
end

/-- Position in a list, by tests of equality. -/
def ix {C : Type*} [DecidableEq C] (a : C) : List C → ℕ
  | [] => 0
  | b :: bs => if a = b then 0 else ix a bs + 1

/-- The code of a pattern, digits to the bases 2, 3, 4, ...; `seen` starts with the favoured colour, `r` with 2. -/
def cd {C : Type*} [DecidableEq C] (seen : List C) : List C → ℕ → ℕ → ℕ
  | [], _, n => n
  | a :: as, r, n => cd (if ix a seen < seen.length then seen else seen ++ [a]) as (r + 1) (r * n + ix a seen)

theorem ix_map {C D : Type*} [DecidableEq C] [DecidableEq D] {e : C → D} (he : Injective e) (a : C) (l : List C) : ix (e a) (l.map e) = ix a l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [ix, he.eq_iff, ih]

theorem cd_map {C D : Type*} [DecidableEq C] [DecidableEq D] {e : C → D} (he : Injective e) (l : List C) :
    ∀ (seen : List C) (r n : ℕ), cd (seen.map e) (l.map e) r n = cd seen l r n := by
  induction l with
  | nil => intro _ _ _; rfl
  | cons a l ih =>
    intro seen r n
    simp only [cd, List.map_cons, ix_map he, List.length_map]
    split_ifs
    · exact ih _ _ _
    · rw [← ih, List.map_append]; rfl

end Potts
