/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WholeNext
import KagomeFront.GoodFine
import KagomeFront.Success
import KagomeFront.PictureFall

/-! # One unit between boards, with its probabilities (line A): the real `Fall`

`Board.fall`: for every board that is `Sound` (invariant, plan `l`, class `(T, N)`, parity), whose front is nine steps before the target line, whose last 34 edges have directions `≥ g - 1` and whose plan is cheap enough
to stay in front of the base path, there are seven results (six losses, one success; those that do not occur have the probability `0`) with

* probabilities that are `0` or at least `10^-24` and add up to `1`,
* boards that are `Sound` again, reached by `Ahead` or `Renew`, with the same final direction,
* costs that rise by at most a constant and fall on average by at least `800` thousandths.

Hypothesis: `BeginningsK`. -/

namespace KagomeFront

open Pic Cost Finset

theorem zip_range (e : ℕ) : ∀ (ps cs : List ℕ) (n : ℕ), cs.length = ps.length → ps.length ≤ n → ∑ i ∈ range n, ps.getD i 0 * (cs.getD i 0 + e) = (List.zipWith (fun p c => p * (c + e)) ps cs).sum
  | [], cs, n, _, _ => by simp
  | p :: ps, [], _, h, _ => by simp at h
  | p :: ps, c :: cs, 0, _, h => by simp at h
  | p :: ps, c :: cs, n + 1, h, hn => by
    rw [Finset.sum_range_succ', List.zipWith_cons_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [zip_range e ps cs n (by simpa using h) (by simpa using hn), Nat.add_comm]

theorem sum_range_getD : ∀ (ps : List ℕ) (n : ℕ), ps.length ≤ n → ∑ i ∈ range n, ps.getD i 0 = ps.sum
  | [], n, _ => by simp
  | p :: ps, 0, h => by simp at h
  | p :: ps, n + 1, hn => by
    rw [Finset.sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [sum_range_getD ps n (by simpa using hn), Nat.add_comm]

/-- the number of steps, the smallest probability and the mean gain of the units `K_0, ..., K_3` -/
theorem unit_numbers (K : ℕ) : 10000 ^ (losses K).length ≤ 10 ^ 24 ∧ 800 * 10000 ^ (losses K).length ≤ full (losses K) * (1000 * edgesK K) ∧ (probs (losses K)).length ≤ 6 := by
  rcases K with _ | _ | _ | K
  · decide
  · decide
  · decide
  · change 10000 ^ 3 ≤ 10 ^ 24 ∧ 800 * 10000 ^ 3 ≤ full [434, 434, 434] * (1000 * 1) ∧ (probs [434, 434, 434]).length ≤ 6; decide

/-- the arithmetic of one unit: `P i` the numerators of the losses, `F` of the success, `Z` their sum -/
theorem unit_mean {P v c : ℕ → ℕ} {F Z V H W S G E : ℕ} (hZ : 0 < Z) (hP : (∑ i ∈ range 6, P i) + F = Z) (hv : ∀ i, i < 6 → P i ≠ 0 → v i ≤ c i + E) (hs : ∑ i ∈ range 6, P i * (c i + E) = S) (hw : W + H = V)
    (h8 : S + F * G ≤ V * (∑ i ∈ range 6, P i) + F * H) (hG : 800 * Z ≤ F * G) :
    (∑ i ∈ range 6, (P i : ℝ) / Z * ((v i : ℝ) - V)) + (F : ℝ) / Z * ((W : ℝ) - V) ≤ -800 := by
  have z : (0 : ℝ) < Z := by exact_mod_cast hZ
  have a : ∑ i ∈ range 6, (P i : ℝ) / Z * ((v i : ℝ) - V) ≤ ∑ i ∈ range 6, ((P i : ℝ) * ((c i : ℝ) + E) - P i * V) / Z := by
    refine Finset.sum_le_sum fun i hi => ?_
    rcases Nat.eq_zero_or_pos (P i) with h | h
    · simp [h]
    · have q : (v i : ℝ) ≤ c i + E := by exact_mod_cast hv i (Finset.mem_range.1 hi) (by omega)
      have p : (0 : ℝ) < P i := by exact_mod_cast h
      rw [div_mul_eq_mul_div, ← mul_sub]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) p.le) z.le
  have b : ∑ i ∈ range 6, ((P i : ℝ) * ((c i : ℝ) + E) - P i * V) / Z = ((S : ℝ) - (∑ i ∈ range 6, (P i : ℝ)) * V) / Z := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hs]; push_cast; rfl
  have h8' : (S : ℝ) + F * G ≤ V * (∑ i ∈ range 6, (P i : ℝ)) + F * H := by exact_mod_cast h8
  have hG' : (800 : ℝ) * Z ≤ F * G := by exact_mod_cast hG
  have hw' : (W : ℝ) - V = -H := by rw [← hw]; push_cast; ring
  rw [b] at a
  rw [hw']
  have key : ((S : ℝ) - (∑ i ∈ range 6, (P i : ℝ)) * V) / Z + (F : ℝ) / Z * -(H : ℝ) ≤ -800 := by
    rw [div_mul_eq_mul_div, ← add_div, div_le_iff₀ z]; linarith
  linarith

/-- one result of a unit: the new board with its plan, its class and its cost -/
structure Board.Result (B : Board) where
  t : Board
  l : List ℕ
  T : ℕ
  N : ℕ
  way : Ahead B t ∨ Renew B t
  g : t.g = B.g
  sound : t.Sound l T N

def Board.Result.cost {B : Board} (R : B.Result) : ℕ := oldCost ⟨true, R.l, 0⟩ R.T R.N

/-- **(8.1) with Lemmas 7.2 to 7.4 and 8.2 to 8.5, line A, as one step of a walk between boards.**  Index `6`: the unit is completed. -/
theorem Board.fall (hb : BeginningsK) : ∃ J₀ J₁ : ℕ, ∀ (B : Board) (l : List ℕ) (T N : ℕ), B.Sound l T N → 9 ≤ B.rr → (∀ j, j < 34 → B.g - 1 ≤ B.Γ.D (B.o - 1 - j)) →
    ((oldCost ⟨true, l, 0⟩ T N + J₀ : ℕ) : ℤ) ≤ 616177 * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) →
    ∃ (p : Fin 7 → ℝ) (R : Fin 7 → B.Result), (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, p i = 0 ∨ 1 / 10 ^ 24 ≤ p i) ∧ (∀ i, (R i).cost ≤ oldCost ⟨true, l, 0⟩ T N + J₁) ∧
      ∑ i, p i * (((R i).cost : ℝ) - (oldCost ⟨true, l, 0⟩ T N : ℕ)) ≤ -800 ∧
      1 / 10 ^ 24 ≤ p 6 ∧ ∃ (m : ℕ) (h : B.o + m < B.n), 1 ≤ m ∧ m ≤ 2 ∧ (R 6).t = B.go m h ∧ (N ≠ 0 → l.tail = [] → m = 2) := by
  obtain ⟨J, C, U⟩ := unit_whole hb
  refine ⟨J + 64 * 616177 + C, C + allow, fun B l T N S rm low cheap => ?_⟩
  obtain ⟨r, G⟩ := Board.Fine.good (J := J + 64 * 616177) (by omega) S.fine rm S.rays S.pos S.pos' S.kind low (by push_cast at cheap ⊢; omega)
  obtain ⟨m, h, l', T', N', m1, m2, S', hc, two⟩ := S.success rm
  have even : ¬ (unitK ⟨true, l, 0⟩ N = 3 ∧ N = 1) := by
    rintro ⟨a, rfl⟩
    rcases l with _ | ⟨L, _ | ⟨L', q⟩⟩
    · have q := S.rays.1
      have on := B.o_lt
      rw [dirs_sum, List.sum_nil] at q
      omega
    · rw [Board.unit_one] at a; simp at a
    · have o := S.odd rfl (by simp)
      have o : L % 2 = 1 := o
      rw [Board.unit_more, if_neg (by omega), if_pos o] at a; omega
  have u := (U B l r T N S.fine rm (G.mono (by omega))).resolve_left even
  obtain ⟨cs, c1, c2, c4, c3⟩ := u
  obtain ⟨s1, s2, s3⟩ := probs_sum (unitK ⟨true, l, 0⟩ N)
  obtain ⟨n1, n2, n3⟩ := unit_numbers (unitK ⟨true, l, 0⟩ N)
  generalize probs (losses (unitK ⟨true, l, 0⟩ N)) = ps at c1 c2 c3 c4 s1 s3 n3
  generalize full (losses (unitK ⟨true, l, 0⟩ N)) = F at c3 s1 s2 n2
  generalize hZ : 10000 ^ (losses (unitK ⟨true, l, 0⟩ N)).length = Z at s1 n1 n2
  have Z0 : 0 < Z := by rw [← hZ]; positivity
  -- the boards
  let R₀ : B.Result := ⟨B.go m h, l', T', N', Or.inl (Board.go_ahead m1 m2 h), rfl, S'⟩
  have ex : ∀ i, ∃ R : B.Result, i < ps.length → R.cost ≤ cs.getD i 0 + allow := fun i => by
    by_cases hi : i < ps.length
    · have b := c4 i hi
      obtain ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6⟩ := c2 i hi (by push_cast at cheap ⊢; omega)
      exact ⟨⟨t, l₁, T₁, N₁, Or.inr w, g, ⟨Ft, a1, a2, a3, a4, fun k => absurd k a5⟩⟩, fun _ => a6⟩
    · exact ⟨R₀, fun k => absurd k hi⟩
  choose Rf hR using ex
  have cost₀ : R₀.cost + H wA (unitK ⟨true, l, 0⟩ N) T N (if Beg.lone ⟨true, l, 0⟩ then 4 else l.headD 0 - 1) = oldCost ⟨true, l, 0⟩ T N := hc
  let p : ℕ → ℝ := fun i => if i = 6 then (F : ℝ) / Z else ((ps.getD i 0 : ℕ) : ℝ) / Z
  let R : ℕ → B.Result := fun i => if i < ps.length then Rf i else R₀
  have z : (0 : ℝ) < Z := by exact_mod_cast Z0
  have zb : (Z : ℝ) ≤ 10 ^ 24 := by exact_mod_cast n1
  have big : ∀ x : ℕ, 0 < x → 1 / 10 ^ 24 ≤ (x : ℝ) / Z := fun x hx => by
    have : (1 : ℝ) ≤ x := by exact_mod_cast hx
    exact div_le_div₀ (by linarith) this z zb
  have p6 : p 6 = (F : ℝ) / Z := if_pos rfl
  have pi : ∀ i, i < 6 → p i = ((ps.getD i 0 : ℕ) : ℝ) / Z := fun i hi => if_neg (by omega)
  have R6 : R 6 = R₀ := if_neg (by omega)
  have sm := sum_range_getD ps 6 n3
  refine ⟨fun i => p i, fun i => R i, fun i => ?_, ?_, fun i => ?_, fun i => ?_, ?_, ?_, m, h, m1, m2, ?_, two⟩
  · change 0 ≤ p i
    simp only [p]; split_ifs <;> positivity
  · rw [Fin.sum_univ_eq_sum_range p 7, Finset.sum_range_succ, p6, Finset.sum_congr rfl (fun i hi => pi i (Finset.mem_range.1 hi)), ← Finset.sum_div, ← add_div, div_eq_one_iff_eq z.ne']
    rw [← s1, ← sm]; push_cast; rfl
  · change p i = 0 ∨ 1 / 10 ^ 24 ≤ p i
    simp only [p]
    split_ifs with c
    · exact Or.inr (big F s2)
    · rcases Nat.lt_or_ge (i : ℕ) ps.length with c' | c'
      · right
        rw [List.getD_eq_getElem _ _ c']
        exact big _ (s3 _ (List.getElem_mem c'))
      · left; rw [List.getD_eq_default _ _ c']; simp
  · change (R i).cost ≤ _
    simp only [R]
    split_ifs with c
    · have := hR i c; have := c4 i c; omega
    · omega
  · have key := unit_mean (P := fun i => ps.getD i 0) (v := fun i => (R i).cost) (c := fun i => cs.getD i 0) (E := allow) (W := R₀.cost) Z0 (by rw [sm]; exact s1) (fun i _ hp => by
      have c : i < ps.length := by
        by_contra c
        exact hp (List.getD_eq_default _ _ (by omega))
      change (R i).cost ≤ _
      simp only [R, if_pos c]
      exact hR i c) (zip_range allow ps cs 6 c1 n3) cost₀ (by rw [sm]; exact c3) n2
    have e : ∑ i : Fin 7, p i * (((R i).cost : ℝ) - (oldCost ⟨true, l, 0⟩ T N : ℕ)) = ∑ i ∈ range 7, p i * (((R i).cost : ℝ) - (oldCost ⟨true, l, 0⟩ T N : ℕ)) :=
      Fin.sum_univ_eq_sum_range (fun i => p i * (((R i).cost : ℝ) - (oldCost ⟨true, l, 0⟩ T N : ℕ))) 7
    change ∑ i : Fin 7, p i * (((R i).cost : ℝ) - (oldCost ⟨true, l, 0⟩ T N : ℕ)) ≤ -800
    rw [e, Finset.sum_range_succ, p6, R6]
    refine le_trans (le_of_eq ?_) key
    congr 1
  · change 1 / 10 ^ 24 ≤ p 6
    rw [p6]; exact big F s2
  · change (R 6).t = _
    rw [R6]

end KagomeFront
