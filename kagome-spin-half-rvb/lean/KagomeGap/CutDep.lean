import KagomeGap.CutGeo

/-! Rows, heights and the depth of the steps of `K'` (Section 4). -/

namespace KagomeGap.Kagome
open Finset

/-- the row of a step of `K'` -/
def rwl (m : Bool) (j : ℕ) (s : Site) : ℕ := ((ht (trS m s) - 3 * j + 2) / 3).toNat

theorem line_row {l : ℕ} {m : Bool} {i a j b : ℕ} {s : Site} (h : s ∈ lineK l m i a j b) :
    0 ≤ ht (trS m s) - 3 * j + 2 ∧ (ht (trS m s) - 3 * j + 2) / 3 < b ∧ rwl m j s < b := by
  obtain ⟨-, d, o⟩ := mem_filter.1 h
  have k : trT m (nb (trS m s) false) ∈ board m i a j b := by
    rw [nb_tr, trT_trT]
    rw [deg_eq] at d
    have : nb s true ∈ board m i a j b ∧ nb s false ∈ board m i a j b := by
      by_cases h1 : nb s true ∈ board m i a j b <;> by_cases h2 : nb s false ∈ board m i a j b <;> simp_all
    cases m
    · exact this.2
    · exact this.1
  rw [mem_board, trT_trT] at k
  obtain ⟨S, hS⟩ : ∃ S, trS m s = S := ⟨_, rfl⟩
  unfold rwl
  rw [hS] at k o ⊢
  obtain ⟨x, y, d'⟩ := S
  have e : nb ⟨x, y, d'⟩ false = ⟨x, y, false⟩ := by
    have : d' ≠ 0 := by rcases o with o | o <;> (have := o.1; rintro rfl; revert this; simp)
    simp [nb, this]
  rw [e] at k
  simp only [row, ht, if_false, Bool.false_eq_true] at k ⊢
  omega

theorem line_inj {l : ℕ} {m : Bool} {i a j b : ℕ} {s t : Site} (h : s ∈ lineK l m i a j b) (h' : t ∈ lineK l m i a j b)
    (e : ht (trS m s) = ht (trS m t)) : s = t := by
  have o := (mem_filter.1 h).2.2
  have o' := (mem_filter.1 h').2.2
  rw [← trS_trS m s, ← trS_trS m t]
  congr 1
  generalize trS m s = S at *
  generalize trS m t = T at *
  obtain ⟨x, y, d⟩ := S
  obtain ⟨x', y', d'⟩ := T
  unfold OnLine at o o'
  rw [← e] at o'
  simp only [ht] at e o o'
  generalize (y - x - 3 * (j : ℤ)) % (9 * l) = r at o o'
  have dd : d = d' := by
    rcases o with ⟨a, b, -⟩ | ⟨a, b, -⟩ <;> rcases o' with ⟨a', b', -⟩ | ⟨a', b', -⟩
    · exact a.trans a'.symm
    · omega
    · omega
    · exact a.trans a'.symm
  subst dd
  have : 2 * x + y = 2 * x' + y' := by rcases o with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rcases o' with ⟨a', b', c'⟩ | ⟨a', b', c'⟩ <;> omega
  rw [Site.mk.injEq]; exact ⟨by omega, by omega, rfl⟩

theorem hex_mir (x y : ℤ) : hex (-x) (x + y) = hex x y := by
  unfold hex
  rw [Int.natAbs_neg, show -x + (x + y) = y by ring, max_assoc, max_assoc, max_comm (x + y).natAbs]

theorem hex_ge (x y : ℤ) : 2 * x + y ≤ 2 * hex x y ∧ -(2 * x + y) ≤ 2 * hex x y ∧ y - x ≤ 2 * hex x y ∧ x - y ≤ 2 * hex x y := by
  unfold hex
  have a := le_max_left (max x.natAbs y.natAbs) (x + y).natAbs
  have b := le_max_right (max x.natAbs y.natAbs) (x + y).natAbs
  have c := le_max_left x.natAbs y.natAbs
  have d := le_max_right x.natAbs y.natAbs
  generalize max (max x.natAbs y.natAbs) (x + y).natAbs = n at *
  generalize max x.natAbs y.natAbs = n' at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- **the depth**: at least the distance to the lower or upper rim in rows, or `w` -/
theorem dep_line {l : ℕ} {m : Bool} {i a j b : ℕ} {e : Site} (hl : 1 ≤ l) (ha : l + 4 ≤ a) (h : e ∈ lineK l m i a j b) {w : ℝ}
    (hw : 2 * w ≤ a - l - 4) : min (min (rwl m j e : ℝ) ((b - 1 - rwl m j e : ℕ) : ℝ)) w ≤ dep ⟨m, i, a, j, b, e⟩ := by
  obtain ⟨n, hn⟩ : ∃ n, n = sInf {n : ℕ | ∃ t : Tri, t ∉ (⟨m, i, a, j, b, e⟩ : Place).B ∧ hex (t.x - e.x) (t.y - e.y) = n} := ⟨_, rfl⟩
  have ne : {n : ℕ | ∃ t : Tri, t ∉ (⟨m, i, a, j, b, e⟩ : Place).B ∧ hex (t.x - e.x) (t.y - e.y) = n}.Nonempty := by
    refine ⟨_, trT m ⟨-5, 0, true⟩, fun q => ?_, rfl⟩
    have := (mem_board.1 q).1.1
    rw [trT_trT] at this
    simp [col] at this; omega
  obtain ⟨t, ht1, ht2⟩ := Nat.sInf_mem ne
  rw [← hn] at ht2
  obtain ⟨r1, r2, r3⟩ := line_row h
  have o := (mem_filter.1 h).2.2
  have hx : hex ((trT m t).x - (trS m e).x) ((trT m t).y - (trS m e).y) = n := by
    rw [← ht2]
    cases m
    · rfl
    · change hex (-t.x - -e.x) (t.x + t.y - (e.x + e.y)) = _
      rw [← hex_mir]; congr 1 <;> ring
  have hB : ¬((i ≤ col (trT m t) ∧ col (trT m t) < i + a) ∧ j ≤ row (trT m t) ∧ row (trT m t) < j + b) := fun q => ht1 (mem_board.2 q)
  have key : rwl m j e ≤ n ∨ b - 1 - rwl m j e ≤ n ∨ a - l - 4 ≤ 2 * n := by
    unfold rwl at r3 ⊢
    generalize trS m e = S at *
    generalize trT m t = T at *
    obtain ⟨x, y, d⟩ := S
    obtain ⟨x', y', u⟩ := T
    obtain ⟨c, hc⟩ : ∃ c : ℕ, c = i + (a - l) / 2 := ⟨_, rfl⟩
    rw [← hc] at o
    obtain ⟨k, r, h1, h2, h3, h4, -⟩ := Wl_two hl (y - x - 3 * j)
    have pos : 0 ≤ 2 * x + y - 3 * (c : ℤ) ∧ 2 * x + y - 3 * (c : ℤ) ≤ 3 * l := by
      unfold OnLine at o
      simp only [ht, h4] at o
      rcases o with ⟨-, o1, o2⟩ | ⟨-, o1, o2⟩ <;> omega
    obtain ⟨g1, g2, g3, g4⟩ := hex_ge (x' - x) (y' - y)
    change hex (x' - x) (y' - y) = n at hx
    rw [hx] at g1 g2 g3 g4
    simp only [ht] at r1 r2 r3 ⊢
    clear hx h4 o h1 h2 h3
    have cs : col ⟨x', y', u⟩ < i ∨ ((i + a : ℕ) : ℤ) ≤ col ⟨x', y', u⟩ ∨ row ⟨x', y', u⟩ < j ∨ ((j + b : ℕ) : ℤ) ≤ row ⟨x', y', u⟩ := by
      by_contra q
      push Not at q
      exact hB ⟨⟨q.1, by exact_mod_cast q.2.1⟩, q.2.2.1, by exact_mod_cast q.2.2.2⟩
    clear hB
    have cu : 2 * x' + y' + 1 ≤ 3 * col ⟨x', y', u⟩ + 2 ∧ 3 * col ⟨x', y', u⟩ ≤ 2 * x' + y' + 2 := by
      cases u <;> simp only [col, if_true, if_false, Bool.false_eq_true] <;> omega
    have ru : y' - x' + 1 ≤ 3 * row ⟨x', y', u⟩ + 2 ∧ 3 * row ⟨x', y', u⟩ ≤ y' - x' + 2 := by
      cases u <;> simp only [row, if_true, if_false, Bool.false_eq_true] <;> omega
    generalize col ⟨x', y', u⟩ = cl at *
    generalize row ⟨x', y', u⟩ = rw' at *
    rcases cs with q | q | q | q
    · right; right; omega
    · right; right; omega
    · left; omega
    · right; left; omega
  have hd : dep ⟨m, i, a, j, b, e⟩ = (n : ℝ) := by rw [hn]; rfl
  rw [hd]
  rcases key with k | k | k
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (by exact_mod_cast k))
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans (by exact_mod_cast k))
  · refine (min_le_right _ _).trans ?_
    have : ((a - l - 4 : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast k
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
    push_cast at this; linarith

#print axioms dep_line
end KagomeGap.Kagome
