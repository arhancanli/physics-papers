import KagomeGap.Line

/-! **The geometry of `K'`** (Section 4: "K' divides B into B_l and B_r", "they follow each other", depth). `lft`: left of the line.
`line_cut`: the steps of `K'` in `B` are exactly the steps that the left part `Lf` and the right part `Rg` share. -/

namespace KagomeGap.Kagome
open Finset

/-- twice the position `2x + y - 3c` of the line at the height `v` -/
def Wl (l : ℕ) (v : ℤ) : ℤ := min (2 * (v % (9 * l))) (9 * l - v % (9 * l))
/-- the triangle lies on the left of the line -/
def lft (l c j : ℕ) (t : Tri) : Prop :=
  if t.up = true then 2 * (2 * t.x + t.y - 3 * c) < Wl l (t.y - t.x - 3 * j) else 2 * (2 * t.x + t.y - 3 * c) + 2 ≤ Wl l (t.y - t.x - 3 * j + 1)
instance (l c j : ℕ) (t : Tri) : Decidable (lft l c j t) := by unfold lft; infer_instance

theorem lft_up {l c j : ℕ} {x y : ℤ} : lft l c j ⟨x, y, true⟩ ↔ 2 * (2 * x + y - 3 * c) < Wl l (y - x - 3 * j) := by simp [lft]
theorem lft_dn {l c j : ℕ} {x y : ℤ} : lft l c j ⟨x, y, false⟩ ↔ 2 * (2 * x + y - 3 * c) + 2 ≤ Wl l (y - x - 3 * j + 1) := by simp [lft]

theorem Wl_two {l : ℕ} (hl : 1 ≤ l) (v : ℤ) : ∃ m r : ℤ, v = r + 9 * m ∧ 0 ≤ r ∧ r < 9 * l ∧ v % (9 * l) = r ∧
    ((r + 1 ≤ 3 * l ∧ Wl l v = 2 * r ∧ Wl l (v + 1) = 2 * r + 2) ∨ (3 * l ≤ r ∧ Wl l v = 9 * l - r ∧ Wl l (v + 1) = 9 * l - r - 1)) := by
  have p : (0 : ℤ) < 9 * l := by omega
  have a := Int.emod_nonneg v p.ne'
  have b := Int.emod_lt_of_pos v p
  have s : (v + 1) % (9 * l) = (v % (9 * l) + 1) % (9 * l) := by
    rw [Int.add_emod, Int.add_emod (v % (9 * l)) 1, Int.emod_emod_of_dvd _ (dvd_refl _)]
  refine ⟨l * (v / (9 * l)), v % (9 * l), ?_, a, b, rfl, ?_⟩
  · have := Int.emod_def v (9 * l); rw [this]; ring
  · unfold Wl
    rw [s]
    generalize v % (9 * l) = r at a b
    rcases lt_or_eq_of_le (Int.add_one_le_iff.2 b) with h | h
    · rw [Int.emod_eq_of_lt (by omega) h]
      rcases lt_or_ge r (3 * l) with k | k
      · left; exact ⟨by omega, min_eq_left (by omega), (min_eq_left (by omega)).trans (by ring)⟩
      · right; exact ⟨k, min_eq_right (by omega), (min_eq_right (by omega)).trans (by ring)⟩
    · rw [h, Int.emod_self]
      right; exact ⟨by omega, min_eq_right (by omega), (min_eq_left (by omega)).trans (by omega)⟩

/-- the two triangles at a step lie on different sides exactly for the steps of the line -/
theorem side_line {l : ℕ} (hl : 1 ≤ l) (c j : ℕ) (s : Site) : OnLine l c j s ↔ ¬(lft l c j (nb s true) ↔ lft l c j (nb s false)) := by
  obtain ⟨x, y, d⟩ := s
  fin_cases d
  · obtain ⟨m, r, h1, h2, h3, h4, h5⟩ := Wl_two hl (y - x - 3 * j - 1)
    have a0 : Wl l (y - x - 3 * j) = Wl l (y - x - 3 * j - 1 + 1) := congrArg (Wl l) (by ring)
    have a1 : Wl l ((y - 1) - (x + 1) - 3 * j + 1) = Wl l (y - x - 3 * j - 1) := congrArg (Wl l) (by ring)
    have o : ¬OnLine l c j ⟨x, y, 0⟩ := by simp [OnLine]
    change OnLine l c j ⟨x, y, 0⟩ ↔ ¬(lft l c j ⟨x, y, true⟩ ↔ lft l c j ⟨x + 1, y - 1, false⟩)
    rw [lft_up, lft_dn, a0, a1]
    refine ⟨fun h => absurd h o, fun h => absurd ?_ h⟩
    rcases h5 with ⟨k, h5, h6⟩ | ⟨k, h5, h6⟩ <;> rw [h5, h6] <;> constructor <;> intro q <;> omega
  · obtain ⟨m, r, h1, h2, h3, h4, h5⟩ := Wl_two hl (y - x - 3 * j)
    have o : OnLine l c j ⟨x, y, 1⟩ ↔ (r < 3 * l ∧ 2 * x + y - 3 * c = r) := by simp [OnLine, ht, h4]
    change OnLine l c j ⟨x, y, 1⟩ ↔ ¬(lft l c j ⟨x, y, true⟩ ↔ lft l c j ⟨x, y, false⟩)
    rw [o, lft_up, lft_dn]
    rcases h5 with ⟨k, h5, h6⟩ | ⟨k, h5, h6⟩ <;> rw [h5, h6] <;> constructor
    · exact fun q q' => by have := q'.2 (by omega); omega
    · exact fun q => by
        by_contra n
        refine q ⟨fun z => by omega, fun z => by omega⟩
    · exact fun q => by omega
    · exact fun q => by
        by_contra n
        refine q ⟨fun z => by omega, fun z => by omega⟩
  · obtain ⟨m, r, h1, h2, h3, h4, h5⟩ := Wl_two hl (y - x - 3 * j)
    have a0 : Wl l (y - (x - 1) - 3 * j) = Wl l (y - x - 3 * j + 1) := congrArg (Wl l) (by ring)
    have o : OnLine l c j ⟨x, y, 2⟩ ↔ (3 * l ≤ r ∧ 2 * (2 * x + y - 3 * c) = 9 * l - r) := by simp [OnLine, ht, h4]
    change OnLine l c j ⟨x, y, 2⟩ ↔ ¬(lft l c j ⟨x - 1, y, true⟩ ↔ lft l c j ⟨x, y, false⟩)
    rw [o, lft_up, lft_dn, a0]
    rcases h5 with ⟨k, h5, h6⟩ | ⟨k, h5, h6⟩ <;> rw [h6] <;> constructor
    · exact fun q => by omega
    · exact fun q => by
        by_contra n
        refine q ⟨fun z => by omega, fun z => by omega⟩
    · exact fun q q' => by have := q'.1 (by omega); omega
    · exact fun q => by
        by_contra n
        refine q ⟨fun z => by omega, fun z => by omega⟩

/-- the line stays in the columns `c .. c + l` -/
theorem lft_col {l : ℕ} (hl : 1 ≤ l) {c j : ℕ} {t : Tri} : (lft l c j t → col t ≤ c + l) ∧ (¬lft l c j t → c ≤ col t) := by
  obtain ⟨x, y, u⟩ := t
  obtain ⟨m, r, h1, h2, h3, h4, h5⟩ := Wl_two hl (y - x - 3 * j)
  cases u
  · rw [lft_dn]; simp only [col, if_false, Bool.false_eq_true]
    rcases h5 with ⟨k, h5, h6⟩ | ⟨k, h5, h6⟩ <;> rw [h6] <;> constructor <;> intro q <;> omega
  · rw [lft_up]; simp only [col, if_true]
    rcases h5 with ⟨k, h5, h6⟩ | ⟨k, h5, h6⟩ <;> rw [h5] <;> constructor <;> intro q <;> omega

theorem nb_mir (s : Site) (b : Bool) : nb (mirS s) b = mirT (nb s !b) := by
  obtain ⟨x, y, d⟩ := s
  fin_cases d <;> cases b
  · rfl
  · change (⟨-x - 1, x + y, true⟩ : Tri) = ⟨-(x + 1), x + 1 + (y - 1), true⟩
    rw [Tri.mk.injEq]; exact ⟨by ring, by ring, rfl⟩
  · rfl
  · rfl
  · change (⟨-x + 1, x + y - 1, false⟩ : Tri) = ⟨-(x - 1), x - 1 + y, false⟩
    rw [Tri.mk.injEq]; exact ⟨by ring, by ring, rfl⟩
  · rfl

theorem nb_tr (m : Bool) (s : Site) (b : Bool) : nb (trS m s) b = trT m (nb s (xor m b)) := by
  cases m
  · simp [trS, trT]
  · simp only [trS, trT, if_true, Bool.true_xor]; exact nb_mir s b

theorem trT_trT (m : Bool) (t : Tri) : trT m (trT m t) = t := by
  obtain ⟨x, y, u⟩ := t
  cases m <;> simp [trT, mirT]
theorem trS_trS (m : Bool) (s : Site) : trS m (trS m s) = s := by
  obtain ⟨x, y, d⟩ := s
  cases m <;> simp [trS, mirS]

theorem side_line' {l : ℕ} (hl : 1 ≤ l) (c j : ℕ) (m : Bool) (s : Site) :
    OnLine l c j (trS m s) ↔ ¬(lft l c j (trT m (nb s true)) ↔ lft l c j (trT m (nb s false))) := by
  rw [side_line hl, nb_tr, nb_tr]
  cases m
  · simp
  · simp only [Bool.true_xor, Bool.not_true, Bool.not_false]
    exact not_congr Iff.comm

/-- `B_l` and `B_r` -/
def Lf (l : ℕ) (m : Bool) (i a j b : ℕ) : Finset Tri := (board m i a j b).filter fun t => lft l (i + (a - l) / 2) j (trT m t)
def Rg (l : ℕ) (m : Bool) (i a j b : ℕ) : Finset Tri := (board m i a j b).filter fun t => ¬lft l (i + (a - l) / 2) j (trT m t)

theorem Lf_Rg (l : ℕ) (m : Bool) (i a j b : ℕ) : Lf l m i a j b ∪ Rg l m i a j b = board m i a j b := filter_union_filter_not_eq _ _
theorem Lf_dis (l : ℕ) (m : Bool) (i a j b : ℕ) : Disjoint (Lf l m i a j b) (Rg l m i a j b) := disjoint_filter_filter_not _ _ _

/-- **`K'` cuts `B` into `B_l` and `B_r`** -/
theorem line_cut {l : ℕ} (hl : 1 ≤ l) (m : Bool) (i a j b : ℕ) : lineK l m i a j b = sh (Lf l m i a j b) (Rg l m i a j b) := by
  ext s
  have sl := side_line' hl (i + (a - l) / 2) j m s
  rw [lineK, mem_filter, sh, mem_inter, mem_sites', mem_sites', mem_sites', sl, deg_eq]
  simp only [Lf, Rg, mem_filter]
  by_cases h1 : nb s true ∈ board m i a j b <;> by_cases h2 : nb s false ∈ board m i a j b <;>
    by_cases h3 : lft l (i + (a - l) / 2) j (trT m (nb s true)) <;> by_cases h4 : lft l (i + (a - l) / 2) j (trT m (nb s false)) <;>
    simp [h1, h2, h3, h4]

#print axioms side_line
#print axioms line_cut
end KagomeGap.Kagome
