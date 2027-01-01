import KagomeGap.CutForm

/-! **The concrete line `K'`, the places, `val` = the ratios `r_i(x)`, `dep` = the depth, and (LT) as one closed statement** (paper, Section 4).
`B` has the columns `i .. i+a-1` and the rows `j .. j+b-1`. `K'`: below `B` it comes with steps `u₂`, enters the centre of the tile in column
`c = i + (a-l)/2` of the lowest row, then alternately `3l` steps `u₁` and `3l` steps `u₂`. `mir = true`: everything reflected by `u₀ <-> u₂`
(columns and rows exchanged), for parallelograms in the same columns. `l` is a parameter, `r` the weight of (omega), 67/64 in the paper. -/

namespace KagomeGap.Kagome
open Finset

/-- the reflection `u₀ <-> u₂` -/
def mirT (t : Tri) : Tri := ⟨-t.x, t.x + t.y, !t.up⟩
def mirS (s : Site) : Site := ⟨-s.x, s.x + s.y, s.d.rev⟩
def trT (m : Bool) (t : Tri) : Tri := if m then mirT t else t
def trS (m : Bool) (s : Site) : Site := if m then mirS s else s

/-- the height of a step; it grows along `K'` -/
def ht (s : Site) : ℤ := s.y - s.x
/-- the step lies on the line through the centre of the tile `(c, j)`: at the height `v` above it, `v = r` modulo `9 l`, the line is at
`2x + y = 3c + r` for `r ≤ 3l` (steps `u₁`) and at `3c + (9l - r)/2` for `r ≥ 3l` (steps `u₂`) -/
def OnLine (l c j : ℕ) (s : Site) : Prop :=
  (s.d = 1 ∧ (ht s - 3 * j) % (9 * l) < 3 * l ∧ 2 * s.x + s.y - 3 * c = (ht s - 3 * j) % (9 * l)) ∨
  (s.d = 2 ∧ 3 * l ≤ (ht s - 3 * j) % (9 * l) ∧ 2 * (2 * s.x + s.y - 3 * c) = 9 * l - (ht s - 3 * j) % (9 * l))
instance (l c j : ℕ) (s : Site) : Decidable (OnLine l c j s) := by unfold OnLine; infer_instance

/-- a place: the parallelogram `B` and a step `e` -/
structure Place where
  mir : Bool
  i : ℕ
  a : ℕ
  j : ℕ
  b : ℕ
  e : Site

/-- columns `i .. i+a-1`, rows `j .. j+b-1`; reflected: rows `i .. i+a-1`, columns `j .. j+b-1` -/
def board (m : Bool) (i a j b : ℕ) : Finset Tri := if m then box j b i a else box i a j b
/-- `K'` inside `B`: its steps between two triangles of `B` -/
def lineK (l : ℕ) (m : Bool) (i a j b : ℕ) : Finset Site :=
  (sites (board m i a j b)).filter fun s => deg (board m i a j b) s = 2 ∧ OnLine l (i + (a - l) / 2) j (trS m s)
def Place.B (p : Place) : Finset Tri := board p.mir p.i p.a p.j p.b
def Place.K (l : ℕ) (p : Place) : Finset Site := lineK l p.mir p.i p.a p.j p.b
/-- `{k_1, .., k_(i-1)}` for `e = k_i`: the steps of `K'` below `e` -/
def Place.M (l : ℕ) (p : Place) : Finset Site := (p.K l).filter fun s => ht (trS p.mir s) < ht (trS p.mir p.e)

/-- **`val p`: the ratios `r_i(x) = Z_x(k_1, .., k_i) / Z_x(k_1, .., k_(i-1))`**, `i ≥ 2`, for all `x ≠ 0` on the labels of the right parity.
Only for `B` of at least `l + 4` columns and two rows; `val p` is empty for all other places. -/
def val (l : ℕ) (r : ℝ) (p : Place) : Set ℝ :=
  {ρ | (l + 4 ≤ p.a ∧ 2 ≤ p.b ∧ p.e ∈ p.K l ∧ (p.M l).Nonempty) ∧
    ∃ x : Lab p.B → ℂ, x ≠ 0 ∧ ρ = Z r p.B (insert p.e (p.M l)) x / Z r p.B (p.M l) x}

/-- the length of `x u₀ + y u₁` in the triangular lattice -/
def hex (x y : ℤ) : ℕ := max (max x.natAbs y.natAbs) (x + y).natAbs
/-- **`dep p`: the distance of the step `e` from the complement of `B`** (between the point where `e` begins and the points `p` of the triangles
outside `B`; another choice of the points changes it by at most 2, that is `C` in (LT) by a factor) -/
noncomputable def dep (p : Place) : ℝ := ((sInf {n : ℕ | ∃ t : Tri, t ∉ p.B ∧ hex (t.x - p.e.x) (t.y - p.e.y) = n} : ℕ) : ℝ)

/-- **(LT), equation (LT) of the paper, as one closed statement about the spin 1/2 tensors.** -/
def LT (l : ℕ) (r : ℝ) : Prop :=
  ∃ C κ : ℝ, 0 < κ ∧ ∀ p : Place, ∀ s ∈ val l r p, ∀ t ∈ val l r p, |Real.log s - Real.log t| ≤ C * Real.exp (-(κ * dep p))

/-- `cols` for the concrete `val`, `dep` (Lemma 4.1 with Lemma 3.3 for parallelograms in the same rows) -/
def ColsC (l : ℕ) (r A : ℝ) : Prop := ∀ (w : ℕ × ℕ) (i a j b l' q h : ℕ), i + a ≤ w.1 → j + b ≤ w.2 → 2 ≤ b → q ≤ a → l' + h ≤ q → l + 4 ≤ h →
  let y := kag (para w.1 w.2)
  Overlap dep (val l r) A 1 3 b (((h : ℝ) - (l + 4 : ℕ)) / 2) (y.Pr (y.terms i q j b)) (y.Pr (y.terms (i + l') (a - l') j b)) (y.Pr (y.terms i a j b))
/-- `rows` for the concrete `val`, `dep` -/
def RowsC (l : ℕ) (r A : ℝ) : Prop := ∀ (w : ℕ × ℕ) (i a j b l' q h : ℕ), i + a ≤ w.1 → j + b ≤ w.2 → 2 ≤ a → q ≤ b → l' + h ≤ q → l + 4 ≤ h →
  let y := kag (para w.1 w.2)
  Overlap dep (val l r) A 1 3 a (((h : ℝ) - (l + 4 : ℕ)) / 2) (y.Pr (y.terms i a j q)) (y.Pr (y.terms i a (j + l') (b - l'))) (y.Pr (y.terms i a j b))

/-- **Theorem 2.1 (i) from (LT)**, no free `val`, `dep` any more; `ColsC`, `RowsC` are statements about the tensors without (LT) -/
theorem gap_from_LT_concrete {l : ℕ} {r A : ℝ} (hA : 0 ≤ A) (H : LT l r) (cols : ColsC l r A) (rows : RowsC l r A) : GapOnParallelograms :=
  gap_from_LT' H hA one_pos 3 (l + 4) cols rows

theorem mem_board {m : Bool} {i a j b : ℕ} {t : Tri} :
    t ∈ board m i a j b ↔ (i ≤ col (trT m t) ∧ col (trT m t) < i + a) ∧ j ≤ row (trT m t) ∧ row (trT m t) < j + b := by
  cases m
  · exact mem_box
  · change t ∈ box j b i a ↔ _
    have e1 : col (trT true t) = row t := by obtain ⟨x, y, u⟩ := t; cases u <;> simp [trT, mirT, col, row] <;> ring_nf
    have e2 : row (trT true t) = col t := by obtain ⟨x, y, u⟩ := t; cases u <;> simp [trT, mirT, col, row] <;> ring_nf
    rw [mem_box, e1, e2]; exact and_comm
theorem dep_eq {p : Place} {n : ℕ} (h : ∃ t : Tri, t ∉ p.B ∧ hex (t.x - p.e.x) (t.y - p.e.y) = n)
    (h' : ∀ t : Tri, t ∉ p.B → n ≤ hex (t.x - p.e.x) (t.y - p.e.y)) : dep p = n := by
  unfold dep; congr 1
  exact le_antisymm (Nat.sInf_le h) (le_csInf ⟨n, h⟩ (by rintro m ⟨t, ht, rfl⟩; exact h' t ht))
#print axioms gap_from_LT_concrete
end KagomeGap.Kagome
