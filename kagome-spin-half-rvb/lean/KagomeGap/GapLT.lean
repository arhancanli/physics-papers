import KagomeGap.CutOver
import KagomeGap.First2

/-! **(LT) for the spin 1/2 tensors ⟹ the gap, with no other premise.** `first_line`: the first step of `K'` lies in the tile of column `c`, row `j`, so the
constant of `Z_one` is the same for every parallelogram. `gap_of_LT_tensors`: Theorem 2.1 (i) follows from `LT l r` for ONE `l ≥ 1` and one `r > 0`. -/

namespace KagomeGap.Kagome
open Finset

/-- the lowest step of `K'` is the step `u₂` into the centre of its tile -/
theorem low_tile {l : ℕ} (hl : 1 ≤ l) {m : Bool} {i a j b : ℕ} (ha : l + 4 ≤ a) (hb : 1 ≤ b) {e : Site} (h : e ∈ lineK l m i a j b)
    (low : ∀ s ∈ lineK l m i a j b, ht (trS m e) ≤ ht (trS m s)) (β : Bool) : nb e β ∈ board m (i + (a - l) / 2) 1 j 1 := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = i + (a - l) / 2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Site, S = ⟨(c : ℤ) - j + 1, c + 2 * j - 1, 2⟩ := ⟨_, rfl⟩
  have tS : trS m (trS m S) = S := trS_trS m S
  have loc : ∀ β, col (trT m (nb (trS m S) β)) = c ∧ row (trT m (nb (trS m S) β)) = j := fun β => by
    have k : trT m (nb (trS m S) β) = nb S (xor m β) := by
      have := nb_tr m (trS m S) (xor m β)
      rw [tS] at this
      rw [this]; cases m <;> cases β <;> rfl
    rw [k, hS]
    cases xor m β
    · change col ⟨(c : ℤ) - j + 1, c + 2 * j - 1, false⟩ = c ∧ row ⟨(c : ℤ) - j + 1, c + 2 * j - 1, false⟩ = j
      simp only [col, row, if_false, Bool.false_eq_true]; omega
    · change col ⟨(c : ℤ) - j + 1 - 1, c + 2 * j - 1, true⟩ = c ∧ row ⟨(c : ℤ) - j + 1 - 1, c + 2 * j - 1, true⟩ = j
      simp only [col, row, if_true]; omega
  have inB : ∀ β, nb (trS m S) β ∈ board m i a j b := fun β => by
    obtain ⟨c1, c2⟩ := loc β
    rw [mem_board, c1, c2]; omega
  have hts : ht S - 3 * j = -2 := by rw [hS]; simp only [ht]; ring
  have md : (-2 : ℤ) % (9 * l) = 9 * l - 2 := by
    have a : (-2 : ℤ) % (9 * l) = (9 * l - 2) % (9 * l) := by
      rw [show (9 * (l : ℤ) - 2) = -2 + 9 * l * 1 by ring, Int.add_mul_emod_self_left]
    rw [a, Int.emod_eq_of_lt (by omega) (by omega)]
  have hs : trS m S ∈ lineK l m i a j b := by
    refine mem_filter.2 ⟨mem_sites'.2 (Or.inl (inB true)), ?_, ?_⟩
    · rw [deg_eq, if_pos (inB true), if_pos (inB false)]
    · rw [tS, ← hc]
      unfold OnLine
      rw [hts, md]
      refine Or.inr ⟨by rw [hS], by omega, ?_⟩
      rw [hS]; dsimp only; ring
  have E : e = trS m S := by
    refine line_inj h hs (le_antisymm (low _ hs) ?_)
    have := (line_row h).1
    rw [tS]; omega
  rw [E, mem_board, (loc β).1, (loc β).2, ← hc]; push_cast; omega

theorem board_tile (m : Bool) (c j : ℕ) : ∃ z, board m c 1 j 1 = shift z (para 1 1) := by
  cases m
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
theorem lab_le (T : Finset Tri) : (Fintype.card (Lab T) : ℝ) ≤ 3 ^ (sites T).card := by
  have a : Fintype.card (Lab T) ≤ Fintype.card (↥(legs T) → Option (Fin 2)) := Fintype.card_subtype_le _
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_coe] at a
  have b := a.trans (Nat.pow_le_pow_right (by omega) (card_le_card (filter_subset _ _ : legs T ⊆ sites T)))
  exact_mod_cast b

/-- **the first step**: one constant for all parallelograms -/
theorem first_line {l : ℕ} {r : ℝ} (hl : 1 ≤ l) (hr : 0 < r) : ∃ A, 0 ≤ A ∧ FirstB l r A := by
  obtain ⟨C₀, c0, hC⟩ := injC_of_inj Tile.inj_tile
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = (1 + r) ^ 2 * (((3 ^ (sites (para 1 1)).card * 4 ^ (para 1 1).card : ℝ) ^ 2 * C₀) * (8 * 2 ^ (sites (para 1 1)).card)) := ⟨_, rfl⟩
  refine ⟨|Real.log H| + |Real.log (r / 2)|, by positivity, fun m i a j b ha hb e he low x x' hx hx' => ?_⟩
  obtain ⟨T, hT⟩ : ∃ T, T = board m (i + (a - l) / 2) 1 j 1 := ⟨_, rfl⟩
  have tl : ∀ β, nb e β ∈ T := fun β => by rw [hT]; exact low_tile hl ha (by omega) he low β
  have sub : T ⊆ board m i a j b := fun t ht => by rw [hT, mem_board] at ht; rw [mem_board]; push_cast at ht; omega
  have iB : Inj (board m i a j b) := inj_board (by omega) (by omega)
  obtain ⟨z, hz⟩ := board_tile m (i + (a - l) / 2) j
  have iT : InjC C₀ T := by rw [hT, hz]; exact injC_shift z hC
  have cT : T.card = (para 1 1).card := by rw [hT, hz]; exact card_image_of_injective _ (mv_inj z)
  have cS : (sites T).card = (sites (para 1 1)).card := by
    have := Fintype.card_congr (siE z (para 1 1))
    rw [Fintype.card_coe, Fintype.card_coe] at this
    rw [hT, hz]; exact this.symm
  have heT : e ∈ sites T := mem_sites'.2 (Or.inl (tl true))
  have heC : e ∉ sites (board m i a j b \ T) := fun q => by
    rcases mem_sites'.1 q with q | q <;> exact (mem_sdiff.1 q).2 (tl _)
  have heB := (mem_filter.1 he).1
  have hd := (mem_filter.1 he).2.1
  have bd : ∀ x : Lab (board m i a j b) → ℂ, x ≠ 0 → Real.log (r / 2) ≤ Real.log (Z r (board m i a j b) {e} x / Z r (board m i a j b) ∅ x) ∧
      Real.log (Z r (board m i a j b) {e} x / Z r (board m i a j b) ∅ x) ≤ Real.log H := fun x hx => by
    have p := Z_pos_empty (r := r) iB hx
    have lo := Z_split hr.le heB (notMem_empty e) hd x
    rw [insert_empty_eq] at lo
    have up := Z_one (sdiff_union_of_subset sub) sdiff_disjoint heT heC c0 iT hr.le x
    have up' : Z r (board m i a j b) {e} x ≤ H * Z r (board m i a j b) ∅ x := by
      refine up.trans (mul_le_mul_of_nonneg_right ?_ p.le)
      rw [hH, cT, cS]
      have := lab_le T
      rw [cS] at this
      gcongr
    have a1 : r / 2 ≤ Z r (board m i a j b) {e} x / Z r (board m i a j b) ∅ x := (le_div_iff₀ p).2 lo
    have a2 : Z r (board m i a j b) {e} x / Z r (board m i a j b) ∅ x ≤ H := (div_le_iff₀ p).2 up'
    have r2 : 0 < r / 2 := by positivity
    exact ⟨Real.log_le_log r2 a1, Real.log_le_log (r2.trans_le a1) a2⟩
  obtain ⟨b1, b2⟩ := bd x hx
  obtain ⟨b3, b4⟩ := bd x' hx'
  have n1 := le_abs_self (Real.log H)
  have n2 := neg_abs_le (Real.log (r / 2))
  rw [abs_le]; constructor <;> linarith

/-- **`cols` and `rows` hold for the tensors** -/
theorem cols_rows {l : ℕ} {r : ℝ} (hl : 1 ≤ l) (hr : 0 < r) : ∃ A, 0 ≤ A ∧ ColsC l r A ∧ RowsC l r A := by
  obtain ⟨A, hA, f⟩ := first_line hl hr
  exact ⟨A, hA, cols_line hl hr hA f, rows_line hl hr hA f⟩

/-- **Theorem 2.1 (i): (LT) for the tensors gives one gap for all parallelograms** -/
theorem gap_of_LT_tensors {l : ℕ} {r : ℝ} (hl : 1 ≤ l) (hr : 0 < r) (H : LT l r) : GapOnParallelograms := by
  obtain ⟨A, hA, c, d⟩ := cols_rows hl hr
  exact gap_from_LT_concrete hA H c d
#print axioms cols_rows
#print axioms gap_of_LT_tensors
end KagomeGap.Kagome
