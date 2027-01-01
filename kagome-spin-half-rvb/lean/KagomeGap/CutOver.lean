import KagomeGap.CutComm
import KagomeGap.CutDep
import KagomeGap.CutSep

/-! **Lemma 4.1 for the tensors: `cols` and `rows` for the concrete `val`, `dep`.** The only premise is the first step (`FirstB`, Lemma 3.3 for
`M = ∅`); it is proved in First2.lean. -/

namespace KagomeGap.Kagome
open Finset

/-- the first step of `K'` changes the logarithm of the form by amounts that differ by at most `A` -/
def FirstB (l : ℕ) (r A : ℝ) : Prop := ∀ (m : Bool) (i a j b : ℕ), l + 4 ≤ a → 2 ≤ b → ∀ e ∈ lineK l m i a j b,
  (∀ s ∈ lineK l m i a j b, ht (trS m e) ≤ ht (trS m s)) → ∀ x x' : Lab (board m i a j b) → ℂ, x ≠ 0 → x' ≠ 0 →
  |Real.log (Z r (board m i a j b) {e} x / Z r (board m i a j b) ∅ x) - Real.log (Z r (board m i a j b) {e} x' / Z r (board m i a j b) ∅ x')| ≤ A

theorem overlap_line {R : Finset Tri} {l : ℕ} {m : Bool} {i a j b : ℕ} {r A₀ : ℝ} (hl : 1 ≤ l) (hr : 0 < r) (ha : l + 4 ≤ a) (hb : 2 ≤ b)
    (hA₀ : 0 ≤ A₀) (first : FirstB l r A₀) (iB : Inj (board m i a j b)) {S T : Finset Tri}
    (P : Pos R (Lf l m i a j b) (Rg l m i a j b) S T) {KX KY KR : Submodule ℂ (Hilb R)} (eX : KX = ground R (S ∪ board m i a j b))
    (eY : KY = ground R (T ∪ board m i a j b)) (eR : KR = KX ⊓ KY) {w : ℝ} (hw : 2 * w ≤ a - l - 4) :
    Overlap dep (val l r) A₀ 1 3 b w KX.starProjection KY.starProjection KR.starProjection := by
  obtain ⟨k, k1, k2, k3, k4⟩ := enum (f := fun s => ht (trS m s)) _ (lineK l m i a j b) rfl fun s hs t ht' e => line_inj hs ht' e
  have comm' : ∀ B, Lf l m i a j b ∪ Rg l m i a j b = B → ∀ v u : Idx R B → ℂ,
      v ∈ Submodule.span ℂ (Set.range fun q : Label × (Site → Fin 2) => gen R B T q.1 q.2) →
      u ∈ Submodule.span ℂ (Set.range fun q : Label × (Site → Fin 2) => gen R B S q.1 q.2) →
      ∃ w ∈ Submodule.span ℂ (Set.range fun q : Label × (Site → Fin 2) => gen R B S q.1 q.2) ⊓
        Submodule.span ℂ (Set.range fun q : Label × (Site → Fin 2) => gen R B T q.1 q.2),
        ∑ τ : Out R B → Fin 2, Z r B (sh (Lf l m i a j b) (Rg l m i a j b)) (fun l => (v - w) (l, τ)) ≤
        ∑ τ : Out R B → Fin 2, Z r B (sh (Lf l m i a j b) (Rg l m i a j b)) (fun l => (v - u) (l, τ)) := by
    rintro _ rfl v u hv hu; exact comm_line P hr.le hv hu
  have dS := P.dA
  have dT := P.dD
  have hBR := P.hB
  rw [Lf_Rg] at dS dT hBR
  have cm := comm' _ (Lf_Rg l m i a j b)
  rw [← line_cut hl] at cm
  clear comm'
  obtain ⟨M, hM⟩ : ∃ M : ℕ → Finset Site, ∀ n, M n = (range (min n (lineK l m i a j b).card)).image k := ⟨_, fun _ => rfl⟩
  have M0 : M 0 = ∅ := by rw [hM]; simp
  have Ms : ∀ n, ∀ s ∈ M n, s ∈ sites (board m i a j b) ∧ deg (board m i a j b) s = 2 := fun n s hs => by
    rw [hM] at hs
    obtain ⟨n', hn, rfl⟩ := mem_image.1 hs
    have := mem_filter.1 (k1 n' ((mem_range.1 hn).trans_le (min_le_right _ _)))
    exact ⟨this.1, this.2.1⟩
  have MN : M (lineK l m i a j b).card = lineK l m i a j b := by rw [hM, min_self, k3]
  have Mn : ∀ n < (lineK l m i a j b).card, M n = (range n).image k ∧ M (n + 1) = insert (k n) ((range n).image k) := fun n hn => by
    rw [hM, hM, min_eq_left hn.le, min_eq_left (by omega), range_add_one, image_insert]; exact ⟨rfl, rfl⟩
  have inj := Jm_inj hBR iB
  refine ⟨Lab (board m i a j b) → ℂ, Idx R (board m i a j b) → ℂ, Out R (board m i a j b) → Fin 2, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, (lineK l m i a j b).card, fun n x => Z r (board m i a j b) (M n) x, fun n => ⟨m, i, a, j, b, k n⟩,
    fun n => rwl m j (k n), Jm R (board m i a j b), fun τ v l => v (l, τ),
    Submodule.span ℂ (Set.range fun q : Label × (Site → Fin 2) => gen R (board m i a j b) S q.1 q.2),
    Submodule.span ℂ (Set.range fun q : Label × (Site → Fin 2) => gen R (board m i a j b) T q.1 q.2),
    fun n => Z_zero r _, fun n x hx => Z_pos hr iB hx (Ms n), fun x x' hx hx' => ?_, fun n hn h1 x hx => ?_, fun n => ?_,
    fun n hn => (line_row (k1 n hn)).2.2, fun n hn => ?_, fun v => ?_, star_congr (eX.trans (map_gen P.hA dS).symm),
    star_congr (eY.trans (map_gen P.hD dT).symm), star_congr ?_, fun v hv u hu => ?_⟩
  · dsimp only
    rcases Nat.eq_zero_or_pos (lineK l m i a j b).card with h | h
    · have e : M 1 = M 0 := by rw [hM, hM, h]; simp
      have p : ∀ x : Lab (board m i a j b) → ℂ, x ≠ 0 → Z r (board m i a j b) (M 1) x / Z r (board m i a j b) (M 0) x = 1 := fun x hx => by
        rw [e]; exact div_self (Z_pos hr iB hx (Ms 0)).ne'
      rw [p x hx, p x' hx', sub_self, abs_zero]; exact hA₀
    · have e : M 1 = {k 0} := by rw [(Mn 0 h).2]; simp
      rw [e, M0]
      refine first m i a j b ha hb (k 0) (k1 0 h) (fun s hs => ?_) x x' hx hx'
      by_contra q
      have : s ∈ (range 0).image k := by rw [← k2 0 h]; exact mem_filter.2 ⟨hs, not_le.1 q⟩
      simp at this
  · have e : Place.M l ⟨m, i, a, j, b, k n⟩ = (range n).image k := k2 n hn
    refine ⟨⟨ha, hb, k1 n hn, ?_⟩, x, hx, ?_⟩
    · rw [e]; exact ⟨k 0, mem_image_of_mem _ (mem_range.2 h1)⟩
    · rw [e]; dsimp only; rw [(Mn n hn).1, (Mn n hn).2]; rfl
  · have c : (Finset.Icc (3 * (j : ℤ) + 3 * n - 2) (3 * j + 3 * n)).card = 3 := by rw [Int.card_Icc]; omega
    rw [← c]
    refine card_le_card_of_injOn (fun n' => ht (trS m (k n'))) (fun n' h' => ?_) fun n' h' n'' h'' E => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 h'
      obtain ⟨r1, r2, r3⟩ := line_row (k1 n' (mem_range.1 h1))
      have h2 : rwl m j (k n') = n := h2
      unfold rwl at h2
      rw [mem_coe, mem_Icc]; dsimp only; omega
    · have h1 := mem_range.1 (mem_filter.1 h').1
      have h2 := mem_range.1 (mem_filter.1 h'').1
      exact k4 _ h1 _ h2 (line_inj (k1 _ h1) (k1 _ h2) E)
  · rw [one_mul]; exact dep_line hl ha (k1 n hn) hw
  · dsimp only; rw [M0]; exact Jm_norm hBR r v
  · rw [Submodule.map_inf _ inj, map_gen P.hA dS, map_gen P.hD dT, eR, eX, eY]
  · obtain ⟨w, hw, h⟩ := cm v u hv hu
    refine ⟨w, hw, ?_⟩
    dsimp only
    rw [MN]; exact h

theorem col_tr (t : Tri) : col (trT true t) = row t := by
  obtain ⟨x, y, u⟩ := t; cases u <;> simp [trT, mirT, col, row] <;> ring_nf

theorem inj_board {m : Bool} {i a j b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : Inj (board m i a j b) := by
  cases m
  · exact inj_box ha hb _ _
  · exact inj_box hb ha _ _

/-- **`cols`** -/
theorem cols_line {l : ℕ} {r A₀ : ℝ} (hl : 1 ≤ l) (hr : 0 < r) (hA₀ : 0 ≤ A₀) (first : FirstB l r A₀) : ColsC l r A₀ := by
  intro w i a j b l' q h hi hj hb hq hl' hh y
  obtain ⟨n, rfl⟩ : ∃ n, q = l' + n := ⟨q - l', by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, a = l' + n + d := ⟨a - (l' + n), by omega⟩
  have hn : l + 4 ≤ n := by omega
  have e : l' + n + d - l' = n + d := by omega
  have B1 : board false (i + l') n j b = box (i + l') n j b := rfl
  have sB : box (i + l') n j b ⊆ para w.1 w.2 := box_sub (by omega) hj
  have P : Pos (para w.1 w.2) (Lf l false (i + l') n j b) (Rg l false (i + l') n j b) (box i l' j b) (box (i + l' + n) d j b) :=
    { hB := by rw [Lf_Rg, B1]; exact sB
      hA := box_sub (by omega) hj
      hD := box_sub (by omega) hj
      dLQ := Lf_dis _ _ _ _ _ _
      dA := by rw [Lf_Rg, B1]; exact box_cols_dis
      dD := by rw [Lf_Rg, B1]; exact box_cols_dis.symm
      sA := sep_left hl hn fun t ht => by have := (mem_box.1 ht).1.2; change col t < _; push_cast; exact this
      sAD := sep (m := false) (n := ((i + l' : ℕ) : ℤ)) (fun t ht => by have := (mem_box.1 ht).1.2; change col t < _; push_cast; exact this)
        fun t ht => by have := (mem_box.1 ht).1.1; change _ ≤ col t; push_cast at this ⊢; omega
      sD := sep_right hl hn fun t ht => by have := (mem_box.1 ht).1.1; exact this }
  have X1 : (kag (para w.1 w.2)).ker ((kag (para w.1 w.2)).terms i (l' + n) j b) = ground (para w.1 w.2) (box i l' j b ∪ board false (i + l') n j b) := by
    rw [ker_box (by omega) hj (by omega) hb, box_cols, B1]
  have X2 : (kag (para w.1 w.2)).ker ((kag (para w.1 w.2)).terms (i + l') (l' + n + d - l') j b) =
      ground (para w.1 w.2) (box (i + l' + n) d j b ∪ board false (i + l') n j b) := by
    rw [e, ker_box (by omega) hj (by omega) hb, box_cols, B1, union_comm]
  have X3 := ker_cols (R := para w.1 w.2) (i := i) (a := l' + n + d) (j := j) (b := b) (l := l') (q := l' + n) (by omega) (by omega)
  have hw : 2 * (((h : ℝ) - (l + 4 : ℕ)) / 2) ≤ n - l - 4 := by
    have : ((l' + h : ℕ) : ℝ) ≤ (l' + n : ℕ) := by exact_mod_cast hl'
    push_cast at this ⊢; linarith
  exact overlap_line hl hr hn hb hA₀ first (inj_board (by omega) (by omega)) P X1 X2 X3 hw

/-- **`rows`** -/
theorem rows_line {l : ℕ} {r A₀ : ℝ} (hl : 1 ≤ l) (hr : 0 < r) (hA₀ : 0 ≤ A₀) (first : FirstB l r A₀) : RowsC l r A₀ := by
  intro w i a j b l' q h hi hj ha hq hl' hh y
  obtain ⟨n, rfl⟩ : ∃ n, q = l' + n := ⟨q - l', by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, b = l' + n + d := ⟨b - (l' + n), by omega⟩
  have hn : l + 4 ≤ n := by omega
  have e : l' + n + d - l' = n + d := by omega
  have B1 : board true (j + l') n i a = box i a (j + l') n := rfl
  have sB : box i a (j + l') n ⊆ para w.1 w.2 := box_sub hi (by omega)
  have P : Pos (para w.1 w.2) (Lf l true (j + l') n i a) (Rg l true (j + l') n i a) (box i a j l') (box i a (j + l' + n) d) :=
    { hB := by rw [Lf_Rg, B1]; exact sB
      hA := box_sub hi (by omega)
      hD := box_sub hi (by omega)
      dLQ := Lf_dis _ _ _ _ _ _
      dA := by rw [Lf_Rg, B1]; exact box_rows_dis
      dD := by rw [Lf_Rg, B1]; exact box_rows_dis.symm
      sA := sep_left hl hn fun t ht => by have := (mem_box.1 ht).2.2; rw [col_tr]; push_cast; exact this
      sAD := sep (m := true) (n := ((j + l' : ℕ) : ℤ)) (fun t ht => by have := (mem_box.1 ht).2.2; rw [col_tr]; push_cast; exact this)
        fun t ht => by have := (mem_box.1 ht).2.1; rw [col_tr]; push_cast at this ⊢; omega
      sD := sep_right hl hn fun t ht => by have := (mem_box.1 ht).2.1; rw [col_tr]; exact this }
  have X1 : (kag (para w.1 w.2)).ker ((kag (para w.1 w.2)).terms i a j (l' + n)) = ground (para w.1 w.2) (box i a j l' ∪ board true (j + l') n i a) := by
    rw [ker_box hi (by omega) ha (by omega), box_rows, B1]
  have X2 : (kag (para w.1 w.2)).ker ((kag (para w.1 w.2)).terms i a (j + l') (l' + n + d - l')) =
      ground (para w.1 w.2) (box i a (j + l' + n) d ∪ board true (j + l') n i a) := by
    rw [e, ker_box hi (by omega) ha (by omega), box_rows, B1, union_comm]
  have X3 := ker_rows (R := para w.1 w.2) (i := i) (a := a) (j := j) (b := l' + n + d) (l := l') (q := l' + n) (by omega) (by omega)
  have hw : 2 * (((h : ℝ) - (l + 4 : ℕ)) / 2) ≤ n - l - 4 := by
    have : ((l' + h : ℕ) : ℝ) ≤ (l' + n : ℕ) := by exact_mod_cast hl'
    push_cast at this ⊢; linarith
  exact overlap_line hl hr hn ha hA₀ first (inj_board (by omega) (by omega)) P X1 X2 X3 hw

/-- (LT) and the first step give the gap -/
theorem gap_from_LT_first {l : ℕ} {r A₀ : ℝ} (hl : 1 ≤ l) (hr : 0 < r) (hA₀ : 0 ≤ A₀) (first : FirstB l r A₀) (H : LT l r) : GapOnParallelograms :=
  gap_from_LT_concrete hA₀ H (cols_line hl hr hA₀ first) (rows_line hl hr hA₀ first)
#print axioms gap_from_LT_first
end KagomeGap.Kagome
