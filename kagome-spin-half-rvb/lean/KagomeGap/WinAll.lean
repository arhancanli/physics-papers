import KagomeGap.WinMatch

/-! **`LocalC (RatRaw r)` without premises**: `local_C` from `local_raw` (direction `< 6`) and `idle_raw` (direction `≥ 6`: the window is empty, no step of the lattice is cut, the try changes nothing). -/

namespace KagomeGap.Join
open KagomeFront Finset Geo

theorem stp_big {p : ℤ × ℤ} {d : ℕ} (h : 6 ≤ d) : 3 ≤ (Win.stp p d).2 := by
  unfold Win.stp; rw [if_neg (by omega)]; dsimp only; omega
theorem ofS_lt (s : Kagome.Site) : (ofS s).2 < 3 := by
  obtain ⟨x, y, k⟩ := s; fin_cases k <;> simp [ofS]
theorem win_big {z : Cell} {w : Try} (h : 6 ≤ w.2) (T : Win.Tri) : T ∉ z.win w := by
  intro q
  change InWin z.M w.1 w.2 T at q
  induction q with
  | seed T _ b =>
    obtain ⟨k, hk⟩ := (mem_ring3 _ _).1 b
    have a := ring3_lt T k
    rw [hk] at a
    have := stp_big (p := w.1) h
    omega
  | pass _ _ _ _ _ _ _ _ ih => exact ih

/-- **a try in a direction `≥ 6` changes nothing** -/
theorem idle_raw {r : ℝ} {t : Fin 3} {z : Cell} {w : Try} (h : 6 ≤ w.2) : ∀ x ∈ RatRaw r t z, x ∈ RatRaw r t (z.cut w) ∧ x ∈ RatRaw r t (z.lose w) := by
  rintro _ ⟨F, pos, rfl⟩
  have ne : ∀ s, ofS s ≠ Win.stp w.1 w.2 := fun s e => by
    have a := ofS_lt s; have b := stp_big (p := w.1) h; rw [e] at a; omega
  refine ⟨⟨⟨F.B, F.hB, F.M, fun s => ?_, F.n, F.x⟩, pos, rfl⟩, ⟨⟨F.B, fun s => ?_, F.M, fun s => ?_, F.n, F.x⟩, pos, rfl⟩⟩
  · rw [F.hM]
    change _ ↔ _ ∧ (ofS s ∈ insert (Win.stp w.1 w.2) z.M ∨ _)
    rw [Set.mem_insert_iff]
    exact and_congr_right fun _ => or_congr_left ⟨Or.inr, fun q => q.resolve_left (ne s)⟩
  · rw [F.hB]
    change _ ↔ ofT s ∉ z.U ∪ z.win w
    rw [Set.mem_union]
    exact ⟨fun q k => k.elim q (win_big h _), fun q k => q (Or.inl k)⟩
  · rw [F.hM]
    refine and_congr_right fun _ => or_congr_left ?_
    change _ ↔ ofS s ∈ z.M ∧ ∃ T, ofS s ∈ Win.sides T ∧ T ∉ z.win w
    exact ⟨fun q => ⟨q, _, nb_sides s true, win_big h _⟩, fun q => q.1⟩

/-- **Lemma 3.1 and Lemma 4.1 of the text for the ratios `RatRaw`**: no premise is left -/
theorem local_C : LocalC (RatRaw Kagome.rPaper) := fun t K₀ => by
  refine ⟨fun z w k ch o F l => ?_, fun z w A B j ch o F l => ?_⟩
  · rcases Nat.lt_or_ge w.2 6 with hd | hd
    · exact Or.inr ((local_raw t K₀).1 z w k hd ch o F l)
    · exact Or.inl (idle_raw hd)
  · rcases Nat.lt_or_ge w.2 6 with hd | hd
    · exact Or.inr ((local_raw t K₀).2 z w A B j hd ch o F l)
    · exact Or.inl (idle_raw hd)
#print axioms idle_raw
#print axioms local_C
end KagomeGap.Join
