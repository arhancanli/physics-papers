import KagomeGap.KernAll

/-! The kernel of the terms of a parallelogram inside a larger one (Proposition 2.2 (i) with the other spins). -/

namespace KagomeGap.Kagome

theorem fill' {i₀ a j₀ b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {f : Fn}
    (h : ∀ i j, i₀ ≤ i → i + 2 ≤ i₀ + a → j₀ ≤ j → j + 2 ≤ j₀ + b → f ∈ GG (box i 2 j 2)) : f ∈ GG (box i₀ a j₀ b) := by
  have c : ∀ a', 2 ≤ a' → ∀ i j, i₀ ≤ i → i + a' ≤ i₀ + a → j₀ ≤ j → j + 2 ≤ j₀ + b → f ∈ GG (box i a' j 2) := by
    intro a' ha'
    induction a', ha' using Nat.le_induction with
    | base => exact h
    | succ m hm ih =>
      intro i j h0 h1 h2 h3
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact inter_cols (by omega) (by omega) ⟨ih i j h0 (by omega) h2 h3, h (i + k) j (by omega) (by omega) h2 h3⟩
  have r : ∀ b', 2 ≤ b' → ∀ j, j₀ ≤ j → j + b' ≤ j₀ + b → f ∈ GG (box i₀ a j b') := by
    intro b' hb'
    induction b', hb' using Nat.le_induction with
    | base => exact fun j h0 hj => c a ha i₀ j le_rfl le_rfl h0 hj
    | succ m hm ih =>
      intro j h0 h1
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact inter_rows (by omega) (by omega) ⟨ih j h0 (by omega), c a ha i₀ (j + k) le_rfl le_rfl (by omega) (by omega)⟩
  exact r b hb j₀ le_rfl le_rfl

theorem box_sub {w : ℕ × ℕ} {i a j b : ℕ} (hi : i + a ≤ w.1) (hj : j + b ≤ w.2) : box i a j b ⊆ para w.1 w.2 := fun t ht => by
  have := mem_box.1 ht; rw [mem_para]; omega

theorem ker_box {w : ℕ × ℕ} {i a j b : ℕ} (hi : i + a ≤ w.1) (hj : j + b ≤ w.2) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (kag (para w.1 w.2)).ker ((kag (para w.1 w.2)).terms i a j b) = ground (para w.1 w.2) (box i a j b) := by
  have t0 : ∀ z, ∀ x : Hilb (para w.1 w.2), term (para w.1 w.2) z x = 0 ↔ x ∈ ground (para w.1 w.2) (shift z (para 2 2)) := fun z x => by
    rw [term_apply, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]
  have hB := box_sub hi hj
  ext ψ
  constructor
  · intro h
    refine (ground_iff hB ψ).2 (fill' ha hb fun i' j' h1 h2 h3 h4 => ?_)
    have hz : ((i' : ℤ) - j', (i' : ℤ) + 2 * j') ∈ terms (para w.1 w.2) := (mem_terms _ _).2 fun t ht => by
      have := (mem_box (i := i') (a := 2) (j := j') (b := 2)).1 ht
      rw [mem_para]; push_cast at this; omega
    refine toFn_ground ((mem_terms _ _).1 hz) ((t0 _ ψ).1 (h ⟨_, hz⟩ ?_))
    rw [Sys.mem_terms]
    change i ≤ ((2 * ((i' : ℤ) - j') + ((i' : ℤ) + 2 * j')) / 3).toNat ∧ ((5 + 2 * ((i' : ℤ) - j') + ((i' : ℤ) + 2 * j')) / 3).toNat < i + a ∧
      j ≤ ((((i' : ℤ) + 2 * j') - ((i' : ℤ) - j')) / 3).toNat ∧ ((5 + ((i' : ℤ) + 2 * j') - ((i' : ℤ) - j')) / 3).toNat < j + b
    omega
  · rintro h ⟨z, hz⟩ hm
    rw [Sys.mem_terms] at hm
    change i ≤ ((2 * z.1 + z.2) / 3).toNat ∧ ((5 + 2 * z.1 + z.2) / 3).toNat < i + a ∧
      j ≤ ((z.2 - z.1) / 3).toNat ∧ ((5 + z.2 - z.1) / 3).toNat < j + b at hm
    have tr := term_range hz
    have s : shift z (para 2 2) ⊆ box i a j b := fun t ht => by
      obtain ⟨u, hu, rfl⟩ := mem_shift'.1 ht
      have F := F_range u hu
      obtain ⟨x, y, v⟩ := u
      rw [mem_box]
      cases v <;> simp only [mv, col, row, if_true, if_false, Bool.false_eq_true] at F ⊢ <;> omega
    exact (t0 z ψ).2 ((ground_iff (s.trans hB) ψ).2 (GG_mono s (toFn_ground hB h)))
#print axioms ker_box
end KagomeGap.Kagome
