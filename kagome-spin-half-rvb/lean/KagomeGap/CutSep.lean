import KagomeGap.CutGeo

/-! `B_l`, `B_r` against the parts outside `B`; the steps of `K'` in their order. -/

namespace KagomeGap.Kagome
open Finset

theorem near_col {s t : Tri} {k k' : Fin 3} (m : Bool) (h : s.side k = t.side k') :
    col (trT m s) ≤ col (trT m t) + 1 ∧ col (trT m t) ≤ col (trT m s) + 1 := by
  obtain ⟨a, b, c, d⟩ := near h
  cases m
  · exact ⟨a, b⟩
  · have e1 : ∀ t, col (trT true t) = row t := fun t => by
      obtain ⟨x, y, u⟩ := t; cases u <;> simp [trT, mirT, col, row] <;> ring_nf
    rw [e1, e1]; exact ⟨c, d⟩

theorem sep {m : Bool} {S T : Finset Tri} {n : ℤ} (h : ∀ t ∈ S, col (trT m t) < n) (h' : ∀ t ∈ T, n + 1 ≤ col (trT m t)) :
    ∀ s ∈ sites S, s ∉ sites T := fun s hs ht => by
  obtain ⟨t, h1, k, h2⟩ := mem_sites.1 hs
  obtain ⟨t', h3, k', h4⟩ := mem_sites.1 ht
  have := near_col m (h2.trans h4.symm)
  have := h t h1; have := h' t' h3
  omega

theorem sep_left {l : ℕ} (hl : 1 ≤ l) {m : Bool} {i a j b : ℕ} (ha : l + 4 ≤ a) {S : Finset Tri} (h : ∀ t ∈ S, col (trT m t) < i) :
    ∀ s ∈ sites S, s ∉ sites (Rg l m i a j b) :=
  sep h fun t ht => by
    have := (lft_col hl).2 (mem_filter.1 ht).2
    push_cast at this; omega
theorem sep_right {l : ℕ} (hl : 1 ≤ l) {m : Bool} {i a j b : ℕ} (ha : l + 4 ≤ a) {S : Finset Tri} (h : ∀ t ∈ S, ((i + a : ℕ) : ℤ) ≤ col (trT m t)) :
    ∀ s ∈ sites S, s ∉ sites (Lf l m i a j b) := fun s hs hs' =>
  sep (m := m) (n := ((i + a : ℕ) : ℤ) - 1) (fun t ht => by
    have := (lft_col hl).1 (mem_filter.1 ht).2
    push_cast at this ⊢; omega) (fun t ht => by have := h t ht; omega) s hs' hs

/-- a finite set of steps in the order of the heights -/
theorem enum {f : Site → ℤ} : ∀ (n : ℕ) (K : Finset Site), K.card = n → (∀ s ∈ K, ∀ t ∈ K, f s = f t → s = t) → ∃ k : ℕ → Site,
    (∀ i < n, k i ∈ K) ∧ (∀ i < n, K.filter (fun s => f s < f (k i)) = (range i).image k) ∧ (range n).image k = K ∧
    ∀ i < n, ∀ i' < n, k i = k i' → i = i' := by
  intro n
  induction n with
  | zero => exact fun K h _ => ⟨fun _ => ⟨0, 0, 0⟩, by simp, by simp, by rw [card_eq_zero.1 h]; rfl, by simp⟩
  | succ n ih =>
    intro K h inj
    obtain ⟨e, he, mx⟩ := exists_max_image K f (card_pos.1 (by omega))
    obtain ⟨k, k1, k2, k3, k4⟩ := ih (K.erase e) (by rw [card_erase_of_mem he, h]; rfl)
      fun s hs t ht => inj s (mem_of_mem_erase hs) t (mem_of_mem_erase ht)
    have im : ∀ i ≤ n, (range i).image (fun i => if i < n then k i else e) = (range i).image k := fun i hi =>
      image_congr fun x hx => if_pos ((mem_range.1 hx).trans_le hi)
    refine ⟨fun i => if i < n then k i else e, fun i hi => ?_, fun i hi => ?_, ?_, fun i hi i' hi' E => ?_⟩
    · dsimp only; split_ifs with c
      · exact mem_of_mem_erase (k1 i c)
      · exact he
    · rw [im i (by omega)]
      by_cases c : i < n
      · simp only [if_pos c]
        rw [← k2 i c]
        ext s
        rw [mem_filter, mem_filter, mem_erase]
        refine ⟨fun q => ⟨⟨fun q' => ?_, q.1⟩, q.2⟩, fun q => ⟨q.1.2, q.2⟩⟩
        have := mx _ (mem_of_mem_erase (k1 i c)); rw [q'] at q; omega
      · have : i = n := by omega
        subst this
        simp only [if_neg c]
        rw [k3]
        ext s
        rw [mem_filter, mem_erase]
        refine ⟨fun q => ⟨fun q' => ?_, q.1⟩, fun q => ⟨q.2, lt_of_le_of_ne (mx s q.2) fun q' => q.1 (inj s q.2 e he q')⟩⟩
        rw [q'] at q; exact lt_irrefl _ q.2
    · rw [range_add_one, image_insert, im n le_rfl, k3, if_neg (lt_irrefl n)]; exact insert_erase he
    · dsimp only at E
      split_ifs at E with c c' c'
      · exact k4 i c i' c' E
      · exact absurd E fun q => (mem_erase.1 (k1 i c)).1 q
      · exact absurd E fun q => (mem_erase.1 (k1 i' c')).1 q.symm
      · omega
#print axioms enum
end KagomeGap.Kagome
