import KagomeGap.TileInj

/-! **Closed legs**, the first lemma towards `cols`. If the legs `K` are closed by a positive functional (a cut step closes a leg in this way),
the form of `R` is positive on ALL labels of the other legs, of both parities, if and only if `InjCut R K`. Here: `Inj R` and one closed leg
are enough (Lemma 3.3 (iii) and Lemma 9.2 of the paper use this for a tile with one cut leg). -/

namespace KagomeGap.Kagome
open Finset

/-- the vectors `(m, σ) ↦ V_R |l, m>`, `m` the label of the closed legs `K`, have a left inverse on all labels `l` of the other legs -/
def InjCut (R : Finset Tri) (K : Finset Site) : Prop :=
  ∀ l₀ : Label, ∃ φ : ((↥K → Option (Fin 2)) → Fn) →ₗ[ℂ] ℂ,
    ∀ l, φ (fun m => Vc R (put K l m)) = if ∀ s ∈ legs R, s ∉ K → l s = l₀ s then 1 else 0

/-- one leg decides the parity -/
theorem one_leg {R : Finset Tri} {s₀ : Site} (h0 : s₀ ∈ legs R) (l : Label) (hl : l s₀ ≠ none) :
    Good R l ∨ Good R (Function.update l s₀ none) := by
  by_cases g : Good R l
  · exact Or.inl g
  · right
    obtain ⟨hs, d⟩ := mem_filter.1 h0
    have hn : s₀ ∉ (sites R).filter fun s => ¬(deg R s = 1 ∧ l s ≠ none) := fun q => (mem_filter.1 q).2 ⟨d, hl⟩
    have e : ((sites R).filter fun s => ¬(deg R s = 1 ∧ Function.update l s₀ none s ≠ none)) =
        insert s₀ ((sites R).filter fun s => ¬(deg R s = 1 ∧ l s ≠ none)) := by
      ext s
      rw [mem_insert, mem_filter, mem_filter]
      rcases eq_or_ne s s₀ with rfl | q
      · simp [hs]
      · simp [q]
    have c : cnt R (Function.update l s₀ none) = cnt R l + 1 := by
      unfold cnt; rw [e, card_insert_eq_ite, if_neg hn]
    rw [Good, c]
    exact Nat.even_add_one.2 g

theorem inj_cut {R : Finset Tri} (hR : Inj R) {K : Finset Site} {s₀ : Site} (h0 : s₀ ∈ K) (hK : K ⊆ legs R) : InjCut R K := by
  intro l₀
  obtain ⟨m, hm⟩ : ∃ m : ↥K → Option (Fin 2), Good R (put K l₀ m) := by
    have a : put K l₀ (fun _ => some 0) s₀ ≠ none := by rw [put_in h0]; exact Option.some_ne_none _
    rcases one_leg (hK h0) _ a with g | g
    · exact ⟨_, g⟩
    · refine ⟨fun s => if s.1 = s₀ then none else some 0, ?_⟩
      have e : put K l₀ (fun s => if s.1 = s₀ then none else some 0) = Function.update (put K l₀ fun _ => some 0) s₀ none := by
        funext s
        rcases eq_or_ne s s₀ with rfl | q
        · rw [put_in h0, Function.update_self, if_pos rfl]
        · rw [Function.update_of_ne q]
          by_cases hs : s ∈ K
          · rw [put_in hs, put_in hs, if_neg q]
          · rw [put_out hs, put_out hs]
      rw [e]; exact g
  obtain ⟨φ, hφ⟩ := hR _ hm
  refine ⟨φ.comp (LinearMap.proj m), fun l => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.proj_apply, hφ]
  refine if_congr ⟨fun H s hs n => ?_, fun H s hs => ?_⟩ rfl rfl
  · have := H s hs; rwa [put_out n, put_out n] at this
  · by_cases n : s ∈ K
    · rw [put_in n, put_in n]
    · rw [put_out n, put_out n]; exact H s hs n

/-- the definition is met: a tile with the closed leg `((1,0), u₂)` -/
theorem inj_cut_tile : InjCut (para 1 1) {⟨1, 0, 2⟩} :=
  inj_cut Tile.inj_tile (mem_singleton_self _) (by decide +kernel)
/-- and every parallelogram with any non-empty set of closed legs -/
theorem inj_cut_box {a b i j : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {K : Finset Site} (h : K.Nonempty) (hK : K ⊆ legs (box i a j b)) :
    InjCut (box i a j b) K := by
  obtain ⟨s, hs⟩ := h
  exact inj_cut (inj_box ha hb i j) hs hK
/-- control: with no closed leg the statement is false for the tile, one of the two parities is lost -/
theorem inj_cut_control : ¬InjCut (para 1 1) ∅ := by
  intro h
  have b : ∃ l : Label, ¬Good (para 1 1) l := by
    rcases one_leg (R := para 1 1) (s₀ := ⟨1, 0, 2⟩) (by decide +kernel) (fun _ => some 0) (Option.some_ne_none _) with g | g
    · refine ⟨Function.update (fun _ => some 0) ⟨1, 0, 2⟩ none, ?_⟩
      decide +kernel
    · exact absurd g (by decide +kernel)
  obtain ⟨l, hl⟩ := b
  obtain ⟨φ, hφ⟩ := h l
  have e : (fun m => Vc (para 1 1) (put ∅ l m)) = 0 := by
    funext m σ
    have : put ∅ l m = l := funext fun s => put_out (notMem_empty s)
    rw [this]
    exact (congrArg (Int.cast : ℤ → ℂ) (V_bad hl σ)).trans Int.cast_zero
  have := hφ l
  rw [e, map_zero, if_pos fun _ _ _ => rfl] at this
  exact zero_ne_one this
#print axioms inj_cut
#print axioms inj_cut_control
end KagomeGap.Kagome
