import KagomeGap.Kern

/-! **`kern` for all parallelograms**, and the theorem `gap_from_LT` without this premise. -/

namespace KagomeGap.Kagome
open Finset

/-- a vector as a function of all configurations, and back -/
def toFn (R : Finset Tri) : Hilb R →ₗ[ℂ] Fn where
  toFun ψ := fun σ => ψ fun s => σ s.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
noncomputable def ofFn (R : Finset Tri) : Fn →ₗ[ℂ] Hilb R where
  toFun f := WithLp.toLp 2 fun σ => f (ext σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ofFn_toFn {R : Finset Tri} (ψ : Hilb R) : ofFn R (toFn R ψ) = ψ := by
  ext σ
  change ψ (fun s => ext σ s.1) = ψ σ
  exact congrArg (fun τ => ψ τ) (funext fun s => ext_at σ s)

theorem toFn_ground {F R : Finset Tri} (h : F ⊆ R) {ψ : Hilb R} (hψ : ψ ∈ ground R F) : toFn R ψ ∈ GG F := by
  have key : ground R F ≤ (GG F).comap (toFn R) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨l, τ⟩, rfl⟩
    change toFn R (vec R F l τ) ∈ GG F
    have e : toFn R (vec R F l τ) = fun σ => Vc F l σ * (if ∀ s ∈ sites R, s ∉ sites F → σ s = τ s then (1 : ℂ) else 0) := by
      funext σ
      have x : ∀ s ∈ sites R, ext (R := R) (fun s => σ s.1) s = σ s := fun s hs => ext_at (fun s : ↥(sites R) => σ s.1) ⟨s, hs⟩
      change (if ∀ s ∈ sites R, s ∉ sites F → ext (R := R) (fun s => σ s.1) s = τ s then (V F l (ext (R := R) fun s => σ s.1) : ℂ) else 0) = _
      have c : (∀ s ∈ sites R, s ∉ sites F → ext (R := R) (fun s => σ s.1) s = τ s) ↔ ∀ s ∈ sites R, s ∉ sites F → σ s = τ s :=
        forall₂_congr fun s hs => by rw [x s hs]
      have v : V F l (ext (R := R) fun s => σ s.1) = V F l σ := V_on l fun s hs => x s (sites_mono h hs)
      rw [v]
      by_cases q : ∀ s ∈ sites R, s ∉ sites F → σ s = τ s
      · rw [if_pos (c.2 q), if_pos q, mul_one]; rfl
      · rw [if_neg fun k => q (c.1 k), if_neg q, mul_zero]
    rw [e]
    exact GG_mem l fun σ σ' h' => if_congr (forall₂_congr fun s _ => forall_congr' fun n => by rw [h' s n]) rfl rfl
  exact key hψ

theorem ofFn_GG {F R : Finset Tri} (h : F ⊆ R) {f : Fn} (hf : f ∈ GG F) : ofFn R f ∈ ground R F := by
  have key : GG F ≤ (ground R F).comap (ofFn R) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, β, hβ, rfl⟩
    change ofFn R (fun σ => Vc F l σ * β σ) ∈ ground R F
    have e : ofFn R (fun σ => Vc F l σ * β σ) = ∑ τ : ↥(sites R) → Fin 2,
        (if ∀ s : ↥(sites R), s.1 ∈ sites F → τ s = 0 then β (ext τ) else 0) • vec R F l (ext τ) := by
      ext σ
      rw [sum_at, Finset.sum_eq_single fun s => if s.1 ∈ sites F then 0 else σ s]
      · rw [smul_at, if_pos fun s hs => if_pos hs]
        have a : ∀ s, s ∉ sites F → ext (R := R) (fun s => if s.1 ∈ sites F then 0 else σ s) s = ext σ s := fun s hs => by
          unfold ext
          split_ifs
          · exact if_neg hs
          · rfl
        rw [hβ _ (ext σ) a]
        change (V F l (ext σ) : ℂ) * β (ext σ) = β (ext σ) * if ∀ s ∈ sites R, s ∉ sites F → ext σ s = _ then (V F l (ext σ) : ℂ) else 0
        rw [if_pos fun s _ hs => (a s hs).symm, mul_comm]
      · intro τ _ hτ
        rw [smul_at]
        by_cases p : ∀ s : ↥(sites R), s.1 ∈ sites F → τ s = 0
        · have q : ¬∀ s ∈ sites R, s ∉ sites F → ext σ s = ext τ s := fun q => hτ (funext fun s => by
            by_cases hs : s.1 ∈ sites F
            · rw [if_pos hs, p s hs]
            · have := q s.1 s.2 hs
              rw [ext_at, ext_at] at this
              rw [if_neg hs, this])
          have : vec R F l (ext τ) σ = 0 := if_neg q
          rw [this, mul_zero]
        · rw [if_neg p, zero_mul]
      · exact fun q => absurd (mem_univ _) q
    rw [e]
    exact Submodule.sum_mem _ fun τ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(l, ext τ), rfl⟩)
  exact key hf

theorem ground_iff {F R : Finset Tri} (h : F ⊆ R) (ψ : Hilb R) : ψ ∈ ground R F ↔ toFn R ψ ∈ GG F :=
  ⟨toFn_ground h, fun q => by have := ofFn_GG h q; rwa [ofFn_toFn] at this⟩

theorem far_cols {i a i' a' j b j' b' : ℕ} (h : i + a + 1 ≤ i') : ∀ s ∈ sites (box i a j b), s ∉ sites (box i' a' j' b') := by
  intro s hs hs'
  obtain ⟨t, ht, k, hk⟩ := mem_sites.1 hs
  obtain ⟨u, hu, m, hm⟩ := mem_sites.1 hs'
  have := near (hk.trans hm.symm)
  rw [mem_box] at ht hu
  omega
theorem far_rows {i a i' a' j b j' b' : ℕ} (h : j + b + 1 ≤ j') : ∀ s ∈ sites (box i a j b), s ∉ sites (box i' a' j' b') := by
  intro s hs hs'
  obtain ⟨t, ht, k, hk⟩ := mem_sites.1 hs
  obtain ⟨u, hu, m, hm⟩ := mem_sites.1 hs'
  have := near (hk.trans hm.symm)
  rw [mem_box] at ht hu
  omega

theorem inter_cols {i k j b : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) :
    GG (box i (k + 1) j b) ⊓ GG (box (i + k) 2 j b) ≤ GG (box i (k + 2) j b) := by
  obtain ⟨s₀, h0⟩ := sh_cols (i := i) (j := j) hk (le_refl 1) hb
  have cx : Disjoint (box (i + k + 1) 1 j b) (box i k j b ∪ box (i + k) 1 j b) := by
    rw [← box_cols]; exact (box_cols_dis (i := i) (a := k + 1)).symm
  have t : Three (box i k j b) (box (i + k) 1 j b) (box (i + k + 1) 1 j b) s₀ :=
    ⟨box_cols_dis, box_cols_dis.symm, cx, far_cols (by omega), inj_box hk hb i j, inj_box le_rfl hb _ j, h0⟩
  have e1 : box i (k + 1) j b = box i k j b ∪ box (i + k) 1 j b := box_cols
  have e2 : box (i + k) 2 j b = box (i + k + 1) 1 j b ∪ box (i + k) 1 j b := by
    rw [union_comm]; exact box_cols (a := 1) (a' := 1)
  have e3 : box i (k + 2) j b = box (i + k + 1) 1 j b ∪ (box i k j b ∪ box (i + k) 1 j b) := by
    rw [← e1, union_comm]; exact box_cols (a := k + 1) (a' := 1)
  rw [e1, e2, e3]; exact inter t

theorem inter_rows {i a j k : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) :
    GG (box i a j (k + 1)) ⊓ GG (box i a (j + k) 2) ≤ GG (box i a j (k + 2)) := by
  obtain ⟨s₀, h0⟩ := sh_rows (i := i) (j := j) ha hk (le_refl 1)
  have cx : Disjoint (box i a (j + k + 1) 1) (box i a j k ∪ box i a (j + k) 1) := by
    rw [← box_rows]; exact (box_rows_dis (j := j) (b := k + 1)).symm
  have t : Three (box i a j k) (box i a (j + k) 1) (box i a (j + k + 1) 1) s₀ :=
    ⟨box_rows_dis, box_rows_dis.symm, cx, far_rows (by omega), inj_box ha hk i j, inj_box ha le_rfl i _, h0⟩
  have e1 : box i a j (k + 1) = box i a j k ∪ box i a (j + k) 1 := box_rows
  have e2 : box i a (j + k) 2 = box i a (j + k + 1) 1 ∪ box i a (j + k) 1 := by
    rw [union_comm]; exact box_rows (b := 1) (b' := 1)
  have e3 : box i a j (k + 2) = box i a (j + k + 1) 1 ∪ (box i a j k ∪ box i a (j + k) 1) := by
    rw [← e1, union_comm]; exact box_rows (b := k + 1) (b' := 1)
  rw [e1, e2, e3]; exact inter t

/-- from the blocks of `2 × 2` tiles to the whole parallelogram: first columns, then rows -/
theorem fill {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {f : Fn} (h : ∀ i j, i + 2 ≤ a → j + 2 ≤ b → f ∈ GG (box i 2 j 2)) :
    f ∈ GG (box 0 a 0 b) := by
  have c : ∀ a', 2 ≤ a' → ∀ i j, i + a' ≤ a → j + 2 ≤ b → f ∈ GG (box i a' j 2) := by
    intro a' ha'
    induction a', ha' using Nat.le_induction with
    | base => exact h
    | succ m hm ih =>
      intro i j h1 h2
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact inter_cols (by omega) (by omega) ⟨ih i j (by omega) h2, h (i + k) j (by omega) h2⟩
  have r : ∀ b', 2 ≤ b' → ∀ j, j + b' ≤ b → f ∈ GG (box 0 a j b') := by
    intro b' hb'
    induction b', hb' using Nat.le_induction with
    | base => exact fun j hj => c a ha 0 j (by omega) hj
    | succ m hm ih =>
      intro j h1
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact inter_rows (by omega) (by omega) ⟨ih j (by omega), c a ha 0 (j + k) (by omega) (by omega)⟩
  exact r b hb 0 (by omega)

/-- **Proposition 2.2 (i): the kernel of `H` on `R_{a,b}` is `G`, for all `a, b ≥ 2`.** -/
theorem kern_all (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : (kag (para a b)).ker Finset.univ = ground (para a b) (para a b) := by
  have t0 : ∀ z, ∀ x : Hilb (para a b), term (para a b) z x = 0 ↔ x ∈ ground (para a b) (shift z (para 2 2)) := fun z x => by
    rw [term_apply, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]
  ext ψ
  constructor
  · intro h
    have q : toFn (para a b) ψ ∈ GG (box 0 a 0 b) := fill ha hb fun i j hi hj => by
      have hz : ((i : ℤ) - j, (i : ℤ) + 2 * j) ∈ terms (para a b) := (mem_terms _ _).2 fun t ht => by
        have := (mem_box (i := i) (a := 2) (j := j) (b := 2)).1 ht
        rw [mem_para]; push_cast at this; omega
      exact toFn_ground ((mem_terms _ _).1 hz) ((t0 _ ψ).1 (h ⟨_, hz⟩ (Finset.mem_univ _)))
    rw [box_para] at q
    exact (ground_iff (Finset.Subset.refl _) ψ).2 q
  · rintro h ⟨z, hz⟩ -
    have s := (mem_terms _ _).1 hz
    exact (t0 z ψ).2 ((ground_iff s ψ).2 (GG_mono s (toFn_ground (Finset.Subset.refl _) h)))

/-- **(LT) gives Theorem 2.1 (i)** with only two statements about the model left: `cols` and `rows` (Lemma 4.1 for the tensors). -/
theorem gap_from_LT' {P : Type*} {dep : P → ℝ} {val : P → Set ℝ}
    (H : ∃ C κ : ℝ, 0 < κ ∧ ∀ p, ∀ a ∈ val p, ∀ b ∈ val p, |Real.log a - Real.log b| ≤ C * Real.exp (-(κ * dep p)))
    {A θ : ℝ} (hA : 0 ≤ A) (hθ : 0 < θ) (m h₁ : ℕ)
    (cols : ∀ (w : ℕ × ℕ) (i a j b l q h : ℕ), i + a ≤ w.1 → j + b ≤ w.2 → 2 ≤ b → q ≤ a → l + h ≤ q → h₁ ≤ h →
      let y := kag (para w.1 w.2)
      Overlap dep val A θ m b (((h : ℝ) - h₁) / 2) (y.Pr (y.terms i q j b)) (y.Pr (y.terms (i + l) (a - l) j b)) (y.Pr (y.terms i a j b)))
    (rows : ∀ (w : ℕ × ℕ) (i a j b l q h : ℕ), i + a ≤ w.1 → j + b ≤ w.2 → 2 ≤ a → q ≤ b → l + h ≤ q → h₁ ≤ h →
      let y := kag (para w.1 w.2)
      Overlap dep val A θ m a (((h : ℝ) - h₁) / 2) (y.Pr (y.terms i a j q)) (y.Pr (y.terms i a (j + l) (b - l))) (y.Pr (y.terms i a j b))) :
    GapOnParallelograms := gap_from_LT H hA hθ m h₁ cols rows kern_all

#print axioms kern_all
#print axioms gap_from_LT'
end KagomeGap.Kagome
