import KagomeGap.Local
import KagomeGap.Model
import KagomeGap.Main

/-! The kagome Hamiltonian is a `Sys`: columns, rows, translates without a common spin commute. -/

namespace KagomeGap.Kagome
open scoped InnerProductSpace

/-- column and row of the tile of a triangle -/
def col (t : Tri) : ℤ := (2 * t.x + t.y + if t.up then 2 else 1) / 3
def row (t : Tri) : ℤ := (t.y - t.x + if t.up then 1 else 2) / 3

theorem mem_star (x y : ℤ) (t : Tri) : t ∈ star x y ↔
    (t = ⟨x, y, true⟩ ∨ t = ⟨x - 1, y, true⟩ ∨ t = ⟨x, y - 1, true⟩ ∨ t = ⟨x, y, false⟩ ∨ t = ⟨x, y - 1, false⟩ ∨
      t = ⟨x + 1, y - 1, false⟩) := by simp [star]

theorem mem_para (a b : ℕ) (t : Tri) : t ∈ para a b ↔ 0 ≤ col t ∧ col t < a ∧ 0 ≤ row t ∧ row t < b := by
  rw [para, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨m, n⟩, hp, ht⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [mem_star] at ht
    simp only at hp ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [col, row, if_true, if_false, Bool.false_eq_true] <;> omega
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨((col t).toNat, (row t).toNat), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; constructor <;> simp only <;> omega
    · rw [mem_star]
      obtain ⟨x, y, up⟩ := t
      cases up <;> simp only [col, row, if_true, if_false, Bool.false_eq_true, Tri.mk.injEq, and_true, and_false, or_false,
        false_or, reduceCtorEq] at * <;> omega

/-- triangles with a common side lie in the same or in neighbouring columns and rows -/
theorem near {s t : Tri} {k l : Fin 3} (h : s.side k = t.side l) :
    col s ≤ col t + 1 ∧ col t ≤ col s + 1 ∧ row s ≤ row t + 1 ∧ row t ≤ row s + 1 := by
  obtain ⟨x, y, up⟩ := s
  obtain ⟨x', y', up'⟩ := t
  cases up <;> cases up' <;> fin_cases k <;> fin_cases l <;>
    simp [Tri.side, col, row] at h ⊢ <;> omega

/-- the numbers `2x + y + ..`, `y - x + ..` on the block `F` -/
theorem F_range : ∀ t ∈ para 2 2, (0 ≤ 2 * t.x + t.y + (if t.up then 2 else 1) ∧ 2 * t.x + t.y + (if t.up then 2 else 1) ≤ 5) ∧
    0 ≤ t.y - t.x + (if t.up then 1 else 2) ∧ t.y - t.x + (if t.up then 1 else 2) ≤ 5 := by decide +kernel

/-- the spins of `R` that belong to `F` -/
def part (R F : Finset Tri) : Finset ↥(sites R) := Finset.univ.filter fun s => s.1 ∈ sites F

/-- the vectors `V_F |l>` -/
def vecs (R F : Finset Tri) : Set ((↥(sites R) → Fin 2) → ℂ) := Set.range fun (l : Label) σ => (V F l (ext σ) : ℂ)

theorem side_mem {F : Finset Tri} {t : Tri} (ht : t ∈ F) (k : Fin 3) : t.side k ∈ sites F :=
  Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩⟩

theorem V_on {F : Finset Tri} (l : Label) {σ σ' : Site → Fin 2} (h : ∀ s ∈ sites F, σ s = σ' s) : V F l σ = V F l σ' := by
  have a : ∀ c : Choice F, amp c σ = amp c σ' := fun c => by
    refine Finset.prod_congr rfl fun t _ => ?_
    rcases c t with _ | f
    · rfl
    · simp only [h _ (side_mem t.2 _)]
  have b : (∀ s ∈ legs F, l s = none ∨ l s = some (σ s)) ↔ ∀ s ∈ legs F, l s = none ∨ l s = some (σ' s) := by
    refine forall₂_congr fun s hs => ?_
    rw [h s (Finset.mem_filter.1 hs).1]
  unfold V
  simp only [a, b]

theorem vecs_on (R F : Finset Tri) : ∀ v ∈ vecs R F, On (part R F) v := by
  rintro _ ⟨l, rfl⟩ σ σ' h
  have : V F l (ext σ) = V F l (ext σ') := V_on l fun s hs => by
    unfold ext
    by_cases hR : s ∈ sites R
    · rw [dif_pos hR, dif_pos hR]; exact h ⟨s, hR⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩)
    · rw [dif_neg hR, dif_neg hR]
  simp only [this]

theorem ext_at {R : Finset Tri} (σ : ↥(sites R) → Fin 2) (s : ↥(sites R)) : ext σ s.1 = σ s := by
  unfold ext; rw [dif_pos s.2]

theorem ground_eq (R F : Finset Tri) : ground R F = loc (part R F) (vecs R F) := by
  have key : ∀ l (τ : Site → Fin 2), vec R F l τ = gen (part R F) (fun σ => (V F l (ext σ) : ℂ)) fun s => τ s.1 := by
    intro l τ
    ext σ
    rw [gen_apply]
    change (if _ then _ else _) = _
    refine if_congr ⟨fun h s hs => ?_, fun h s hs hF => ?_⟩ rfl rfl
    · rw [← ext_at σ s]
      exact h s.1 s.2 fun hF => hs (Finset.mem_filter.2 ⟨Finset.mem_univ _, hF⟩)
    · have := h ⟨s, hs⟩ fun hp => hF (Finset.mem_filter.1 hp).2
      rw [← ext_at σ ⟨s, hs⟩] at this; exact this
  unfold ground loc
  congr 1
  ext x
  constructor
  · rintro ⟨⟨l, τ⟩, rfl⟩; exact ⟨_, ⟨l, rfl⟩, _, key l τ⟩
  · rintro ⟨_, ⟨l, rfl⟩, τ, rfl⟩
    refine ⟨(l, ext τ), ?_⟩
    change vec R F l (ext τ) = _
    rw [key]; congr 1; funext s; exact ext_at τ s

theorem proj_compl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {P : E →L[ℂ] E} (h : Proj P) : Proj (1 - P) where
  idem x := by
    change (x - P x) - P (x - P x) = x - P x
    rw [map_sub, h.idem, sub_self, sub_zero]
  symm x y := by
    change ⟪x - P x, y⟫_ℂ = ⟪x, y - P y⟫_ℂ
    rw [inner_sub_left, inner_sub_right, h.symm]

theorem mem_sites {R : Finset Tri} {s : Site} : s ∈ sites R ↔ ∃ t ∈ R, ∃ k, t.side k = s := by simp [sites]

theorem mem_shift {z : ℤ × ℤ} {F : Finset Tri} {t : Tri} : t ∈ shift z F ↔ ∃ u ∈ F, (⟨u.x + z.1, u.y + z.2, u.up⟩ : Tri) = t :=
  Finset.mem_image

/-- translates two columns or two rows apart have no common spin; `F` = any set of triangles in the range of `F_range` -/
theorem apart' {F : Finset Tri} (hF : ∀ t ∈ F, (0 ≤ 2 * t.x + t.y + (if t.up then 2 else 1) ∧ 2 * t.x + t.y + (if t.up then 2 else 1) ≤ 5) ∧
    0 ≤ t.y - t.x + (if t.up then 1 else 2) ∧ t.y - t.x + (if t.up then 1 else 2) ≤ 5)
    {z w : ℤ × ℤ} (h : ((5 + 2 * z.1 + z.2) / 3).toNat + 2 ≤ ((2 * w.1 + w.2) / 3).toNat ∨
    ((5 + z.2 - z.1) / 3).toNat + 2 ≤ ((w.2 - w.1) / 3).toNat) :
    ∀ s ∈ sites (shift z F), s ∉ sites (shift w F) := by
  intro s h1 h2
  obtain ⟨t, ht, k, rfl⟩ := mem_sites.1 h1
  obtain ⟨u, hu, l, hl⟩ := mem_sites.1 h2
  obtain ⟨⟨x, y, e⟩, ht', rfl⟩ := mem_shift.1 ht
  obtain ⟨⟨x', y', e'⟩, hu', rfl⟩ := mem_shift.1 hu
  have n := near hl
  have a := hF _ ht'
  have b := hF _ hu'
  obtain ⟨z1, z2⟩ := z
  obtain ⟨w1, w2⟩ := w
  clear hl ht hu ht' hu' h1 h2 hF
  cases e <;> cases e' <;> simp only [col, row, if_true, if_false, Bool.false_eq_true] at n a b h <;> omega

theorem apart {z w : ℤ × ℤ} (h : ((5 + 2 * z.1 + z.2) / 3).toNat + 2 ≤ ((2 * w.1 + w.2) / 3).toNat ∨
    ((5 + z.2 - z.1) / 3).toNat + 2 ≤ ((w.2 - w.1) / 3).toNat) :
    ∀ s ∈ sites (shift z (para 2 2)), s ∉ sites (shift w (para 2 2)) := apart' F_range h

theorem star_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K K' : Submodule ℂ E}
    [K.HasOrthogonalProjection] [K'.HasOrthogonalProjection] (h : K = K') : K.starProjection = K'.starProjection := by
  subst h; rfl

/-- one term: `1 -` projection onto `G_F' ⊗ (all other spins)` -/
noncomputable def term (R : Finset Tri) (z : ℤ × ℤ) : Hilb R →L[ℂ] Hilb R :=
  1 - (ground R (shift z (para 2 2))).starProjection

theorem term_proj (R : Finset Tri) (z : ℤ × ℤ) : Proj (term R z) := proj_compl (proj_star _)

theorem compl_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {P Q : E →L[ℂ] E} (h : ∀ x, P (Q x) = Q (P x))
    (x : E) : (1 - P) ((1 - Q) x) = (1 - Q) ((1 - P) x) := by
  change (x - Q x) - P (x - Q x) = (x - P x) - Q (x - P x)
  rw [map_sub, map_sub, h]; abel

theorem ground_comm (R F F' : Finset Tri) (h : ∀ s ∈ sites F, s ∉ sites F') (x : Hilb R) :
    (ground R F).starProjection ((ground R F').starProjection x) = (ground R F').starProjection ((ground R F).starProjection x) := by
  have d : Disjoint (part R F) (part R F') := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    exact h s.1 (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
  simp only [ground_eq]
  exact loc_comm d (vecs_on R F) (vecs_on R F') x

theorem term_comm (R : Finset Tri) {z w : ℤ × ℤ} (h : ((5 + 2 * z.1 + z.2) / 3).toNat + 2 ≤ ((2 * w.1 + w.2) / 3).toNat ∨
    ((5 + z.2 - z.1) / 3).toNat + 2 ≤ ((w.2 - w.1) / 3).toNat) (x : Hilb R) :
    term R z (term R w x) = term R w (term R z x) :=
  compl_comm (ground_comm R _ _ (apart h)) x

/-- **the kagome Hamiltonian on a region as a `Sys`** -/
noncomputable def kag (R : Finset Tri) : Sys (Hilb R) ↥(terms R) where
  P z := term R z.1
  proj z := term_proj R z.1
  c0 z := ((2 * z.1.1 + z.1.2) / 3).toNat
  c1 z := ((5 + 2 * z.1.1 + z.1.2) / 3).toNat
  r0 z := ((z.1.2 - z.1.1) / 3).toNat
  r1 z := ((5 + z.1.2 - z.1.1) / 3).toNat
  col z := by constructor <;> omega
  row z := by constructor <;> omega
  comm z w h x := term_comm R h x

/-- all terms inside the parallelogram -/
theorem kag_all (a b : ℕ) : (kag (para a b)).terms 0 a 0 b = Finset.univ := by
  ext z
  rw [Sys.mem_terms]
  refine ⟨fun _ => Finset.mem_univ _, fun _ => ?_⟩
  have hz := (mem_terms _ _).1 z.2
  have hi : (⟨1, 1, true⟩ : Tri) ∈ para 2 2 ∧ (⟨-2, 2, true⟩ : Tri) ∈ para 2 2 := by decide +kernel
  have h1 := (mem_para a b _).1 (hz (Finset.mem_image.2 ⟨_, hi.1, rfl⟩))
  have h2 := (mem_para a b _).1 (hz (Finset.mem_image.2 ⟨_, hi.2, rfl⟩))
  simp only [col, row, if_true] at h1 h2
  change 0 ≤ ((2 * z.1.1 + z.1.2) / 3).toNat ∧ ((5 + 2 * z.1.1 + z.1.2) / 3).toNat < 0 + a ∧
    0 ≤ ((z.1.2 - z.1.1) / 3).toNat ∧ ((5 + z.1.2 - z.1.1) / 3).toNat < 0 + b
  refine ⟨Nat.zero_le _, ?_, Nat.zero_le _, ?_⟩ <;> omega

/-- **Theorem 2.1 (i) from four premises.** `ovc`, `ovr`: the bound for long overlaps (Lemma 4.1 with (LT));
`base`: every shape has a gap that does not depend on the place and on the board around it; `kern`: Proposition 2.2 (i). -/
theorem gap_of {K c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hc1 : c < 1)
    (ovc : ∀ (w : ℕ × ℕ) (i a j b l q h : ℕ), i + a ≤ w.1 → j + b ≤ w.2 → 2 ≤ b → q ≤ a → l + h ≤ q →
      K * Real.log (2 + b) ≤ h → (kag (para w.1 w.2)).ang i a j b l q ≤ c)
    (ovr : ∀ (w : ℕ × ℕ) (i a j b l q h : ℕ), i + a ≤ w.1 → j + b ≤ w.2 → 2 ≤ a → q ≤ b → l + h ≤ q →
      K * Real.log (2 + a) ≤ h → (kag (para w.1 w.2)).flip.ang j b i a l q ≤ c)
    (base : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → ∃ g, 0 < g ∧ ∀ (w : ℕ × ℕ) (i j : ℕ), i + a ≤ w.1 → j + b ≤ w.2 →
      (kag (para w.1 w.2)).Gap g ((kag (para w.1 w.2)).terms i a j b))
    (kern : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → (kag (para a b)).ker Finset.univ = ground (para a b) (para a b)) :
    GapOnParallelograms := by
  obtain ⟨γ, h0, h⟩ := gap_all (fun w : ℕ × ℕ => Hilb (para w.1 w.2)) (fun w => ↥(terms (para w.1 w.2)))
    (fun w => kag (para w.1 w.2)) Prod.fst Prod.snd hK hc hc1 ovc ovr base
  refine ⟨γ, h0, fun a b ha hb ψ => ?_⟩
  have g := h a b ha hb (a, b) 0 0 (by simp) (by simp) ψ
  have hH : ham (para a b) = ∑ z ∈ (Finset.univ : Finset ↥(terms (para a b))), (kag (para a b)).P z := by
    rw [ham, ← Finset.sum_coe_sort]; rfl
  have e := (kag (para a b)).en_eq Finset.univ ψ
  simp only [kag_all] at g
  have pr : (kag (para a b)).Pr Finset.univ = (ground (para a b) (para a b)).starProjection := star_congr (kern a b ha hb)
  rw [pr, e, ← hH] at g
  refine ⟨⟨fun hz => ?_, fun hz => ?_⟩, g⟩
  · rw [← kern a b ha hb]
    rw [← hH, hz, inner_zero_right, Sys.en] at e
    intro z hz'
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 e z hz'
    simpa using this
  · rw [← kern a b ha hb] at hz
    rw [hH, ContinuousLinearMap.sum_apply]
    exact Finset.sum_eq_zero fun z hz' => hz z hz'

#print axioms gap_of
end KagomeGap.Kagome
