import KagomeGap.Slice
import KagomeGap.Board

/-! **`base`**: every shape has a gap that depends neither on the place nor on the board around it. -/

namespace KagomeGap.Kagome
open scoped InnerProductSpace

def mv (z : ℤ × ℤ) (t : Tri) : Tri := ⟨t.x + z.1, t.y + z.2, t.up⟩
def mvS (z : ℤ × ℤ) (s : Site) : Site := ⟨s.x + z.1, s.y + z.2, s.d⟩

theorem mv_inj (z : ℤ × ℤ) : Function.Injective (mv z) := by
  rintro ⟨x, y, e⟩ ⟨x', y', e'⟩ h; simpa [mv] using h

theorem mvS_inj (z : ℤ × ℤ) : Function.Injective (mvS z) := by
  rintro ⟨x, y, e⟩ ⟨x', y', e'⟩ h; simpa [mvS] using h

theorem side_mv (z : ℤ × ℤ) (t : Tri) (k : Fin 3) : (mv z t).side k = mvS z (t.side k) := by
  obtain ⟨x, y, e⟩ := t
  cases e <;> fin_cases k <;> simp [Tri.side, mv, mvS] <;> omega

theorem mem_shift' {z : ℤ × ℤ} {F : Finset Tri} {t : Tri} : t ∈ shift z F ↔ ∃ u ∈ F, mv z u = t := Finset.mem_image

theorem mv_mem {z : ℤ × ℤ} {F : Finset Tri} {t : Tri} (h : t ∈ F) : mv z t ∈ shift z F := mem_shift'.2 ⟨t, h, rfl⟩

theorem shift_shift (z w : ℤ × ℤ) (F : Finset Tri) : shift z (shift w F) = shift (z + w) F := by
  ext t
  rw [mem_shift', mem_shift']
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨v, hv, rfl⟩ := mem_shift'.1 hu
    exact ⟨v, hv, by simp only [mv, Prod.fst_add, Prod.snd_add, Tri.mk.injEq, and_true]; constructor <;> ring⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, mv_mem hv, by simp only [mv, Prod.fst_add, Prod.snd_add, Tri.mk.injEq, and_true]; constructor <;> ring⟩

theorem shift_mono (z : ℤ × ℤ) {F G : Finset Tri} (h : F ⊆ G) : shift z F ⊆ shift z G := Finset.image_subset_image h

theorem site_shift {z : ℤ × ℤ} {F : Finset Tri} {s : Site} : mvS z s ∈ sites (shift z F) ↔ s ∈ sites F := by
  rw [mem_sites, mem_sites]
  constructor
  · rintro ⟨t, ht, k, h⟩
    obtain ⟨u, hu, rfl⟩ := mem_shift'.1 ht
    rw [side_mv] at h
    exact ⟨u, hu, k, mvS_inj z h⟩
  · rintro ⟨t, ht, k, rfl⟩; exact ⟨_, mv_mem ht, k, side_mv z t k⟩

theorem site_of_shift {z : ℤ × ℤ} {F : Finset Tri} {s : Site} (h : s ∈ sites (shift z F)) : ∃ r ∈ sites F, mvS z r = s := by
  obtain ⟨t, ht, k, rfl⟩ := mem_sites.1 h
  obtain ⟨u, hu, rfl⟩ := mem_shift'.1 ht
  exact ⟨u.side k, side_mem hu k, (side_mv z u k).symm⟩

theorem deg_shift (z : ℤ × ℤ) (F : Finset Tri) (s : Site) : deg (shift z F) (mvS z s) = deg F s := by
  have e : ((shift z F).filter fun t => ∃ k, t.side k = mvS z s) = (F.filter fun t => ∃ k, t.side k = s).image (mv z) := by
    ext t
    rw [Finset.mem_filter, Finset.mem_image, mem_shift']
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, k, hk⟩
      rw [side_mv] at hk
      exact ⟨u, Finset.mem_filter.2 ⟨hu, k, mvS_inj z hk⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨hF, k, hk⟩ := Finset.mem_filter.1 hu
      exact ⟨⟨u, hF, rfl⟩, k, by rw [side_mv, hk]⟩
  rw [deg, e, Finset.card_image_of_injective _ (mv_inj z), deg]

/-- the triangles of `F` and of its translate -/
noncomputable def triE (z : ℤ × ℤ) (F : Finset Tri) : ↥F ≃ ↥(shift z F) :=
  Equiv.ofBijective (fun t => ⟨mv z t.1, mv_mem t.2⟩)
    ⟨fun _ _ h => Subtype.ext (mv_inj z (congrArg Subtype.val h)), fun ⟨t, ht⟩ => by
      obtain ⟨u, hu, rfl⟩ := mem_shift'.1 ht; exact ⟨⟨u, hu⟩, rfl⟩⟩

theorem triE_val (z : ℤ × ℤ) (F : Finset Tri) (t : ↥F) : (triE z F t).1 = mv z t.1 := rfl

theorem used_shift (z : ℤ × ℤ) {F : Finset Tri} (c : Choice (shift z F)) (s : Site) :
    used c (mvS z s) = used (fun t => c (triE z F t) : Choice F) s := by
  unfold used
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type, ← Equiv.sum_comp (triE z F)]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => if_congr (and_congr ?_ Iff.rfl) rfl rfl
  simp only [triE_val, side_mv]
  exact (mvS_inj z).eq_iff

theorem covers_shift (z : ℤ × ℤ) {F : Finset Tri} (c : Choice (shift z F)) (l : Label) :
    Covers c l ↔ Covers (fun t => c (triE z F t) : Choice F) (l ∘ mvS z) := by
  constructor
  · intro H s hs
    have := H (mvS z s) (site_shift.2 hs)
    rwa [used_shift, deg_shift] at this
  · intro H s hs
    obtain ⟨r, hr, rfl⟩ := site_of_shift hs
    rw [used_shift, deg_shift]; exact H r hr

theorem amp_shift (z : ℤ × ℤ) {F : Finset Tri} (c : Choice (shift z F)) (σ : Site → Fin 2) :
    amp c σ = amp (fun t => c (triE z F t) : Choice F) (σ ∘ mvS z) := by
  unfold amp
  rw [← Equiv.prod_comp (triE z F)]
  refine Finset.prod_congr rfl fun t _ => ?_
  simp only [triE_val, side_mv, Function.comp]

/-- `V` does not change under translations -/
theorem V_shift (z : ℤ × ℤ) (F : Finset Tri) (l : Label) (σ : Site → Fin 2) :
    V (shift z F) l σ = V F (l ∘ mvS z) (σ ∘ mvS z) := by
  unfold V
  refine if_congr ⟨fun H s hs => ?_, fun H s hs => ?_⟩ ?_ rfl
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
    exact H (mvS z s) (Finset.mem_filter.2 ⟨site_shift.2 h1, by rw [deg_shift]; exact h2⟩)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
    obtain ⟨r, hr, rfl⟩ := site_of_shift h1
    exact H r (Finset.mem_filter.2 ⟨hr, by rw [deg_shift] at h2; exact h2⟩)
  · exact Fintype.sum_equiv ((triE z F).symm.arrowCongr (Equiv.refl _)) _ _ fun c =>
      if_congr (covers_shift z c l) (amp_shift z c σ) rfl

section Embed
variable {R R₀ : Finset Tri} {z : ℤ × ℤ} (hR : shift z R₀ ⊆ R)

theorem sites_mono {F G : Finset Tri} (h : F ⊆ G) : sites F ⊆ sites G := Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- the spins of the small region inside the large one -/
def inc (s : ↥(sites R₀)) : ↥(sites R) := ⟨mvS z s.1, sites_mono hR (site_shift.2 s.2)⟩

theorem inc_inj : Function.Injective (inc hR) := fun _ _ h => Subtype.ext (mvS_inj z (congrArg Subtype.val h))

theorem part_shift {F : Finset Tri} (hF : F ⊆ R₀) : part R (shift z F) = (part R₀ F).image (inc hR) := by
  ext s
  rw [part, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨r, hr, e⟩ := site_of_shift h
    exact ⟨⟨r, sites_mono hF hr⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩, Subtype.ext e⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨Finset.mem_univ _, site_shift.2 (Finset.mem_filter.1 hr).2⟩

theorem vec_val {F : Finset Tri} (hF : F ⊆ R₀) (l : Label) (σ : ↥(sites R) → Fin 2) :
    V (shift z F) l (ext σ) = V F (l ∘ mvS z) (ext (σ ∘ inc hR)) := by
  rw [V_shift]
  refine V_on _ fun s hs => ?_
  have h0 : s ∈ sites R₀ := sites_mono hF hs
  rw [ext_at (σ ∘ inc hR) ⟨s, h0⟩]
  exact ext_at σ (inc hR ⟨s, h0⟩)

theorem slice_ground {F : Finset Tri} (hF : F ⊆ R₀) (ρ : ↥(sites R) → Fin 2) :
    ∀ x ∈ ground R (shift z F), slice (inc hR) ρ x ∈ ground R₀ F := by
  rw [ground_eq, ground_eq, part_shift hR hF]
  refine slice_loc (inc_inj hR) ?_ ρ
  rintro _ ⟨l, rfl⟩
  exact ⟨_, ⟨l ∘ mvS z, rfl⟩, fun σ => by simp only [vec_val hR hF]⟩

theorem glue_ground {F : Finset Tri} (hF : F ⊆ R₀) (ρ : ↥(sites R) → Fin 2) :
    ∀ x ∈ ground R₀ F, glue (inc hR) ρ x ∈ ground R (shift z F) := by
  rw [ground_eq, ground_eq, part_shift hR hF]
  refine glue_loc (inc_inj hR) ?_ ρ
  rintro _ ⟨l, rfl⟩
  refine ⟨_, ⟨l ∘ mvS (-z), rfl⟩, fun σ => ?_⟩
  have : (l ∘ mvS (-z)) ∘ mvS z = l := by
    funext s; simp [mvS]
  simp only [vec_val hR hF, this]

end Embed

/-- where a translate inside `R_{a,b}` lies -/
theorem term_range {a b : ℕ} {z : ℤ × ℤ} (h : z ∈ terms (para a b)) :
    0 ≤ (2 * z.1 + z.2) / 3 ∧ (5 + 2 * z.1 + z.2) / 3 < a ∧ 0 ≤ (z.2 - z.1) / 3 ∧ (5 + z.2 - z.1) / 3 < b := by
  have hz := (mem_terms _ _).1 h
  have hi : (⟨1, 1, true⟩ : Tri) ∈ para 2 2 ∧ (⟨-2, 2, true⟩ : Tri) ∈ para 2 2 ∧ (⟨-1, 0, true⟩ : Tri) ∈ para 2 2 ∧
      (⟨0, -1, true⟩ : Tri) ∈ para 2 2 := by decide +kernel
  have h1 := (mem_para a b _).1 (hz (mv_mem hi.1))
  have h2 := (mem_para a b _).1 (hz (mv_mem hi.2.1))
  have h3 := (mem_para a b _).1 (hz (mv_mem hi.2.2.1))
  have h4 := (mem_para a b _).1 (hz (mv_mem hi.2.2.2))
  simp only [mv, col, row, if_true] at h1 h2 h3 h4
  omega

theorem col_mv (i j : ℕ) (t : Tri) : col (mv ((i : ℤ) - j, i + 2 * j) t) = col t + i := by
  obtain ⟨x, y, e⟩ := t
  cases e <;> simp only [col, mv, if_true, if_false, Bool.false_eq_true] <;> omega

theorem row_mv (i j : ℕ) (t : Tri) : row (mv ((i : ℤ) - j, i + 2 * j) t) = row t + j := by
  obtain ⟨x, y, e⟩ := t
  cases e <;> simp only [row, mv, if_true, if_false, Bool.false_eq_true] <;> omega

theorem term_apply (R : Finset Tri) (z : ℤ × ℤ) (x : Hilb R) :
    term R z x = x - (ground R (shift z (para 2 2))).starProjection x := rfl

/-- **one gap for a shape at every place of every board** -/
theorem base (a b : ℕ) : ∃ g, 0 < g ∧ ∀ (w : ℕ × ℕ) (i j : ℕ), i + a ≤ w.1 → j + b ≤ w.2 →
    (kag (para w.1 w.2)).Gap g ((kag (para w.1 w.2)).terms i a j b) := by
  obtain ⟨g, g0, hg⟩ := (kag (para a b)).exists_gap Finset.univ
  refine ⟨g, g0, fun w i j hi hj => ?_⟩
  set z : ℤ × ℤ := ((i : ℤ) - j, i + 2 * j) with hz
  have hR : shift z (para a b) ⊆ para w.1 w.2 := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := mem_shift'.1 ht
    have := (mem_para _ _ _).1 hu
    rw [mem_para, hz, col_mv, row_mv]; omega
  have sub : ∀ t : ↥(terms (para a b)), shift t.1 (para 2 2) ⊆ para a b := fun t => (mem_terms _ _).1 t.2
  let f : ↥(terms (para a b)) → ↥(terms (para w.1 w.2)) := fun t =>
    ⟨z + t.1, (mem_terms _ _).2 (by rw [← shift_shift]; exact (shift_mono z (sub t)).trans hR)⟩
  refine gap_slice (inc_inj hR) (kag (para w.1 w.2)) (kag (para a b)) f (fun t => ?_) (fun t _ t' _ h => ?_)
    (fun t _ ρ ψ => ?_) (fun t _ ρ χ => ?_) hg
  · rw [Sys.mem_terms]
    change (i ≤ ((2 * t.1.1 + t.1.2) / 3).toNat ∧ ((5 + 2 * t.1.1 + t.1.2) / 3).toNat < i + a ∧
      j ≤ ((t.1.2 - t.1.1) / 3).toNat ∧ ((5 + t.1.2 - t.1.1) / 3).toNat < j + b) ↔ _
    have r := term_range t.2
    constructor
    · intro h
      refine ⟨⟨(t.1.1 - z.1, t.1.2 - z.2), (mem_terms _ _).2 fun u hu => ?_⟩, Finset.mem_univ _, ?_⟩
      · obtain ⟨v, hv, rfl⟩ := mem_shift'.1 hu
        have q := F_range v hv
        rw [mem_para]
        simp only [col, row, mv, hz] at q ⊢
        generalize (if v.up then (2 : ℤ) else 1) = e1 at *
        generalize (if v.up then (1 : ℤ) else 2) = e2 at *
        omega
      · refine Subtype.ext (Prod.ext ?_ ?_) <;> simp [f]
    · rintro ⟨t', -, rfl⟩
      have r' := term_range t'.2
      simp only [f, hz, Prod.fst_add, Prod.snd_add] at r ⊢
      omega
  · exact Subtype.ext (add_left_cancel (congrArg Subtype.val h))
  · have e := intertwine (slice_adj (inc_inj hR) ρ) (ground (para w.1 w.2) (shift z (shift t.1 (para 2 2))))
      (ground (para a b) (shift t.1 (para 2 2))) (slice_ground hR (sub t) ρ) (glue_ground hR (sub t) ρ) ψ
    have s := star_congr (congrArg (ground (para w.1 w.2)) (shift_shift z t.1 (para 2 2)))
    rw [s] at e
    change term (para a b) t.1 (slice (inc hR) ρ ψ) = slice (inc hR) ρ (term (para w.1 w.2) (z + t.1) ψ)
    rw [term_apply, term_apply, map_sub, e]
  · have e := intertwine (glue_adj (inc_inj hR) ρ) (ground (para a b) (shift t.1 (para 2 2)))
      (ground (para w.1 w.2) (shift z (shift t.1 (para 2 2)))) (glue_ground hR (sub t) ρ) (slice_ground hR (sub t) ρ) χ
    have s := star_congr (congrArg (ground (para w.1 w.2)) (shift_shift z t.1 (para 2 2)))
    rw [s] at e
    change term (para w.1 w.2) (z + t.1) (glue (inc hR) ρ χ) = glue (inc hR) ρ (term (para a b) t.1 χ)
    rw [term_apply, term_apply, map_sub, e]

#print axioms base
end KagomeGap.Kagome
