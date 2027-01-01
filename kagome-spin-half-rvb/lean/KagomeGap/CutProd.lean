import KagomeGap.CutSplit

/-! **The complete cut is a product**: if all steps that `L` and `Q` share are cut, `V` of `L ∪ Q` is `V_L ⊗ V_Q`; every cut end is a leg of its side. -/

namespace KagomeGap.Kagome
open Finset

/-- on which side of `s` lies `L` -/
def sd (L : Finset Tri) (s : Site) : Bool := decide (nb s true ∈ L)
/-- the label of one side, `η s` = its end at the cut step `s` -/
def lS (K : Finset Site) (η : Site → Bool) (l : Label) (q : Site → Bool → Bool) (σ : Site → Bool → Fin 2) : Label :=
  fun s => if s ∈ K then (if q s (η s) then none else some (σ s (η s))) else l s
/-- the spins of one side -/
def sS (K : Finset Site) (η : Site → Bool) (σ : Site → Bool → Fin 2) : Site → Fin 2 := fun s => if s ∈ K then σ s (η s) else σ s true

theorem sd_spec {L Q : Finset Tri} (h : Disjoint L Q) {s : Site} (hs : s ∈ sh L Q) :
    (nb s (sd L s) ∈ L ∧ nb s (!sd L s) ∉ L) ∧ nb s (!sd L s) ∈ Q ∧ nb s (sd L s) ∉ Q := by
  obtain ⟨d1, d2⟩ := deg_sh h hs
  rw [deg_eq] at d1 d2
  have a : ∀ t, t ∈ L → t ∉ Q := fun t h1 h2 => disjoint_left.1 h h1 h2
  by_cases p : nb s true ∈ L
  · have q := a _ p
    have e : sd L s = true := decide_eq_true p
    rw [e]
    simp only [p, q, if_true, if_false, Bool.not_true] at d1 d2 ⊢
    by_cases p' : nb s false ∈ L <;> by_cases q' : nb s false ∈ Q <;> simp_all
  · have e : sd L s = false := decide_eq_false p
    rw [e]
    simp only [p, if_false, Bool.not_false] at d1 d2 ⊢
    by_cases p' : nb s false ∈ L
    · have q' := a _ p'
      by_cases q : nb s true ∈ Q <;> simp_all
    · simp_all

theorem am_ext {t : Tri} {f g : Site → Fin 2} (h : ∀ k, f (t.side k) = g (t.side k)) (o : Option (Fin 3)) : am o t f = am o t g := by
  cases o with
  | none => rfl
  | some k => simp only [am, h]

theorem bool2 {p : Bool → Prop} (η : Bool) : (∀ b, p b) ↔ p η ∧ p (!η) := by
  cases η <;> simp [Bool.forall_bool, and_comm]

theorem usedEnd_join {L Q : Finset Tri} (h : Disjoint L Q) (c : Choice L × Choice Q) (s : Site) (b : Bool) :
    usedEnd (joinE h c) s b = usedEnd c.1 s b + usedEnd c.2 s b := by
  rw [usedEnd_sum, usedEnd_sum, usedEnd_sum]
  exact sum_join h c fun o t => ∑ k : Fin 3, if t.side k = s then (if t.up = b then uses o k else 0) else 0

theorem one_end {T : Finset Tri} (c : Choice T) {s : Site} {η : Bool} (h : nb s (!η) ∉ T) : usedEnd c s η = used c s := by
  rw [used_ends]
  have := usedEnd_off c h
  cases η
  · rw [Bool.not_false] at this; rw [this, zero_add]
  · rw [Bool.not_true] at this; rw [this, add_zero]

theorem amp_side {K : Finset Site} {T : Finset Tri} {η : Site → Bool} {σ : Site → Bool → Fin 2} (c : Choice T)
    (h1 : ∀ s ∈ K, nb s (!η s) ∉ T) (h2 : ∀ s ∈ sites T, s ∉ K → σ s true = σ s false) :
    ∏ t : ↥T, am (c t) t.1 (fun s => σ s t.1.up) = amp c (sS K η σ) := by
  rw [amp_am]
  refine prod_congr rfl fun t _ => am_ext (fun k => ?_) _
  by_cases hK : t.1.side k ∈ K
  · have e : t.1.up = η (t.1.side k) := by
      by_contra n
      have n' : t.1.up = !η (t.1.side k) := by cases h : t.1.up <;> cases h' : η (t.1.side k) <;> simp_all
      refine h1 _ hK ?_
      rw [← n', ← ((side_iff _ _ _).1 rfl).1]; exact t.2
    simp only [sS, if_pos hK, e]
  · simp only [sS, if_neg hK]
    have := h2 _ (side_mem t.2 k) hK
    cases t.1.up
    · exact this.symm
    · rfl

/-- **Product form** -/
theorem VM_prod {L Q : Finset Tri} (h : Disjoint L Q) (l : Label) (q : Site → Bool → Bool) (σ : Site → Bool → Fin 2)
    (tied : ∀ s ∈ sites (L ∪ Q), s ∉ sh L Q → σ s true = σ s false) : VM (L ∪ Q) (sh L Q) l q σ =
      V L (lS (sh L Q) (sd L) l q σ) (sS (sh L Q) (sd L) σ) *
      V Q (lS (sh L Q) (fun s => !sd L s) l q σ) (sS (sh L Q) (fun s => !sd L s) σ) := by
  rw [VM_sum, V_sum, V_sum, sum_mul_sum, ← (joinE h).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun c₁ _ => sum_congr rfl fun c₂ _ => ?_
  have am2 : ampM (joinE h (c₁, c₂)) σ = amp c₁ (sS (sh L Q) (sd L) σ) * amp c₂ (sS (sh L Q) (fun s => !sd L s) σ) := by
    rw [ampM_am, ← (tE h).prod_comp, Fintype.prod_sum_type]
    congr 1
    · rw [← amp_side c₁ (fun s hs => (sd_spec h hs).1.2) fun s hs n => tied s (by rw [sites_union]; exact mem_union_left _ hs) n]
      refine prod_congr rfl fun t _ => ?_
      rw [joinE_apply]; rfl
    · rw [← amp_side c₂ (fun s hs => by rw [Bool.not_not]; exact (sd_spec h hs).2.2)
        fun s hs n => tied s (by rw [sites_union]; exact mem_union_right _ hs) n]
      refine prod_congr rfl fun t _ => ?_
      rw [joinE_apply]; rfl
  have key : (Ok (L ∪ Q) l (fun s => σ s true) ∧ CoversM (sh L Q) (joinE h (c₁, c₂)) l q) ↔
      (Ok L (lS (sh L Q) (sd L) l q σ) (sS (sh L Q) (sd L) σ) ∧ Covers c₁ (lS (sh L Q) (sd L) l q σ)) ∧
      (Ok Q (lS (sh L Q) (fun s => !sd L s) l q σ) (sS (sh L Q) (fun s => !sd L s) σ) ∧ Covers c₂ (lS (sh L Q) (fun s => !sd L s) l q σ)) := by
    have e0 : (Ok (L ∪ Q) l (fun s => σ s true) ∧ CoversM (sh L Q) (joinE h (c₁, c₂)) l q) ↔ ∀ s ∈ sites (L ∪ Q),
        (deg (L ∪ Q) s = 1 → l s = none ∨ l s = some (σ s true)) ∧ (if s ∈ sh L Q then ∀ b, usedEnd (joinE h (c₁, c₂)) s b = (if q s b then 1 else 0)
          else used (joinE h (c₁, c₂)) s = if deg (L ∪ Q) s = 1 ∧ l s ≠ none then 0 else 1) :=
      ⟨fun H s hs => ⟨fun d => H.1 s (mem_filter.2 ⟨hs, d⟩), H.2 s hs⟩,
        fun H => ⟨fun s hs => (H s (mem_filter.1 hs).1).1 (mem_filter.1 hs).2, fun s hs => (H s hs).2⟩⟩
    rw [e0, okcov, okcov]
    have per : ∀ s ∈ sites (L ∪ Q), ((deg (L ∪ Q) s = 1 → l s = none ∨ l s = some (σ s true)) ∧
        (if s ∈ sh L Q then ∀ b, usedEnd (joinE h (c₁, c₂)) s b = (if q s b then 1 else 0)
          else used (joinE h (c₁, c₂)) s = if deg (L ∪ Q) s = 1 ∧ l s ≠ none then 0 else 1)) ↔
        (s ∈ sites L → (deg L s = 1 → lS (sh L Q) (sd L) l q σ s = none ∨ lS (sh L Q) (sd L) l q σ s = some (sS (sh L Q) (sd L) σ s)) ∧
          used c₁ s = if deg L s = 1 ∧ lS (sh L Q) (sd L) l q σ s ≠ none then 0 else 1) ∧
        (s ∈ sites Q → (deg Q s = 1 → lS (sh L Q) (fun s => !sd L s) l q σ s = none ∨
            lS (sh L Q) (fun s => !sd L s) l q σ s = some (sS (sh L Q) (fun s => !sd L s) σ s)) ∧
          used c₂ s = if deg Q s = 1 ∧ lS (sh L Q) (fun s => !sd L s) l q σ s ≠ none then 0 else 1) := by
      intro s hs
      by_cases hL : s ∈ sites L <;> by_cases hQ : s ∈ sites Q
      · have hsh : s ∈ sh L Q := mem_inter.2 ⟨hL, hQ⟩
        obtain ⟨d1, d2⟩ := deg_sh h hsh
        obtain ⟨⟨-, g2⟩, -, g4⟩ := sd_spec h hsh
        have f1 : usedEnd c₁ s (sd L s) = used c₁ s := one_end c₁ g2
        have f2 : usedEnd c₁ s (!sd L s) = 0 := usedEnd_off c₁ g2
        have f3 : usedEnd c₂ s (!sd L s) = used c₂ s := one_end c₂ (by rwa [Bool.not_not])
        have f4 : usedEnd c₂ s (sd L s) = 0 := usedEnd_off c₂ g4
        rw [deg_union h, d1, d2, if_pos hsh, bool2 (sd L s), usedEnd_join, usedEnd_join]
        simp only [f1, f2, f3, f4, lS, sS, if_pos hsh, hL, hQ, add_zero, zero_add]
        cases q s (sd L s) <;> cases q s (!sd L s) <;> simp
      · have n : s ∉ sh L Q := fun q => hQ (mem_inter.1 q).2
        rw [deg_union h, deg_off hQ, if_neg n, used_join, used_off c₂ hQ]
        simp only [lS, sS, if_neg n, hL, hQ, add_zero, true_implies, false_implies, and_true]
      · have n : s ∉ sh L Q := fun q => hL (mem_inter.1 q).1
        rw [deg_union h, deg_off hL, if_neg n, used_join, used_off c₁ hL]
        simp only [lS, sS, if_neg n, hL, hQ, zero_add, true_implies, false_implies, true_and]
      · rw [sites_union] at hs
        exact ((mem_union.1 hs).elim hL hQ).elim
    constructor
    · intro H
      exact ⟨fun s hs => ((per s (by rw [sites_union]; exact mem_union_left _ hs)).1 (H s (by rw [sites_union]; exact mem_union_left _ hs))).1 hs,
        fun s hs => ((per s (by rw [sites_union]; exact mem_union_right _ hs)).1 (H s (by rw [sites_union]; exact mem_union_right _ hs))).2 hs⟩
    · rintro ⟨H1, H2⟩ s hs
      exact (per s hs).2 ⟨H1 s, H2 s⟩
  rw [am2]
  by_cases k : Ok (L ∪ Q) l (fun s => σ s true) ∧ CoversM (sh L Q) (joinE h (c₁, c₂)) l q
  · rw [if_pos k, if_pos (key.1 k).1, if_pos (key.1 k).2]
  · rw [if_neg k]
    by_cases k1 : Ok L (lS (sh L Q) (sd L) l q σ) (sS (sh L Q) (sd L) σ) ∧ Covers c₁ (lS (sh L Q) (sd L) l q σ)
    · rw [if_neg fun k2 => k (key.2 ⟨k1, k2⟩), mul_zero]
    · rw [if_neg k1, zero_mul]
#print axioms VM_prod
end KagomeGap.Kagome
