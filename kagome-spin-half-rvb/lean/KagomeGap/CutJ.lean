import KagomeGap.CutSplit
import KagomeGap.KerBox
import KagomeGap.ProdComm

/-! **The maps of Lemma 4.1.** `Jm = V_B ⊗ 1` on (labels of `B` of the right parity) × (spins outside `B`); `gen A`: the vectors that `Jm` carries to the
ground states of `A ∪ B`; `span_gen`: they have the product form (subspace) ⊗ (all). -/

namespace KagomeGap.Kagome
open Finset

abbrev Out (R B : Finset Tri) := {s : ↥(sites R) // s.1 ∉ sites B}
abbrev Idx (R B : Finset Tri) := Lab B × (Out R B → Fin 2)
/-- the spins outside `B`, continued by 0 -/
def exO {R B : Finset Tri} (τ : Out R B → Fin 2) (s : Site) : Fin 2 := if h : s ∈ sites R ∧ s ∉ sites B then τ ⟨⟨s, h.1⟩, h.2⟩ else 0

theorem exO_in {R B : Finset Tri} (τ : Out R B → Fin 2) {s : Site} (h1 : s ∈ sites R) (h2 : s ∉ sites B) : exO τ s = τ ⟨⟨s, h1⟩, h2⟩ := dif_pos ⟨h1, h2⟩
theorem ext_leg {R : Finset Tri} (l : Lab R) {s : Site} (h : s ∈ legs R) : l.ext s = l.1 ⟨s, h⟩ := put_in h

noncomputable def Jm (R B : Finset Tri) : (Idx R B → ℂ) →ₗ[ℂ] Hilb R where
  toFun v := WithLp.toLp 2 fun ω => ∑ l : Lab B, v (l, fun s => ω s.1) * (V B l.ext (ext ω) : ℂ)
  map_add' v v' := by
    ext ω
    change ∑ l : Lab B, (v (l, fun s => ω s.1) + v' (l, fun s => ω s.1)) * (V B l.ext (ext ω) : ℂ) = ∑ l : Lab B, _ + ∑ l : Lab B, _
    rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => add_mul _ _ _
  map_smul' c v := by
    ext ω
    change ∑ l : Lab B, (c * v (l, fun s => ω s.1)) * (V B l.ext (ext ω) : ℂ) = c * ∑ l : Lab B, _
    rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_assoc _ _ _

def spE {R B : Finset Tri} (hB : B ⊆ R) : (↥(sites R) → Fin 2) ≃ (Out R B → Fin 2) × (↥(sites B) → Fin 2) where
  toFun ω := (fun s => ω s.1, fun s => ω ⟨s.1, sites_mono hB s.2⟩)
  invFun p s := if h : s.1 ∈ sites B then p.2 ⟨s.1, h⟩ else p.1 ⟨s, h⟩
  left_inv ω := by funext s; by_cases h : s.1 ∈ sites B <;> simp [h]
  right_inv p := by
    refine Prod.ext (funext fun s => ?_) (funext fun s => ?_)
    · exact dif_neg s.2
    · exact dif_pos s.2

/-- `‖(V_B ⊗ 1) v‖² = ∑ Z_∅ (v( · , τ))` -/
theorem Jm_norm {R B : Finset Tri} (hB : B ⊆ R) (r : ℝ) (v : Idx R B → ℂ) :
    ‖Jm R B v‖ ^ 2 = ∑ τ : Out R B → Fin 2, Z r B ∅ fun l => v (l, τ) := by
  simp only [Z_empty]
  rw [EuclideanSpace.norm_sq_eq, ← Fintype.sum_prod_type', ← (spE hB).sum_comp]
  refine sum_congr rfl fun ω _ => ?_
  congr 2
  refine sum_congr rfl fun l _ => ?_
  congr 2
  exact V_on _ fun s hs => by
    change ext ω s = ext (fun s : ↥(sites B) => ω ⟨s.1, sites_mono hB s.2⟩) s
    rw [ext, ext, dif_pos hs, dif_pos (sites_mono hB hs)]

theorem Jm_inj {R B : Finset Tri} (hB : B ⊆ R) (iB : Inj B) : Function.Injective (Jm R B) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h := Jm_norm hB 1 v
  rw [hv, norm_zero, zero_pow two_ne_zero] at h
  have z := (sum_eq_zero_iff_of_nonneg fun τ _ => Z_nonneg zero_le_one ∅ _).1 h.symm
  funext ⟨l, τ⟩
  by_contra n
  have : (fun l => v (l, τ)) ≠ 0 := fun q => n (congrFun q l)
  exact (Z_pos_empty (r := 1) iB this).ne' (z τ (mem_univ _))

/-- the labels and spins of `A` at a step to `B` with the label `l` -/
def labA (B : Finset Tri) (μ l : Label) : Label := fun s => if s ∈ sites B then (if l s = none then some 0 else none) else μ s
def cfA (B : Finset Tri) (l : Label) (τ : Site → Fin 2) : Site → Fin 2 := fun s => if s ∈ sites B then (l s).getD 0 else τ s

/-- the vector that `Jm` carries to `V_(A ∪ B)|μ>` times the configuration `τ` outside -/
def gen (R B A : Finset Tri) (μ : Label) (τ : Site → Fin 2) : Idx R B → ℂ := fun i =>
  if (∀ s ∈ legs B, s ∉ sites A → i.1.ext s = μ s) ∧ (∀ s ∈ sites R, s ∉ sites B → s ∉ sites A → exO i.2 s = τ s) then
    (V A (labA B μ i.1.ext) (cfA B i.1.ext (exO i.2)) : ℂ) else 0

theorem J_gen {R B A : Finset Tri} (hA : A ⊆ R) (h : Disjoint A B) (μ : Label) (τ : Site → Fin 2) :
    Jm R B (gen R B A μ τ) = vec R (A ∪ B) μ τ := by
  ext ω
  change ∑ l : Lab B, gen R B A μ τ (l, fun s => ω s.1) * (V B l.ext (ext ω) : ℂ) =
    if ∀ s ∈ sites R, s ∉ sites (A ∪ B) → ext ω s = τ s then (V (A ∪ B) μ (ext ω) : ℂ) else 0
  have o : ∀ s ∈ sites R, s ∉ sites B → exO (fun s : Out R B => ω s.1) s = ext ω s := fun s h1 h2 => by
    rw [exO_in _ h1 h2, ext, dif_pos h1]
  have shl : ∀ s ∈ sh A B, s ∈ legs B := fun s hs => mem_filter.2 ⟨(mem_inter.1 hs).2, (deg_sh h hs).2⟩
  by_cases C : ∀ s ∈ sites R, s ∉ sites (A ∪ B) → ext ω s = τ s
  swap
  · rw [if_neg C]
    refine sum_eq_zero fun l _ => ?_
    rw [gen, if_neg, zero_mul]
    refine fun q => C fun s h1 h2 => ?_
    rw [sites_union, mem_union, not_or] at h2
    rw [← o s h1 h2.2]; exact q.2 s h1 h2.2 h2.1
  rw [if_pos C, glue_V h, Int.cast_sum]
  have E : ∀ (m : ↥(sh A B) → Option (Fin 2)) (l : Lab B), (∀ s ∈ legs B, l.ext s = put (sh A B) μ m s) →
      ((V B (put (sh A B) μ m) (ext ω) * V A (put (sh A B) μ (flp m)) (putS (sh A B) (ext ω) m) : ℤ) : ℂ) =
      gen R B A μ τ (l, fun s => ω s.1) * (V B l.ext (ext ω) : ℂ) := by
    intro m l hl
    have a1 : V B l.ext (ext ω) = V B (put (sh A B) μ m) (ext ω) := V_congr hl _
    have c : (∀ s ∈ legs B, s ∉ sites A → l.ext s = μ s) ∧
        (∀ s ∈ sites R, s ∉ sites B → s ∉ sites A → exO (fun s : Out R B => ω s.1) s = τ s) := by
      refine ⟨fun s h1 h2 => ?_, fun s h1 h2 h3 => ?_⟩
      · rw [hl s h1, put_out (fun q : s ∈ sh A B => h2 (mem_inter.1 q).1)]
      · rw [o s h1 h2]; exact C s h1 (by rw [sites_union, mem_union, not_or]; exact ⟨h3, h2⟩)
    have a2 : V A (labA B μ l.ext) (cfA B l.ext (exO fun s : Out R B => ω s.1)) =
        V A (put (sh A B) μ (flp m)) (putS (sh A B) (ext ω) m) := by
      rw [V_congr (l' := put (sh A B) μ (flp m)) fun s hs => ?_]
      · refine V_on _ fun s hs => ?_
        by_cases hB : s ∈ sites B
        · have n : s ∈ sh A B := mem_inter.2 ⟨hs, hB⟩
          rw [cfA, if_pos hB, hl s (shl s n), put_in n, putS_in n]
        · have n : s ∉ sh A B := fun q => hB (mem_inter.1 q).2
          rw [cfA, if_neg hB, putS_out n, o s (sites_mono hA hs) hB]
      · by_cases hB : s ∈ sites B
        · have n : s ∈ sh A B := mem_inter.2 ⟨(mem_filter.1 hs).1, hB⟩
          rw [labA, if_pos hB, hl s (shl s n), put_in n, put_in n]; rfl
        · have n : s ∉ sh A B := fun q => hB (mem_inter.1 q).2
          rw [labA, if_neg hB, put_out n]
    change _ = (if _ then _ else _) * _
    rw [if_pos c]
    dsimp only
    rw [a1, a2]; push_cast; ring
  have gd : ∀ m : ↥(sh A B) → Option (Fin 2), ((V B (put (sh A B) μ m) (ext ω) * V A (put (sh A B) μ (flp m)) (putS (sh A B) (ext ω) m) : ℤ) : ℂ) ≠ 0 →
      Even (cnt B (put (legs B) (fun _ => none) fun s => put (sh A B) μ m s.1)) := fun m hm => by
    have g : Good B (put (sh A B) μ m) := by
      by_contra g
      rw [V_bad g, zero_mul, Int.cast_zero] at hm; exact hm rfl
    exact (good_congr fun s hs => by rw [put_in hs]).2 g
  symm
  refine Finset.sum_bij_ne_zero (fun m _ hm => (⟨fun s => put (sh A B) μ m s.1, gd m hm⟩ : Lab B)) (fun _ _ _ => mem_univ _) ?_ ?_ ?_
  · intro m₁ _ _ m₂ _ _ e
    funext ⟨s, hs⟩
    have := congrFun (congrArg Subtype.val e) ⟨s, shl s hs⟩
    simpa [put_in hs] using this
  · intro l _ hg
    have c : ∀ s ∈ legs B, s ∉ sites A → l.ext s = μ s := by
      by_contra c
      refine hg ?_
      rw [gen, if_neg fun q => c q.1, zero_mul]
    have hl : ∀ s ∈ legs B, l.ext s = put (sh A B) μ (fun s => l.ext s.1) s := fun s hs => by
      by_cases n : s ∈ sh A B
      · rw [put_in n]
      · rw [put_out n]; exact c s hs fun q => n (mem_inter.2 ⟨q, (mem_filter.1 hs).1⟩)
    refine ⟨fun s => l.ext s.1, mem_univ _, by rw [E _ l hl]; exact hg, Subtype.ext (funext fun s => ?_)⟩
    change put (sh A B) μ (fun s => l.ext s.1) s.1 = l.1 s
    rw [← hl s.1 s.2, ext_leg l s.2]
  · intro m _ hm
    exact E m _ fun s hs => by rw [ext_leg _ hs]

theorem map_gen {R B A : Finset Tri} (hA : A ⊆ R) (h : Disjoint A B) :
    (Submodule.span ℂ (Set.range fun p : Label × (Site → Fin 2) => gen R B A p.1 p.2)).map (Jm R B) = ground R (A ∪ B) := by
  rw [Submodule.map_span, ground, ← Set.range_comp]
  congr 2
  funext p
  exact J_gen hA h p.1 p.2

section Mask
variable {R B A : Finset Tri} {p : Site → Bool} {ε : Bool}

/-- the part of an index on one side -/
def msk (R B : Finset Tri) (p : Site → Bool) (ε : Bool) (i : Idx R B) : (↥(legs B) → Option (Fin 2)) × (Out R B → Fin 2) :=
  (fun s => if p s.1 = ε then i.1.1 s else none, fun s => if p s.1.1 = ε then i.2 s else 0)

/-- the factor of `gen` on the side of `A` -/
def fA (R B A : Finset Tri) (p : Site → Bool) (ε : Bool) (μ : Label) (τ : Site → Fin 2) (x : (↥(legs B) → Option (Fin 2)) × (Out R B → Fin 2)) : ℂ :=
  if (∀ s : ↥(legs B), s.1 ∉ sites A → p s.1 = ε → x.1 s = μ s.1) ∧ (∀ s : Out R B, s.1.1 ∉ sites A → p s.1.1 = ε → x.2 s = τ s.1.1) then
    (V A (labA B μ (put (legs B) (fun _ => none) x.1)) (cfA B (put (legs B) (fun _ => none) x.1) (exO x.2)) : ℂ) else 0

def Cc (p : Site → Bool) (ε : Bool) (μ : Label) (τ : Site → Fin 2) (i : Idx R B) : Prop :=
  (∀ s : ↥(legs B), p s.1 = ε → i.1.1 s = μ s.1) ∧ ∀ s : Out R B, p s.1.1 = ε → i.2 s = τ s.1.1

theorem bne {b ε : Bool} : ¬b = ε ↔ b = !ε := by cases b <;> cases ε <;> decide

theorem gen_split (hAR : A ⊆ R) (h : Disjoint A B) (hA : ∀ s ∈ sites A, p s = ε) (μ : Label) (τ : Site → Fin 2) (i : Idx R B) :
    (Cc p (!ε) μ τ i → gen R B A μ τ i = fA R B A p ε μ τ (msk R B p ε i)) ∧ (¬Cc p (!ε) μ τ i → gen R B A μ τ i = 0) := by
  have nA : ∀ s, p s = !ε → s ∉ sites A := fun s q q' => by have := hA s q'; rw [q] at this; cases ε <;> cases this
  have v : V A (labA B μ (put (legs B) (fun _ => none) (msk R B p ε i).1)) (cfA B (put (legs B) (fun _ => none) (msk R B p ε i).1) (exO (msk R B p ε i).2)) =
      V A (labA B μ i.1.ext) (cfA B i.1.ext (exO i.2)) := by
    have e : ∀ s ∈ sites A, s ∈ sites B → put (legs B) (fun _ => none) (msk R B p ε i).1 s = i.1.ext s := fun s h1 h2 => by
      have hs : s ∈ legs B := mem_filter.2 ⟨h2, (deg_sh h (mem_inter.2 ⟨h1, h2⟩)).2⟩
      rw [put_in hs, ext_leg _ hs]; exact if_pos (hA s h1)
    rw [V_congr (l' := labA B μ i.1.ext) fun s hs => ?_]
    · refine V_on _ fun s hs => ?_
      by_cases n : s ∈ sites B
      · rw [cfA, cfA, if_pos n, if_pos n, e s hs n]
      · rw [cfA, cfA, if_neg n, if_neg n, exO_in _ (sites_mono hAR hs) n, exO_in _ (sites_mono hAR hs) n]; exact if_pos (hA s hs)
    · by_cases n : s ∈ sites B
      · rw [labA, labA, if_pos n, if_pos n, e s (mem_filter.1 hs).1 n]
      · rw [labA, labA, if_neg n, if_neg n]
  constructor
  · rintro ⟨c1, c2⟩
    rw [gen, fA, v]
    refine if_congr ⟨fun H => ⟨fun s h1 h2 => ?_, fun s h1 h2 => ?_⟩, fun H => ⟨fun s h1 h2 => ?_, fun s h1 h2 h3 => ?_⟩⟩ rfl rfl
    · have := H.1 s.1 s.2 h1; rw [ext_leg _ s.2] at this; exact (if_pos h2).trans this
    · have := H.2 s.1.1 s.1.2 s.2 h1; rw [exO_in _ s.1.2 s.2] at this; exact (if_pos h2).trans this
    · rw [ext_leg _ h1]
      by_cases q : p s = ε
      · exact (if_pos q).symm.trans (H.1 ⟨s, h1⟩ h2 q)
      · exact c1 ⟨s, h1⟩ (bne.1 q)
    · rw [exO_in _ h1 h2]
      by_cases q : p s = ε
      · exact (if_pos q).symm.trans (H.2 ⟨⟨s, h1⟩, h2⟩ h3 q)
      · exact c2 ⟨⟨s, h1⟩, h2⟩ (bne.1 q)
  · intro c
    rw [gen, if_neg]
    refine fun H => c ⟨fun s q => ?_, fun s q => ?_⟩
    · have := H.1 s.1 s.2 (nA _ q); rwa [ext_leg _ s.2] at this
    · have := H.2 s.1.1 s.1.2 s.2 (nA _ q); rwa [exO_in _ s.1.2 s.2] at this

theorem msk_eq {i j : Idx R B} : msk R B p ε i = msk R B p ε j ↔
    (∀ s : ↥(legs B), p s.1 = ε → i.1.1 s = j.1.1 s) ∧ ∀ s : Out R B, p s.1.1 = ε → i.2 s = j.2 s := by
  rw [msk, msk, Prod.mk.injEq, funext_iff, funext_iff]
  refine and_congr (forall_congr' fun s => ?_) (forall_congr' fun s => ?_)
  · by_cases q : p s.1 = ε <;> simp [q]
  · by_cases q : p s.1.1 = ε <;> simp [q]

/-- **(subspace) ⊗ (all)** -/
theorem span_gen (hAR : A ⊆ R) (h : Disjoint A B) (hA : ∀ s ∈ sites A, p s = ε) :
    Submodule.span ℂ (Set.range fun q : Label × (Site → Fin 2) => gen R B A q.1 q.2) =
      UL (msk R B p ε) (msk R B p !ε) (Set.range fun q : Label × (Site → Fin 2) => fA R B A p ε q.1 q.2) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨⟨μ, τ⟩, rfl⟩
    by_cases c : ∃ j : Idx R B, Cc p (!ε) μ τ j
    · obtain ⟨j, hj⟩ := c
      refine Submodule.subset_span ⟨j, _, ⟨(μ, τ), rfl⟩, funext fun i => ?_⟩
      have e : msk R B p (!ε) i = msk R B p (!ε) j ↔ Cc p (!ε) μ τ i := by
        rw [msk_eq]
        exact ⟨fun H => ⟨fun s q => (H.1 s q).trans (hj.1 s q), fun s q => (H.2 s q).trans (hj.2 s q)⟩,
          fun H => ⟨fun s q => (H.1 s q).trans (hj.1 s q).symm, fun s q => (H.2 s q).trans (hj.2 s q).symm⟩⟩
      by_cases q : Cc p (!ε) μ τ i
      · rw [if_pos (e.2 q)]; exact (gen_split hAR h hA μ τ i).1 q
      · rw [if_neg fun x => q (e.1 x)]; exact (gen_split hAR h hA μ τ i).2 q
    · have : gen R B A μ τ = 0 := funext fun i => (gen_split hAR h hA μ τ i).2 fun q => c ⟨i, q⟩
      change gen R B A μ τ ∈ _
      rw [this]; exact Submodule.zero_mem _
  · rintro _ ⟨j, _, ⟨⟨μ, τ⟩, rfl⟩, rfl⟩
    obtain ⟨μ', hμ⟩ : ∃ μ' : Label, ∀ s, μ' s = if p s = ε then μ s else j.1.ext s := ⟨_, fun _ => rfl⟩
    obtain ⟨τ', hτ⟩ : ∃ τ' : Site → Fin 2, ∀ s, τ' s = if p s = ε then τ s else exO j.2 s := ⟨_, fun _ => rfl⟩
    have ne : ∀ s, p s = !ε → ¬p s = ε := fun s q => bne.2 q
    refine Submodule.subset_span ⟨(μ', τ'), funext fun i => ?_⟩
    have e : msk R B p (!ε) i = msk R B p (!ε) j ↔ Cc p (!ε) μ' τ' i := by
      rw [msk_eq]
      refine and_congr (forall₂_congr fun s q => ?_) (forall₂_congr fun s q => ?_)
      · rw [hμ, if_neg (ne _ q), ext_leg _ s.2]
      · rw [hτ, if_neg (ne _ q), exO_in _ s.1.2 s.2]
    have f : fA R B A p ε μ' τ' (msk R B p ε i) = fA R B A p ε μ τ (msk R B p ε i) := by
      rw [fA, fA]
      refine if_congr (and_congr (forall₃_congr fun s _ q => by rw [hμ, if_pos q]) (forall₃_congr fun s _ q => by rw [hτ, if_pos q])) ?_ rfl
      congr 1
      refine V_congr (fun s hs => ?_) _
      rw [labA, labA, hμ, if_pos (hA s (mem_filter.1 hs).1)]
    change gen R B A μ' τ' i = if msk R B p (!ε) i = msk R B p (!ε) j then fA R B A p ε μ τ (msk R B p ε i) else 0
    by_cases q : Cc p (!ε) μ' τ' i
    · rw [if_pos (e.2 q), ← f]; exact (gen_split hAR h hA μ' τ' i).1 q
    · rw [if_neg fun x => q (e.1 x)]; exact (gen_split hAR h hA μ' τ' i).2 q
end Mask
#print axioms map_gen
#print axioms span_gen
#print axioms Jm_norm
end KagomeGap.Kagome
