import KagomeGap.CutJ
import KagomeGap.CutProd

/-! **After all steps of `K'` are cut the two projections commute** (proof of Lemma 4.1, "the whole space is an orthogonal sum of products").
`L`, `Q` = `B_l`, `B_r`; `A`, `D` = the parts of `X`, `Y` outside `B`. Lemma 9.2 (positivity of `B_l`, `B_r` on all labels) is NOT used. -/

namespace KagomeGap.Kagome
open Finset

structure Pos (R L Q A D : Finset Tri) : Prop where
  hB : L ∪ Q ⊆ R
  hA : A ⊆ R
  hD : D ⊆ R
  dLQ : Disjoint L Q
  dA : Disjoint A (L ∪ Q)
  dD : Disjoint D (L ∪ Q)
  sA : ∀ s ∈ sites A, s ∉ sites Q
  sAD : ∀ s ∈ sites A, s ∉ sites D
  sD : ∀ s ∈ sites D, s ∉ sites L

/-- the side of a site -/
def sid (L Q D : Finset Tri) (s : Site) : Bool := decide (s ∈ sites L ∨ (s ∉ sites (L ∪ Q) ∧ s ∉ sites D))

theorem cnt_legs (R : Finset Tri) (l : Label) : cnt R l = (sites R \ legs R).card + ((legs R).filter fun s => l s = none).card := by
  rw [cnt, ← card_union_of_disjoint]
  · congr 1
    ext s
    simp only [mem_filter, mem_union, mem_sdiff, legs]
    by_cases h1 : s ∈ sites R <;> by_cases h2 : deg R s = 1 <;> by_cases h3 : l s = none <;> simp [h1, h2, h3]
  · rw [disjoint_left]
    exact fun s h1 h2 => (mem_sdiff.1 h1).2 (mem_filter.1 h2).1

section Comm
variable {R L Q A D : Finset Tri}

/-- number of legs of one side whose spin is used inside -/
def cn (p : Site → Bool) (ε : Bool) (i : Idx R (L ∪ Q)) : ℕ := ((legs (L ∪ Q)).filter fun s => p s = ε ∧ i.1.ext s = none).card

theorem cn_sum (p : Site → Bool) (i : Idx R (L ∪ Q)) :
    Even ((sites (L ∪ Q) \ legs (L ∪ Q)).card + (cn p true i + cn p false i)) := by
  have e : cn p true i + cn p false i = ((legs (L ∪ Q)).filter fun s => i.1.ext s = none).card := by
    rw [cn, cn, ← card_union_of_disjoint]
    · congr 1
      ext s
      simp only [mem_filter, mem_union]
      cases p s <;> simp
    · rw [disjoint_left]
      intro s h1 h2
      have a := (mem_filter.1 h1).2.1
      have b := (mem_filter.1 h2).2.1
      rw [a] at b; cases b
  rw [e, ← cnt_legs]; exact i.1.2

theorem cn_msk {p : Site → Bool} {ε : Bool} {i j : Idx R (L ∪ Q)} (h : msk R (L ∪ Q) p ε i = msk R (L ∪ Q) p ε j) : cn p ε i = cn p ε j := by
  unfold cn
  congr 1
  refine filter_congr fun s hs => and_congr_right fun q => ?_
  rw [ext_leg _ hs, ext_leg _ hs, (msk_eq.1 h).1 ⟨s, hs⟩ q]

abbrev KK (R B : Finset Tri) := (↥(sites B) × Bool → Bool) × (↥(sites B) × Bool → Fin 2) × (Out R B → Fin 2)

/-- the ends on the side of `L` -/
def pe (L Q : Finset Tri) (e : ↥(sites (L ∪ Q)) × Bool) : Bool := decide (e.1.1 ∈ sites L ∧ (e.1.1 ∈ sh L Q → e.2 = sd L e.1.1))
def mx (p : Site → Bool) (x y : KK R (L ∪ Q)) : KK R (L ∪ Q) :=
  (fun e => if pe L Q e then x.1 e else y.1 e, fun e => if pe L Q e then x.2.1 e else y.2.1 e, fun s => if p s.1.1 then x.2.2 s else y.2.2 s)
theorem mx_mx (p : Site → Bool) (x y : KK R (L ∪ Q)) : mx p (mx p x y) (mx p y x) = x := by
  refine Prod.ext (funext fun e => ?_) (Prod.ext (funext fun e => ?_) (funext fun s => ?_))
  · by_cases h : pe L Q e = true <;> simp [mx, h]
  · by_cases h : pe L Q e = true <;> simp [mx, h]
  · by_cases h : p s.1.1 = true <;> simp [mx, h]

/-- every pair of halves is counted, each whole `card` times -/
theorem sum_mx (p : Site → Bool) (f : KK R (L ∪ Q) → ℝ) :
    ∑ y : KK R (L ∪ Q), ∑ x : KK R (L ∪ Q), f (mx p x y) = Fintype.card (KK R (L ∪ Q)) * ∑ x, f x := by
  have inv : Function.Involutive fun z : KK R (L ∪ Q) × KK R (L ∪ Q) => (mx p z.1 z.2, mx p z.2 z.1) := fun z =>
    Prod.ext (mx_mx p _ _) (mx_mx p _ _)
  have a : ∑ z : KK R (L ∪ Q) × KK R (L ∪ Q), f (mx p z.1 z.2) = ∑ z : KK R (L ∪ Q) × KK R (L ∪ Q), f z.1 :=
    (Equiv.sum_comp inv.toPerm fun z : KK R (L ∪ Q) × KK R (L ∪ Q) => f z.1)
  rw [sum_comm, ← Fintype.sum_prod_type', a, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]

def TL (L Q : Finset Tri) (ε : Bool) (x : KK R (L ∪ Q)) : Prop :=
  ∀ s : ↥(sites (L ∪ Q)), decide (s.1 ∈ sites L) = ε → s.1 ∉ sh L Q → (∀ b, x.1 (s, b) = true) ∧ x.2.1 (s, true) = x.2.1 (s, false)
instance (ε : Bool) (x : KK R (L ∪ Q)) : Decidable (TL L Q ε x) := by unfold TL; infer_instance

theorem pe_off {s : ↥(sites (L ∪ Q))} (h : s.1 ∉ sh L Q) (b : Bool) : pe L Q (s, b) = decide (s.1 ∈ sites L) := by
  unfold pe; exact decide_eq_decide.2 ⟨fun q => q.1, fun q => ⟨q, fun q' => absurd q' h⟩⟩
theorem pe_on {s : ↥(sites (L ∪ Q))} (h : s.1 ∈ sh L Q) : pe L Q (s, sd L s.1) = true ∧ pe L Q (s, !sd L s.1) = false := by
  constructor
  · exact decide_eq_true ⟨(mem_inter.1 h).1, fun _ => rfl⟩
  · refine decide_eq_false fun q => ?_
    have := q.2 h
    cases h' : sd L s.1 <;> rw [h'] at this <;> cases this

theorem tied_mx (p : Site → Bool) (x y : KK R (L ∪ Q)) : Tied (sh L Q) (mx p x y).1 (mx p x y).2.1 ↔ TL L Q true x ∧ TL L Q false y := by
  constructor
  · intro H
    refine ⟨fun s e h => ?_, fun s e h => ?_⟩
    · have := H s h
      simpa [mx, pe_off h, e] using this
    · have := H s h
      simpa [mx, pe_off h, e] using this
  · rintro ⟨H1, H2⟩ s h
    cases e : decide (s.1 ∈ sites L)
    · simpa [mx, pe_off h, e] using H2 s e h
    · simpa [mx, pe_off h, e] using H1 s e h

noncomputable def wS (L Q : Finset Tri) (r : ℝ) (ε : Bool) (q : ↥(sites (L ∪ Q)) × Bool → Bool) : ℝ :=
  ∏ e, if pe L Q e = ε then (if q e then 1 else r) else 1
theorem wS_nonneg {r : ℝ} (hr : 0 ≤ r) (ε : Bool) (q : ↥(sites (L ∪ Q)) × Bool → Bool) : 0 ≤ wS L Q r ε q :=
  prod_nonneg fun e _ => by split_ifs <;> first | exact zero_le_one | exact hr
theorem wS_mx (r : ℝ) (p : Site → Bool) (x y : KK R (L ∪ Q)) : wgt r (mx p x y).1 = wS L Q r true x.1 * wS L Q r false y.1 := by
  rw [wgt, wS, wS, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  cases h : pe L Q e <;> simp [mx, h]

/-- the amplitude of one side (`ε = true`: `L`) -/
noncomputable def Fs (r : ℝ) (L Q T : Finset Tri) (p : Site → Bool) (ε : Bool) (η : Site → Bool) (k : KK R (L ∪ Q))
    (x : (↥(legs (L ∪ Q)) → Option (Fin 2)) × (Out R (L ∪ Q) → Fin 2)) : ℂ :=
  if (∀ s : Out R (L ∪ Q), p s.1.1 = ε → x.2 s = k.2.2 s) ∧ TL L Q ε k then
    (√(wS L Q r ε k.1) : ℂ) * (V T (lS (sh L Q) η (put (legs (L ∪ Q)) (fun _ => none) x.1) (eL true k.1) (eL 0 k.2.1))
      (sS (sh L Q) η (eL 0 k.2.1)) : ℂ) else 0

theorem p_leg {s : Site} (hs : s ∈ legs (L ∪ Q)) : sid L Q D s = decide (s ∈ sites L) := by
  unfold sid
  exact decide_eq_decide.2 ⟨fun q => q.elim id fun q => absurd (mem_filter.1 hs).1 q.1, Or.inl⟩

/-- **the product form of the summand** -/
theorem F_G (P : Pos R L Q A D) {r : ℝ} (hr : 0 ≤ r) (x y : KK R (L ∪ Q)) (i : Idx R (L ∪ Q)) :
    Fs r L Q L (sid L Q D) true (sd L) x (msk R (L ∪ Q) (sid L Q D) true i) *
      Fs r L Q Q (sid L Q D) false (fun s => !sd L s) y (msk R (L ∪ Q) (sid L Q D) false i) =
    if i.2 = (mx (sid L Q D) x y).2.2 ∧ Tied (sh L Q) (mx (sid L Q D) x y).1 (mx (sid L Q D) x y).2.1 then
      (√(wgt r (mx (sid L Q D) x y).1) : ℂ) *
        (VM (L ∪ Q) (sh L Q) i.1.ext (eL true (mx (sid L Q D) x y).1) (eL 0 (mx (sid L Q D) x y).2.1) : ℂ) else 0 := by
  obtain ⟨p, hp⟩ : ∃ p, p = sid L Q D := ⟨_, rfl⟩
  rw [← hp]
  have c : (i.2 = (mx p x y).2.2 ∧ Tied (sh L Q) (mx p x y).1 (mx p x y).2.1) ↔
      ((∀ s : Out R (L ∪ Q), p s.1.1 = true → (msk R (L ∪ Q) p true i).2 s = x.2.2 s) ∧ TL L Q true x) ∧
      ((∀ s : Out R (L ∪ Q), p s.1.1 = false → (msk R (L ∪ Q) p false i).2 s = y.2.2 s) ∧ TL L Q false y) := by
    rw [tied_mx]
    have e : i.2 = (mx p x y).2.2 ↔ (∀ s : Out R (L ∪ Q), p s.1.1 = true → (msk R (L ∪ Q) p true i).2 s = x.2.2 s) ∧
        ∀ s : Out R (L ∪ Q), p s.1.1 = false → (msk R (L ∪ Q) p false i).2 s = y.2.2 s := by
      rw [funext_iff, ← forall_and]
      refine forall_congr' fun s => ?_
      cases h : p s.1.1 <;> simp [msk, mx, h]
    rw [e]; tauto
  by_cases C : i.2 = (mx p x y).2.2 ∧ Tied (sh L Q) (mx p x y).1 (mx p x y).2.1
  · have C' := c.1 C
    have td : ∀ s ∈ sites (L ∪ Q), s ∉ sh L Q → eL (0 : Fin 2) (mx p x y).2.1 s true = eL 0 (mx p x y).2.1 s false := fun s hs hK => by
      rw [eL, eL, dif_pos hs, dif_pos hs]; exact (C.2 ⟨s, hs⟩ hK).2
    rw [if_pos C, Fs, Fs, if_pos C'.1, if_pos C'.2, VM_prod P.dLQ _ _ _ td, wS_mx, Real.sqrt_mul (wS_nonneg hr _ _)]
    have q1 : ∀ s ∈ sh L Q, eL true (mx p x y).1 s (sd L s) = eL true x.1 s (sd L s) ∧ eL (0 : Fin 2) (mx p x y).2.1 s (sd L s) = eL 0 x.2.1 s (sd L s) ∧
        eL true (mx p x y).1 s (!sd L s) = eL true y.1 s (!sd L s) ∧ eL (0 : Fin 2) (mx p x y).2.1 s (!sd L s) = eL 0 y.2.1 s (!sd L s) := fun s hs => by
      have hB : s ∈ sites (L ∪ Q) := by rw [sites_union]; exact mem_union_left _ (mem_inter.1 hs).1
      obtain ⟨a, b⟩ := pe_on (s := ⟨s, hB⟩) hs
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [eL, eL, dif_pos hB, dif_pos hB]; exact if_pos a
      · rw [eL, eL, dif_pos hB, dif_pos hB]; exact if_pos a
      · rw [eL, eL, dif_pos hB, dif_pos hB]; exact if_neg (by rw [b]; decide)
      · rw [eL, eL, dif_pos hB, dif_pos hB]; exact if_neg (by rw [b]; decide)
    have v1 : V L (lS (sh L Q) (sd L) i.1.ext (eL true (mx p x y).1) (eL 0 (mx p x y).2.1)) (sS (sh L Q) (sd L) (eL 0 (mx p x y).2.1)) =
        V L (lS (sh L Q) (sd L) (put (legs (L ∪ Q)) (fun _ => none) (msk R (L ∪ Q) p true i).1) (eL true x.1) (eL 0 x.2.1))
          (sS (sh L Q) (sd L) (eL 0 x.2.1)) := by
      refine (V_congr (fun s hs => ?_) _).trans (V_on _ fun s hs => ?_)
      · by_cases n : s ∈ sh L Q
        · simp only [lS, if_pos n, (q1 s n).1, (q1 s n).2.1]
        · have hB : s ∈ legs (L ∪ Q) := (legs_union P.dLQ s).2 ⟨n, Or.inl hs⟩
          have : p s = true := by rw [hp, p_leg hB]; exact decide_eq_true (mem_filter.1 hs).1
          simp only [lS, if_neg n]
          rw [put_in hB, ext_leg _ hB]; exact (if_pos this).symm
      · by_cases n : s ∈ sh L Q
        · simp only [sS, if_pos n, (q1 s n).2.1]
        · have hB : s ∈ sites (L ∪ Q) := by rw [sites_union]; exact mem_union_left _ hs
          simp only [sS, if_neg n]
          rw [eL, eL, dif_pos hB, dif_pos hB]
          exact if_pos ((pe_off (s := ⟨s, hB⟩) n true).trans (decide_eq_true hs))
    have v2 : V Q (lS (sh L Q) (fun s => !sd L s) i.1.ext (eL true (mx p x y).1) (eL 0 (mx p x y).2.1))
          (sS (sh L Q) (fun s => !sd L s) (eL 0 (mx p x y).2.1)) =
        V Q (lS (sh L Q) (fun s => !sd L s) (put (legs (L ∪ Q)) (fun _ => none) (msk R (L ∪ Q) p false i).1) (eL true y.1) (eL 0 y.2.1))
          (sS (sh L Q) (fun s => !sd L s) (eL 0 y.2.1)) := by
      refine (V_congr (fun s hs => ?_) _).trans (V_on _ fun s hs => ?_)
      · by_cases n : s ∈ sh L Q
        · simp only [lS, if_pos n, (q1 s n).2.2.1, (q1 s n).2.2.2]
        · have hB : s ∈ legs (L ∪ Q) := (legs_union P.dLQ s).2 ⟨n, Or.inr hs⟩
          have hL : s ∉ sites L := fun q => n (mem_inter.2 ⟨q, (mem_filter.1 hs).1⟩)
          have : p s = false := by rw [hp, p_leg hB]; exact decide_eq_false hL
          simp only [lS, if_neg n]
          rw [put_in hB, ext_leg _ hB]; exact (if_pos this).symm
      · by_cases n : s ∈ sh L Q
        · simp only [sS, if_pos n, (q1 s n).2.2.2]
        · have hB : s ∈ sites (L ∪ Q) := by rw [sites_union]; exact mem_union_right _ hs
          have hL : s ∉ sites L := fun q => n (mem_inter.2 ⟨q, hs⟩)
          simp only [sS, if_neg n]
          rw [eL, eL, dif_pos hB, dif_pos hB]
          exact if_neg (by rw [pe_off (s := ⟨s, hB⟩) n true, decide_eq_false hL]; decide)
    rw [v1, v2]; push_cast; ring
  · rw [if_neg C]
    by_cases C1 : (∀ s : Out R (L ∪ Q), p s.1.1 = true → (msk R (L ∪ Q) p true i).2 s = x.2.2 s) ∧ TL L Q true x
    · have C2 : ¬((∀ s : Out R (L ∪ Q), p s.1.1 = false → (msk R (L ∪ Q) p false i).2 s = y.2.2 s) ∧ TL L Q false y) := fun q => C (c.2 ⟨C1, q⟩)
      have : Fs r L Q Q p false (fun s => !sd L s) y (msk R (L ∪ Q) p false i) = 0 := if_neg C2
      rw [this, mul_zero]
    · have : Fs r L Q L p true (sd L) x (msk R (L ∪ Q) p true i) = 0 := if_neg C1
      rw [this, zero_mul]

/-- the index set splits -/
theorem split_line (P : Pos R L Q A D) (r : ℝ) : Split (fun i : Idx R (L ∪ Q) => decide (Even (cn (sid L Q D) true i)))
    (msk R (L ∪ Q) (sid L Q D) true) (msk R (L ∪ Q) (sid L Q D) false) (Fs (R := R) r L Q L (sid L Q D) true (sd L)) where
  ha i j h := by simp only [cn_msk h]
  hb i j h := by
    have a := cn_sum (sid L Q D) i
    have b := cn_sum (sid L Q D) j
    rw [cn_msk h] at a
    refine decide_eq_decide.2 ?_
    rw [Nat.even_iff] at a b
    rw [Nat.even_iff, Nat.even_iff]; omega
  inj i j h h' := by
    obtain ⟨a1, a2⟩ := msk_eq.1 h
    obtain ⟨b1, b2⟩ := msk_eq.1 h'
    refine Prod.ext (Subtype.ext (funext fun s => ?_)) (funext fun s => ?_)
    · cases q : sid L Q D s.1
      · exact b1 s q
      · exact a1 s q
    · cases q : sid L Q D s.1.1
      · exact b2 s q
      · exact a2 s q
  mix i j h := by
    obtain ⟨p, hp⟩ : ∃ p, p = sid L Q D := ⟨_, rfl⟩
    rw [← hp] at h ⊢
    obtain ⟨lb, hlb⟩ : ∃ lb : ↥(legs (L ∪ Q)) → Option (Fin 2), ∀ s, lb s = if p s.1 = true then i.1.1 s else j.1.1 s := ⟨_, fun _ => rfl⟩
    have e : ((legs (L ∪ Q)).filter fun s => put (legs (L ∪ Q)) (fun _ => none) lb s = none).card = cn p true i + cn p false j := by
      rw [cn, cn, ← card_union_of_disjoint]
      · congr 1
        ext s
        simp only [mem_filter, mem_union]
        by_cases hs : s ∈ legs (L ∪ Q)
        · rw [put_in hs, hlb, ext_leg _ hs, ext_leg _ hs]
          cases p s <;> simp [hs]
        · simp [hs]
      · rw [disjoint_left]
        intro s h1 h2
        have a := (mem_filter.1 h1).2.1
        have b := (mem_filter.1 h2).2.1
        rw [a] at b; cases b
    have g : Even (cnt (L ∪ Q) (put (legs (L ∪ Q)) (fun _ => none) lb)) := by
      rw [cnt_legs, e]
      have a := cn_sum p i
      have b := cn_sum p j
      have c := decide_eq_decide.1 h
      rw [Nat.even_iff] at a b
      rw [Nat.even_iff, Nat.even_iff] at c
      rw [Nat.even_iff]; omega
    refine ⟨(⟨lb, g⟩, fun s => if p s.1.1 = true then i.2 s else j.2 s), msk_eq.2 ⟨fun s q => ?_, fun s q => ?_⟩, msk_eq.2 ⟨fun s q => ?_, fun s q => ?_⟩⟩
    · exact (hlb s).trans (if_pos q)
    · exact if_pos q
    · exact (hlb s).trans (if_neg (by rw [q]; decide))
    · exact if_neg (by rw [q]; decide)
  block k i j hi hj := by
    obtain ⟨p, hp⟩ : ∃ p, p = sid L Q D := ⟨_, rfl⟩
    rw [← hp] at hi hj ⊢
    have g : ∀ i : Idx R (L ∪ Q), Fs r L Q L p true (sd L) k (msk R (L ∪ Q) p true i) ≠ 0 →
        Even ((sites L \ legs L).card + (cn p true i + ((sh L Q).filter fun s => eL true k.1 s (sd L s) = true).card)) := fun i hi => by
      have v : V L (lS (sh L Q) (sd L) (put (legs (L ∪ Q)) (fun _ => none) (msk R (L ∪ Q) p true i).1) (eL true k.1) (eL 0 k.2.1))
          (sS (sh L Q) (sd L) (eL 0 k.2.1)) ≠ 0 := fun z => hi (by
        rw [Fs, z, Int.cast_zero, mul_zero]; exact ite_self _)
      have g := not_imp_comm.1 (fun h => V_bad h _) v
      rw [Good, cnt_legs] at g
      have e : ((legs L).filter fun s => lS (sh L Q) (sd L) (put (legs (L ∪ Q)) (fun _ => none) (msk R (L ∪ Q) p true i).1) (eL true k.1) (eL 0 k.2.1) s
          = none).card = cn p true i + ((sh L Q).filter fun s => eL true k.1 s (sd L s) = true).card := by
        rw [cn, ← card_union_of_disjoint]
        · congr 1
          ext s
          simp only [mem_filter, mem_union]
          by_cases n : s ∈ sh L Q
          · have a : s ∈ legs L := mem_filter.2 ⟨(mem_inter.1 n).1, (deg_sh P.dLQ n).1⟩
            have b : s ∉ legs (L ∪ Q) := fun q => ((legs_union P.dLQ s).1 q).1 n
            simp only [lS, if_pos n, a, b, n, true_and, false_and, false_or]
            cases eL true k.1 s (sd L s) <;> simp
          · simp only [lS, if_neg n, n, false_and, or_false]
            constructor
            · rintro ⟨a, b⟩
              have hB : s ∈ legs (L ∪ Q) := (legs_union P.dLQ s).2 ⟨n, Or.inl a⟩
              have q : p s = true := by rw [hp, p_leg hB]; exact decide_eq_true (mem_filter.1 a).1
              rw [put_in hB] at b
              exact ⟨hB, q, by rw [ext_leg _ hB]; exact (if_pos q).symm.trans b⟩
            · rintro ⟨hB, q, b⟩
              have hL : s ∈ sites L := by rw [hp, p_leg hB] at q; exact of_decide_eq_true q
              have a : s ∈ legs L := ((legs_union P.dLQ s).1 hB).2.elim id fun a => absurd (mem_inter.2 ⟨hL, (mem_filter.1 a).1⟩) n
              refine ⟨a, ?_⟩
              rw [put_in hB]; rw [ext_leg _ hB] at b; exact (if_pos q).trans b
        · rw [disjoint_left]
          exact fun s h1 h2 => ((legs_union P.dLQ s).1 (mem_filter.1 h1).1).1 (mem_filter.1 h2).1
      rw [e] at g; exact g
    have a := g i hi
    have b := g j hj
    refine decide_eq_decide.2 ?_
    rw [Nat.even_iff] at a b
    rw [Nat.even_iff, Nat.even_iff]; omega

/-- the cut form of `v`, summed over the other spins, is the product form -/
theorem N_eq (P : Pos R L Q A D) {r : ℝ} (hr : 0 ≤ r) (v : Idx R (L ∪ Q) → ℂ) :
    Fintype.card (KK R (L ∪ Q)) * ∑ τ : Out R (L ∪ Q) → Fin 2, Z r (L ∪ Q) (sh L Q) (fun l => v (l, τ)) =
    ∑ y : KK R (L ∪ Q), ‖Ph (msk R (L ∪ Q) (sid L Q D) true) (msk R (L ∪ Q) (sid L Q D) false) (Fs (R := R) r L Q L (sid L Q D) true (sd L))
      (Fs (R := R) r L Q Q (sid L Q D) false fun s => !sd L s) y v‖ ^ 2 := by
  have e1 : ∑ τ : Out R (L ∪ Q) → Fin 2, Z r (L ∪ Q) (sh L Q) (fun l => v (l, τ)) = ∑ κ : KK R (L ∪ Q), if Tied (sh L Q) κ.1 κ.2.1 then
      wgt r κ.1 * ‖∑ l, v (l, κ.2.2) * (VM (L ∪ Q) (sh L Q) l.ext (eL true κ.1) (eL 0 κ.2.1) : ℂ)‖ ^ 2 else 0 := by
    unfold Z
    rw [sum_comm, Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_comm, Fintype.sum_prod_type]
  rw [e1, ← sum_mx (sid L Q D)]
  refine sum_congr rfl fun y _ => ?_
  rw [Ph_norm]
  refine sum_congr rfl fun x _ => ?_
  simp only [F_G P hr]
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = mx (sid L Q D) x y := ⟨_, rfl⟩
  rw [← hκ]
  by_cases T : Tied (sh L Q) κ.1 κ.2.1
  · have e2 : ∑ i : Idx R (L ∪ Q), v i * (if i.2 = κ.2.2 ∧ Tied (sh L Q) κ.1 κ.2.1 then (√(wgt r κ.1) : ℂ) *
        (VM (L ∪ Q) (sh L Q) i.1.ext (eL true κ.1) (eL 0 κ.2.1) : ℂ) else 0) =
        (√(wgt r κ.1) : ℂ) * ∑ l, v (l, κ.2.2) * (VM (L ∪ Q) (sh L Q) l.ext (eL true κ.1) (eL 0 κ.2.1) : ℂ) := by
      rw [Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [Finset.sum_eq_single κ.2.2, if_pos ⟨rfl, T⟩]
      · ring
      · exact fun τ _ hτ => by rw [if_neg fun q => hτ q.1, mul_zero]
      · exact fun q => absurd (mem_univ _) q
    rw [e2, if_pos T, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (wgt_nonneg hr _)]
  · rw [if_neg T, sum_eq_zero fun i _ => by rw [if_neg fun q => T q.2, mul_zero]]; simp

/-- **Commuting projections in the metric of the complete cut** -/
theorem comm_line (P : Pos R L Q A D) {r : ℝ} (hr : 0 ≤ r) {v u : Idx R (L ∪ Q) → ℂ}
    (hv : v ∈ Submodule.span ℂ (Set.range fun q : Label × (Site → Fin 2) => gen R (L ∪ Q) D q.1 q.2))
    (hu : u ∈ Submodule.span ℂ (Set.range fun q : Label × (Site → Fin 2) => gen R (L ∪ Q) A q.1 q.2)) :
    ∃ w ∈ Submodule.span ℂ (Set.range fun q : Label × (Site → Fin 2) => gen R (L ∪ Q) A q.1 q.2) ⊓
      Submodule.span ℂ (Set.range fun q : Label × (Site → Fin 2) => gen R (L ∪ Q) D q.1 q.2),
      ∑ τ : Out R (L ∪ Q) → Fin 2, Z r (L ∪ Q) (sh L Q) (fun l => (v - w) (l, τ)) ≤
      ∑ τ : Out R (L ∪ Q) → Fin 2, Z r (L ∪ Q) (sh L Q) (fun l => (v - u) (l, τ)) := by
  have pA : ∀ s ∈ sites A, sid L Q D s = true := fun s hs => decide_eq_true (by
    by_cases h : s ∈ sites (L ∪ Q)
    · rw [sites_union] at h
      exact Or.inl ((mem_union.1 h).resolve_right (P.sA s hs))
    · exact Or.inr ⟨h, P.sAD s hs⟩)
  have pD : ∀ s ∈ sites D, sid L Q D s = false := fun s hs => decide_eq_false fun q => q.elim (P.sD s hs) fun q => q.2 hs
  rw [span_gen P.hA P.dA pA] at hu ⊢
  rw [span_gen P.hD P.dD pD] at hv ⊢
  obtain ⟨w, hw, h⟩ := prod_comm _ _ (split_line P r) (G := Fs (R := R) r L Q Q (sid L Q D) false fun s => !sd L s) hv hu
  refine ⟨w, hw, ?_⟩
  rw [← N_eq P hr, ← N_eq P hr] at h
  exact le_of_mul_le_mul_left h (by exact_mod_cast Fintype.card_pos)
end Comm
#print axioms comm_line
end KagomeGap.Kagome
