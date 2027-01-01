import KagomeGap.WinSite

/-! **`form` of the certificate as a product over the steps**. `Mt X T rev`: the triangles of the list `X` go to the triangles of `T`,
sides to sides, all in the same sense (`rev = false`: moved and turned) or all in the opposite sense (`rev = true`: mirror image as well). -/

namespace KagomeGap.Kagome
open Finset KagomeFront ComplexConjugate

structure Mt (X : List Win.Tri) (T : Finset Tri) (rev : Bool) where
  g : Fin X.length ≃ ↥T
  π : Fin X.length → Equiv.Perm (Fin 3)
  sen : ∀ i, Sense rev (π i)
  G : Win.Step → Site
  side : ∀ i k, G (KagomeFront.side X (i, k)) = (g i).1.side (π i k)
  inj : ∀ h h', G (KagomeFront.side X h) = G (KagomeFront.side X h') → KagomeFront.side X h = KagomeFront.side X h'

namespace Mt
variable {X : List Win.Tri} {T : Finset Tri} {rev : Bool} (m : Mt X T rev)

def φ : Fin X.length × Fin 3 ≃ ↥T × Fin 3 where
  toFun h := (m.g h.1, m.π h.1 h.2)
  invFun p := (m.g.symm p.1, (m.π (m.g.symm p.1)).symm p.2)
  left_inv h := by obtain ⟨i, k⟩ := h; simp
  right_inv p := by obtain ⟨t, k⟩ := p; simp

/-- an assignment on the triangles of `T`, read on the list -/
def pl (a : ↥T → Fin 3 → Fin 3) (h : Fin X.length × Fin 3) : Fin 3 := a (m.g h.1) (m.π h.1 h.2)
def E : (↥T → Fin 3 → Fin 3) ≃ (Fin X.length × Fin 3 → Fin 3) := (Equiv.curry ↥T (Fin 3) (Fin 3)).symm.trans (Equiv.arrowCongr m.φ.symm (Equiv.refl _))
theorem E_pl (a : ↥T → Fin 3 → Fin 3) : m.E a = m.pl a := rfl

/-- the end of the list at the step `s` -/
def e (s : Site) (b : Bool) (h : nb s b ∈ T) : Fin X.length × Fin 3 := m.φ.symm (⟨nb s b, h⟩, ix s b)

theorem G_e (s : Site) (b : Bool) (h : nb s b ∈ T) : m.G (KagomeFront.side X (m.e s b h)) = s := by
  have := m.side (m.e s b h).1 (m.e s b h).2
  rw [this]
  have k : m.φ (m.e s b h) = (⟨nb s b, h⟩, ix s b) := m.φ.apply_symm_apply _
  have k1 : m.g (m.e s b h).1 = ⟨nb s b, h⟩ := congrArg Prod.fst k
  have k2 : m.π (m.e s b h).1 (m.e s b h).2 = ix s b := congrArg Prod.snd k
  rw [k1, k2]; exact nb_side s b

theorem pl_e (a : ↥T → Fin 3 → Fin 3) (s : Site) (b : Bool) (h : nb s b ∈ T) : m.pl a (m.e s b h) = en a s b := by
  have k : m.φ (m.e s b h) = (⟨nb s b, h⟩, ix s b) := m.φ.apply_symm_apply _
  have k1 : m.g (m.e s b h).1 = ⟨nb s b, h⟩ := congrArg Prod.fst k
  have k2 : m.π (m.e s b h).1 (m.e s b h).2 = ix s b := congrArg Prod.snd k
  unfold pl en; rw [k1, k2, dif_pos h]

theorem end_of (h : Fin X.length × Fin 3) {s : Site} (q : m.G (KagomeFront.side X h) = s) : ∃ b hb, h = m.e s b hb := by
  have q' := (m.side h.1 h.2).symm.trans q
  obtain ⟨e1, e2⟩ := (side_iff _ _ _).1 q'
  refine ⟨(m.g h.1).1.up, by rw [← e1]; exact (m.g h.1).2, ?_⟩
  refine (Equiv.eq_symm_apply _).2 ?_
  exact Prod.ext (Subtype.ext e1) e2

theorem mem_s (h : Fin X.length × Fin 3) : m.G (KagomeFront.side X h) ∈ sites T := by
  obtain ⟨b, hb, e⟩ := m.end_of h rfl
  exact mem_sites'.2 (by cases b; exacts [Or.inr hb, Or.inl hb])

open Classical in
/-- the factor of one end in `form` -/
noncomputable def W (C C' : List Win.Step) (x y : {h // Leg X C h} → Fin 3) (a b : Fin X.length × Fin 3 → Fin 3) (h : Fin X.length × Fin 3) : ℝ :=
  if l : Leg X C h then gee (a h) (x ⟨h, l⟩) (b h) (y ⟨h, l⟩) else if KagomeFront.side X h ∈ C' then om (a h) (b h) else 1

open Classical in
/-- the factor of the two ends of an open step -/
noncomputable def Pf (C' : List Win.Step) (a b : ↥T → Fin 3 → Fin 3) (s : Site) : ℝ :=
  if h : nb s true ∈ T ∧ nb s false ∈ T then (if KagomeFront.side X (m.e s true h.1) ∉ C' then gee (en a s true) (en a s false) (en b s true) (en b s false) else 1) else 1

theorem gee_swap (a b a' b' : Fin 3) : gee a b a' b' = gee b a b' a' := by
  have g : ∀ s a b, gs s a b = gs s b a := fun s a b => by unfold gs; exact if_congr (by tauto) rfl rfl
  unfold gee; rw [g 1 a b, g 1 a' b', g 2 a b, g 2 a' b']

open Classical in
theorem pairs_prod (C' : List Win.Step) (a b : ↥T → Fin 3 → Fin 3) :
    (∏ q : (Fin X.length × Fin 3) × (Fin X.length × Fin 3), if q.1.1 < q.2.1 ∧ KagomeFront.side X q.1 = KagomeFront.side X q.2 ∧ KagomeFront.side X q.1 ∉ C' then gee (m.pl a q.1) (m.pl a q.2) (m.pl b q.1) (m.pl b q.2) else 1) =
      ∏ s : ↥(sites T), m.Pf C' a b s := by
  have two : ∀ q : (Fin X.length × Fin 3) × (Fin X.length × Fin 3), q.1.1 < q.2.1 → KagomeFront.side X q.1 = KagomeFront.side X q.2 →
      ∃ (h1 : nb (m.G (KagomeFront.side X q.1)) true ∈ T) (h0 : nb (m.G (KagomeFront.side X q.1)) false ∈ T), q = (m.e _ true h1, m.e _ false h0) ∨ q = (m.e _ false h0, m.e _ true h1) := by
    rintro ⟨u, v⟩ lt eq
    dsimp only at lt eq ⊢
    obtain ⟨b, hb, e1⟩ := m.end_of u rfl
    obtain ⟨b', hb', e2⟩ := m.end_of v (s := m.G (KagomeFront.side X u)) (by rw [eq])
    have ne : b ≠ b' := by
      rintro rfl
      exact lt.ne (congrArg Prod.fst (e1.trans e2.symm))
    cases b <;> cases b'
    · exact absurd rfl ne
    · exact ⟨hb', hb, Or.inr (Prod.ext e1 e2)⟩
    · exact ⟨hb, hb', Or.inl (Prod.ext e1 e2)⟩
    · exact absurd rfl ne
  refine prod_bij_ne_one (fun q _ _ => (⟨m.G (KagomeFront.side X q.1), m.mem_s q.1⟩ : ↥(sites T))) (fun _ _ _ => mem_univ _) ?_ ?_ ?_
  · intro q _ hq q' _ hq' ee
    have c := (ite_ne_right_iff.1 hq).1
    have c' := (ite_ne_right_iff.1 hq').1
    have es : m.G (KagomeFront.side X q.1) = m.G (KagomeFront.side X q'.1) := congrArg Subtype.val ee
    obtain ⟨h1, h0, o⟩ := two q c.1 c.2.1
    obtain ⟨h1', h0', o'⟩ := two q' c'.1 c'.2.1
    have t1 : ∀ s s' (e : s = s') (b : Bool) (h : nb s b ∈ T) (h' : nb s' b ∈ T), m.e s b h = m.e s' b h' := by rintro s _ rfl b h h'; rfl
    have a1 := t1 _ _ es true h1 h1'
    have a0 := t1 _ _ es false h0 h0'
    rcases o with o | o <;> rcases o' with o' | o'
    · rw [o, o', a1, a0]
    · exfalso
      have l1 := c.1; have l2 := c'.1
      rw [o] at l1; rw [o'] at l2; dsimp only at l1 l2; rw [a1, a0] at l1
      exact lt_asymm l1 l2
    · exfalso
      have l1 := c.1; have l2 := c'.1
      rw [o] at l1; rw [o'] at l2; dsimp only at l1 l2; rw [a1, a0] at l1
      exact lt_asymm l1 l2
    · rw [o, o', a1, a0]
  · rintro ⟨s, hs⟩ _ hg
    unfold Pf at hg
    by_cases h : nb s true ∈ T ∧ nb s false ∈ T
    · rw [dif_pos h] at hg
      obtain ⟨nc, hg⟩ := ite_ne_right_iff.1 hg
      have g1 := m.G_e s true h.1
      have g0 := m.G_e s false h.2
      have se : KagomeFront.side X (m.e s true h.1) = KagomeFront.side X (m.e s false h.2) := m.inj _ _ (g1.trans g0.symm)
      have ne : (m.e s true h.1).1 ≠ (m.e s false h.2).1 := fun q => by
        have k1 : m.g (m.e s true h.1).1 = ⟨nb s true, h.1⟩ := congrArg Prod.fst (m.φ.apply_symm_apply (⟨nb s true, h.1⟩, ix s true))
        have k0 : m.g (m.e s false h.2).1 = ⟨nb s false, h.2⟩ := congrArg Prod.fst (m.φ.apply_symm_apply (⟨nb s false, h.2⟩, ix s false))
        rw [q] at k1
        have := congrArg (fun t : ↥T => t.1.up) (k1.symm.trans k0)
        dsimp only at this; rw [nb_up, nb_up] at this; cases this
      rcases lt_or_gt_of_ne ne with l | l
      · refine ⟨(m.e s true h.1, m.e s false h.2), mem_univ _, ?_, Subtype.ext g1⟩
        rw [if_pos ⟨l, se, nc⟩, m.pl_e, m.pl_e, m.pl_e, m.pl_e]; exact hg
      · refine ⟨(m.e s false h.2, m.e s true h.1), mem_univ _, ?_, Subtype.ext g0⟩
        rw [if_pos ⟨l, se.symm, by rw [← se]; exact nc⟩, m.pl_e, m.pl_e, m.pl_e, m.pl_e, gee_swap]; exact hg
    · rw [dif_neg h] at hg; exact absurd rfl hg
  · intro q _ hq
    have c := (ite_ne_right_iff.1 hq).1
    obtain ⟨h1, h0, o⟩ := two q c.1 c.2.1
    rw [if_pos c]; dsimp only; unfold Pf
    have g1 := m.G_e _ true h1
    rw [dif_pos ⟨h1, h0⟩, if_pos (by rw [m.inj _ _ g1]; exact c.2.2)]
    have p : ∀ a : ↥T → Fin 3 → Fin 3, (q.1 = m.e _ true h1 → m.pl a q.1 = en a (m.G (KagomeFront.side X q.1)) true) ∧ (q.1 = m.e _ false h0 → m.pl a q.1 = en a (m.G (KagomeFront.side X q.1)) false) ∧
        (q.2 = m.e _ true h1 → m.pl a q.2 = en a (m.G (KagomeFront.side X q.1)) true) ∧ (q.2 = m.e _ false h0 → m.pl a q.2 = en a (m.G (KagomeFront.side X q.1)) false) := fun a =>
      ⟨fun k => (congrArg (m.pl a) k).trans (m.pl_e a _ _ _), fun k => (congrArg (m.pl a) k).trans (m.pl_e a _ _ _), fun k => (congrArg (m.pl a) k).trans (m.pl_e a _ _ _), fun k => (congrArg (m.pl a) k).trans (m.pl_e a _ _ _)⟩
    rcases o with o | o
    · rw [(p a).1 (congrArg Prod.fst o), (p b).1 (congrArg Prod.fst o), (p a).2.2.2 (congrArg Prod.snd o), (p b).2.2.2 (congrArg Prod.snd o)]
    · rw [(p a).2.1 (congrArg Prod.fst o), (p b).2.1 (congrArg Prod.fst o), (p a).2.2.1 (congrArg Prod.snd o), (p b).2.2.1 (congrArg Prod.snd o), gee_swap]

open Classical in
/-- **`form` is a sum over the values of the ends of a product over the steps** -/
theorem form_sites {γ : ℂ} (hγ : γ * γ = (((if rev = true then -1 else 1) * (1 / √2) : ℝ) : ℂ)) (C C' : List Win.Step) (x y : {h // Leg X C h} → Fin 3) :
    (form X C C' x y : ℂ) = ∑ a : ↥T → Fin 3 → Fin 3, ∑ b : ↥T → Fin 3 → Fin 3, ((∏ t, tZ (a t) : ℤ) : ℂ) * ((∏ t, tZ (b t) : ℤ) : ℂ) * ∏ s : ↥(sites T),
      ((∏ β, gp γ (en a s β) * gp (conj γ) (en b s β)) * (((∏ β, if h : nb s.1 β ∈ T then W C C' x y (m.pl a) (m.pl b) (m.e s β h) else 1 : ℝ) : ℂ) * (m.Pf C' a b s : ℂ))) := by
  have re : ∀ F : (Fin X.length × Fin 3 → Fin 3) → ℝ, ∑ a, F a = ∑ a : ↥T → Fin 3 → Fin 3, F (m.pl a) := fun F => (m.E.sum_comp F).symm
  have hγ' : conj γ * conj γ = (((if rev = true then -1 else 1) * (1 / √2) : ℝ) : ℂ) := by rw [← map_mul, hγ, Complex.conj_ofReal]
  unfold form
  rw [re, Complex.ofReal_sum]; refine sum_congr rfl fun a _ => ?_
  rw [re, Complex.ofReal_sum]; refine sum_congr rfl fun b _ => ?_
  have A : ((∏ i, tens (fun k => m.pl a (i, k)) * tens (fun k => m.pl b (i, k)) : ℝ) : ℂ) =
      ((∏ t, tZ (a t) : ℤ) : ℂ) * ((∏ t, tZ (b t) : ℤ) : ℂ) * ∏ s : ↥(sites T), ∏ β, gp γ (en a s β) * gp (conj γ) (en b s β) := by
    obtain ⟨f, hf⟩ : ∃ f : ↥T → ℂ, ∀ t, f t = (tZ (a t) : ℂ) * (tZ (b t) : ℂ) * ∏ k, gp γ (a t k) * gp (conj γ) (b t k) := ⟨_, fun _ => rfl⟩
    have e1 : ∀ i, ((tens (fun k => m.pl a (i, k)) * tens (fun k => m.pl b (i, k)) : ℝ) : ℂ) = f (m.g i) := fun i => by
      rw [Complex.ofReal_mul, hf]
      have u := tens_turn (m.sen i) hγ (a (m.g i))
      have v := tens_turn (m.sen i) hγ' (b (m.g i))
      rw [prod_mul_distrib]
      calc _ = ((tZ (a (m.g i)) : ℂ) * ∏ k, gp γ (a (m.g i) k)) * ((tZ (b (m.g i)) : ℂ) * ∏ k, gp (conj γ) (b (m.g i) k)) := congrArg₂ _ u v
        _ = _ := by ring
    rw [Complex.ofReal_prod, prod_congr rfl fun i _ => e1 i, Equiv.prod_comp m.g f, prod_congr rfl fun t _ => hf t, prod_mul_distrib, prod_mul_distrib, prod_ends fun t k => gp γ (a t k) * gp (conj γ) (b t k)]
    push_cast
    refine congrArg₂ _ rfl (prod_congr rfl fun s _ => prod_congr rfl fun β _ => ?_)
    by_cases h : nb s.1 β ∈ T
    · rw [dif_pos h]; unfold en; rw [dif_pos h, dif_pos h]
    · rw [dif_neg h]; unfold en; rw [dif_neg h, dif_neg h]; simp [gp]
  have B : ∏ h, W C C' x y (m.pl a) (m.pl b) h = ∏ s : ↥(sites T), ∏ β, if h : nb s.1 β ∈ T then W C C' x y (m.pl a) (m.pl b) (m.e s β h) else 1 := by
    rw [← m.φ.symm.prod_comp, Fintype.prod_prod_type, prod_ends fun t k => W C C' x y (m.pl a) (m.pl b) (m.φ.symm (t, k))]; rfl
  have P := m.pairs_prod C' a b
  have all : ∀ u v w u' v' w' : ℝ, u = u' → v = v' → w = w' → ((u * v * w : ℝ) : ℂ) = (u' : ℂ) * ((v' : ℂ) * (w' : ℂ)) := by rintro u v w _ _ _ rfl rfl rfl; push_cast; ring
  refine (all _ _ _ _ _ _ rfl B P).trans ?_
  rw [A, Complex.ofReal_prod, Complex.ofReal_prod, mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib]
end Mt
#print axioms Mt.pairs_prod
#print axioms Mt.form_sites
end KagomeGap.Kagome
