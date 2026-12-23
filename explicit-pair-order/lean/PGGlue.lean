import PGUnits

/-!
# The constraint "exactly one localised electron on each unit"

A block has `k` units; the localised electron of unit `x` has the two places `p x`, `p' x`.  `one1 f f' = 1 - (n_f + n_{f'} - 1)²` is the projection onto
`n_f + n_{f'} = 1`, `glue p p'` the product over the units.
-/

open GD Matrix Finset

noncomputable section

namespace PG

variable {A : Type} [Fintype A] [LinearOrder A]

/-- `1 - (n_f + n_{f'} - 1)²`. -/
def one1 (f f' : A) : Bil A := 1 - (EE f f + EE f' f' - 1) * (EE f f + EE f' f' - 1)

/-- One localised electron on every unit of the block. -/
def glue {k : ℕ} (p p' : Fin k → A) : Bil A := ((List.finRange k).map fun x => one1 (p x) (p' x)).prod

section
omit [Fintype A]

theorem ComP.one1 {Y : Bil A} {f f' : A} (h : ComP Y (EE f f + EE f' f')) : ComP Y (one1 f f') :=
  ComP.one.sub ((h.sub ComP.one).mul (h.sub ComP.one))

/-- `n_f + n_{f'}` commutes with `c_a* c_b` if `a`, `b` are both among `f, f'` or both not. -/
theorem ComP.pair_EE {f f' : A} (hf : f ≠ f') (a b : A) (h : (a = f ∨ a = f') ↔ (b = f ∨ b = f')) : ComP (EE f f + EE f' f') (EE a b) := fun 𝓡 _ _ c d hc => by
  rw [map_add, evB_EE, evB_EE, evB_EE]
  show (d f * c f + d f' * c f') * (d a * c b) = d a * c b * (d f * c f + d f' * c f')
  rw [add_mul, hc.n_E, hc.n_E, mul_add]
  have key : ((if f = a then d a * c b else 0) - if f = b then d a * c b else 0) + ((if f' = a then d a * c b else 0) - if f' = b then d a * c b else 0) = 0 := by
    by_cases h1 : f = a
    · have h2 : ¬ f' = a := fun h' => hf (h1.trans h'.symm)
      rcases h.1 (Or.inl h1.symm) with h3 | h3
      · have h4 : ¬ f' = b := fun h' => hf (h3.symm.trans h'.symm)
        rw [ite_eq_left h1, ite_eq_left h3.symm, ite_eq_right h2, ite_eq_right h4]; abel
      · have h4 : ¬ f = b := fun h' => hf (h'.trans h3)
        rw [ite_eq_left h1, ite_eq_right h4, ite_eq_right h2, ite_eq_left h3.symm]; abel
    · by_cases h2 : f' = a
      · rcases h.1 (Or.inr h2.symm) with h3 | h3
        · have h4 : ¬ f' = b := fun h' => hf (h3.symm.trans h'.symm)
          rw [ite_eq_right h1, ite_eq_left h3.symm, ite_eq_left h2, ite_eq_right h4]; abel
        · have h4 : ¬ f = b := fun h' => hf (h'.trans h3)
          rw [ite_eq_right h1, ite_eq_right h4, ite_eq_left h2, ite_eq_left h3.symm]; abel
      · have h3 : ¬ (b = f ∨ b = f') := fun h' => by
          rcases h.2 h' with h4 | h4
          · exact h1 h4.symm
          · exact h2 h4.symm
        push Not at h3
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (Ne.symm h3.1), ite_eq_right (Ne.symm h3.2)]; abel
  have k2 : ∀ X Y P Q : 𝓡, P + Q = 0 → X + P + (Y + Q) = X + Y := fun X Y P Q h => by
    rw [show X + P + (Y + Q) = X + Y + (P + Q) by abel, h, add_zero]
  exact k2 _ _ _ _ key

theorem one1_idem {𝓡 : Type} [Ring 𝓡] [Algebra ℝ 𝓡] {c d : A → 𝓡} (hc : CAR c d) (f f' : A) :
    evB c d (one1 f f') * evB c d (one1 f f') = evB c d (one1 f f') := by
  unfold one1
  simp only [map_sub, map_mul, map_add, map_one, evB_EE]
  have h1 := hc.n_idem f
  have h2 := hc.n_idem f'
  have h3 : d f' * c f' * (d f * c f) = d f * c f * (d f' * c f') := (hc.n_n f' f).eq
  generalize d f * c f = x at *
  generalize d f' * c f' = y at *
  have hP : 1 - (x + y - 1) * (x + y - 1) = x + y - (2 : ℝ) • (x * y) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, h1, h2, h3]; module
  rw [hP]
  have a1 : x * (x * y) = x * y := by rw [← mul_assoc, h1]
  have a2 : y * (x * y) = x * y := by rw [← mul_assoc, h3, mul_assoc, h2]
  have a3 : x * y * x = x * y := by rw [mul_assoc, h3, a1]
  have a4 : x * y * y = x * y := by rw [mul_assoc, h2]
  have a5 : x * y * (x * y) = x * y := by rw [← mul_assoc, a3, a4]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h1, h2, h3, a1, a2, a3, a4, a5]; module

theorem SymP.one1 (f f' : A) : SymP (one1 f f') := by
  have h1 : SymP (EE f f + EE f' f' - 1) := ((SymP.nn f).add (SymP.nn f')).sub SymP.one
  exact SymP.one.sub (h1.mul h1 fun 𝓡 _ _ c d _ => Commute.refl _)

theorem one1_comm (f f' g g' : A) : ComP (one1 f f') (one1 g g') :=
  ComP.one1 (((ComP.one1 ((ComP.nn g f).add (ComP.nn g f'))).symm).add ((ComP.one1 ((ComP.nn g' f).add (ComP.nn g' f'))).symm))

variable {k : ℕ} {p p' : Fin k → A}

theorem glue_symm_idem : SymP (glue p p') ∧ ∀ (𝓡 : Type) [Ring 𝓡] [Algebra ℝ 𝓡] (c d : A → 𝓡), CAR c d →
    evB c d (glue p p') * evB c d (glue p p') = evB c d (glue p p') := by
  unfold glue
  generalize List.finRange k = l
  induction l with
  | nil => exact ⟨SymP.one, fun 𝓡 _ _ c d _ => by simp⟩
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons]
    have hx : ComP (one1 (p x) (p' x)) (l.map fun x => one1 (p x) (p' x)).prod := ComP.listProd _ fun Y hY => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hY
      exact one1_comm _ _ _ _
    refine ⟨(SymP.one1 _ _).mul ih.1 hx, fun 𝓡 _ _ c d hc => ?_⟩
    have h1 := (hx 𝓡 c d hc).eq
    have h2 := ih.2 𝓡 c d hc
    have h3 := one1_idem hc (p x) (p' x)
    rw [map_mul]
    generalize evB c d (one1 (p x) (p' x)) = a at *
    generalize evB c d (l.map fun x => one1 (p x) (p' x)).prod = b at *
    rw [mul_assoc, ← mul_assoc b, ← h1, mul_assoc a b b, h2, ← mul_assoc, h3]

theorem ComP.glue {Y : Bil A} (h : ∀ x, ComP Y (EE (p x) (p x) + EE (p' x) (p' x))) : ComP Y (glue p p') :=
  ComP.listProd _ fun Z hZ => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hZ
    exact ComP.one1 (h x)

end

/-- **Blocks with the constraint.** -/
theorem Good.of_glue {σ : Type} {k : ℕ} {p p' : Fin k → A} {κ : Bil A} (h1 : SymP κ) (h2 : ComP NN κ)
    (h3 : ∀ x, ComP (EE (p x) (p x) + EE (p' x) (p' x)) κ) {ω : σ → A → ℝ} (hω : ∀ s x, ω s (p x) = 0 ∧ ω s (p' x) = 0) : Good κ (glue p p') ω where
  κ_symm := h1
  q_symm := glue_symm_idem.1
  κ_num 𝓡 _ _ c d hc := by rw [← evB_NN]; exact h2 𝓡 c d hc
  q_num 𝓡 _ _ c d hc := by
    rw [← evB_NN]; exact (ComP.glue fun x => (ComP.NN_EE _ _).add (ComP.NN_EE _ _)) 𝓡 c d hc
  q_idem := glue_symm_idem.2
  q_κ 𝓡 _ _ c d hc := (ComP.glue fun x => (h3 x).symm).symm 𝓡 c d hc
  q_orb 𝓡 _ _ c d hc s := by
    have key : ∀ T : 𝓡, (∀ x, Commute (evB c d (EE (p x) (p x) + EE (p' x) (p' x))) T) → Commute (evB c d (glue p p')) T := by
      intro T hT
      unfold glue
      rw [map_list_prod, List.map_map]
      refine Commute.list_prod_left _ _ fun y hy => ?_
      obtain ⟨x, _, rfl⟩ := List.mem_map.1 hy
      have h4 := hT x
      show Commute (evB c d (one1 (p x) (p' x))) T
      unfold one1
      rw [map_sub, map_mul, map_sub, map_one]
      exact (Commute.one_left _).sub_left ((h4.sub_left (Commute.one_left _)).mul_left (h4.sub_left (Commute.one_left _)))
    constructor
    · refine key _ fun x => ?_
      unfold orb
      refine Commute.sum_right _ _ _ fun a _ => ?_
      by_cases ha : ω s a = 0
      · rw [ha, zero_smul]; exact Commute.zero_right _
      · refine Commute.smul_right ?_ _
        have n1 : ¬ p x = a := fun h => ha (by rw [← h]; exact (hω s x).1)
        have n2 : ¬ p' x = a := fun h => ha (by rw [← h]; exact (hω s x).2)
        rw [map_add, evB_EE, evB_EE]
        show (d (p x) * c (p x) + d (p' x) * c (p' x)) * c a = c a * (d (p x) * c (p x) + d (p' x) * c (p' x))
        rw [add_mul, hc.n_c, hc.n_c, ite_eq_right n1, ite_eq_right n2, sub_zero, sub_zero, mul_add]
    · refine key _ fun x => ?_
      unfold orb
      refine Commute.sum_right _ _ _ fun a _ => ?_
      by_cases ha : ω s a = 0
      · rw [ha, zero_smul]; exact Commute.zero_right _
      · refine Commute.smul_right ?_ _
        have n1 : ¬ p x = a := fun h => ha (by rw [← h]; exact (hω s x).1)
        have n2 : ¬ p' x = a := fun h => ha (by rw [← h]; exact (hω s x).2)
        rw [map_add, evB_EE, evB_EE]
        show (d (p x) * c (p x) + d (p' x) * c (p' x)) * d a = d a * (d (p x) * c (p x) + d (p' x) * c (p' x))
        rw [add_mul, hc.n_d, hc.n_d, ite_eq_right n1, ite_eq_right n2, add_zero, add_zero, mul_add]

/-- The constraint is its own particle-hole image if the renaming only changes signs of the localised modes. -/
theorem selfDual_glue {k : ℕ} {p p' : Fin k → A} {π : A ≃ A} {ε : A → ℝ} (hε : ∀ a, ε a * ε a = 1) (h1 : ∀ x, π (p x) = p x) (h2 : ∀ x, π (p' x) = p' x) :
    SelfDual (sperm π ε) (fun _ => 1) (glue p p') := by
  refine SelfDual.listProd _ fun Y hY => ?_
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 hY
  refine SelfDual.one.sub ?_
  intro 𝓡 _ _ c d hc
  simp only [map_mul, map_sub, map_add, map_one, dual_n π ε hc hε, evB_EE, h1, h2]
  have : 1 - d (p x) * c (p x) + (1 - d (p' x) * c (p' x)) - 1 = -(d (p x) * c (p x) + d (p' x) * c (p' x) - 1) := by abel
  rw [this, neg_mul_neg]

/-! ## The constraint in the Fock space: it is a diagonal projection, not zero -/

section Fock
variable {d : ℕ} {n : Fin d → ℕ} [hn : ∀ μ, NeZero (n μ)] {k : ℕ} {p p' : Fin k → A}

theorem n_mulVec (B : Blk n) (a : A) (v : Finset (Blk n ×ₗ A) → ℝ) (ξ : Finset (Blk n ×ₗ A)) :
    ((cs B a * cc B a : FM n A) *ᵥ v) ξ = (if toLex (B, a) ∈ ξ then 1 else 0) * v ξ := by
  unfold cs cc; rw [dM_cM, mulVec_diagonal]

/-- The number `n_{B,p x} + n_{B,p' x}` in the basis state `ξ`. -/
def occ (p p' : Fin k → A) (ξ : Finset (Blk n ×ₗ A)) (B : Blk n) (x : Fin k) : ℝ :=
  (if toLex (B, p x) ∈ ξ then 1 else 0) + if toLex (B, p' x) ∈ ξ then 1 else 0

theorem one1_mulVec (B : Blk n) (x : Fin k) (v : Finset (Blk n ×ₗ A) → ℝ) (ξ : Finset (Blk n ×ₗ A)) :
    ((evB (cc B) (cs B) (one1 (p x) (p' x)) : FM n A) *ᵥ v) ξ = (1 - (occ p p' ξ B x - 1) * (occ p p' ξ B x - 1)) * v ξ := by
  unfold one1
  simp only [map_sub, map_mul, map_add, map_one, evB_EE]
  have h : ∀ v : Finset (Blk n ×ₗ A) → ℝ, ((cs B (p x) * cc B (p x) + cs B (p' x) * cc B (p' x) - 1 : FM n A) *ᵥ v) ξ = (occ p p' ξ B x - 1) * v ξ := fun v => by
    rw [sub_mulVec, add_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply, n_mulVec, n_mulVec]; unfold occ; ring
  rw [sub_mulVec, one_mulVec, Pi.sub_apply, ← mulVec_mulVec, h, h]; ring

/-- A state in which every unit has exactly one localised electron is fixed by the constraint. -/
theorem Clit_glue_fix {ξ : Finset (Blk n ×ₗ A)} (hξ : ∀ B x, occ p p' ξ B x = 1) :
    (Clit (glue p p') : FM n A) *ᵥ Pi.single ξ 1 = Pi.single ξ 1 := by
  have h1 : ∀ B x, (evB (cc B) (cs B) (one1 (p x) (p' x)) : FM n A) *ᵥ Pi.single ξ 1 = Pi.single ξ 1 := fun B x => by
    funext η
    rw [one1_mulVec]
    by_cases h : η = ξ
    · subst h; rw [hξ]; ring
    · rw [Pi.single_eq_of_ne h, mul_zero]
  have hl : ∀ {ι : Type} (l : List ι) (F : ι → FM n A) (v : Finset (Blk n ×ₗ A) → ℝ), (∀ i, F i *ᵥ v = v) → (l.map F).prod *ᵥ v = v := by
    intro ι l F v hF
    induction l with
    | nil => simp
    | cons i l ih => rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, ih, hF]
  unfold Clit
  refine hl _ _ _ fun B => ?_
  unfold glue
  rw [map_list_prod, List.map_map]
  exact hl _ _ _ fun x => h1 B x

theorem Clit_glue_ne (hp : ∀ x y, p x ≠ p' y) : (Clit (glue p p') : FM n A) ≠ 0 := by
  classical
  let ξ : Finset (Blk n ×ₗ A) := univ.filter fun y => ∃ x, (ofLex y).2 = p x
  have hξ : ∀ B x, occ p p' ξ B x = 1 := fun B x => by
    have h1 : toLex (B, p x) ∈ ξ := mem_filter.2 ⟨mem_univ _, x, rfl⟩
    have h2 : toLex (B, p' x) ∉ ξ := fun h => by
      obtain ⟨y, hy⟩ := (mem_filter.1 h).2
      exact hp y x hy.symm
    unfold occ; rw [ite_eq_left h1, ite_eq_right h2, add_zero]
  intro h0
  have h1 := Clit_glue_fix hξ
  rw [h0, zero_mulVec] at h1
  have h2 := congrFun h1 ξ
  rw [Pi.single_eq_same] at h2
  exact zero_ne_one h2

/-- **What the constraint says**: a vector fixed by it lives on basis states with exactly one localised electron on every unit. -/
theorem Clit_glue_support {v : Finset (Blk n ×ₗ A) → ℝ} (hv : (Clit (glue p p') : FM n A) *ᵥ v = v) {ξ : Finset (Blk n ×ₗ A)} (h : v ξ ≠ 0)
    (B : Blk n) (x : Fin k) : occ p p' ξ B x = 1 := by
  have hc : ∀ B' x', Commute (evB (cc B) (cs B) (one1 (p x) (p' x)) : FM n A) (evB (cc B') (cs B') (one1 (p x') (p' x'))) := fun B' x' => by
    by_cases hB : B = B'
    · subst hB; exact one1_comm _ _ _ _ _ _ _ (car_block B)
    · exact evB_commute_evB hB _ _
  have hfac : ∀ {ι : Type} (l : List ι) (F : ι → FM n A) (P : FM n A) (i : ι), i ∈ l → (∀ j, Commute P (F j)) → P * F i = F i →
      P * (l.map F).prod = (l.map F).prod := by
    intro ι l F P i hi hP hPi
    induction l with
    | nil => simp at hi
    | cons j l ih =>
      rw [List.map_cons, List.prod_cons]
      rcases List.mem_cons.1 hi with rfl | hi
      · rw [← mul_assoc, hPi]
      · rw [← mul_assoc, (hP j).eq, mul_assoc, ih hi]
  have h1 : (evB (cc B) (cs B) (one1 (p x) (p' x)) : FM n A) * Clit (glue p p') = Clit (glue p p') := by
    unfold Clit
    have hg : ∀ B', (evB (cc B') (cs B') (glue p p') : FM n A) = ((List.finRange k).map fun x' => evB (cc B') (cs B') (one1 (p x') (p' x'))).prod := fun B' => by
      unfold glue; rw [map_list_prod, List.map_map]; rfl
    refine hfac _ _ _ B (mem_toList.2 (mem_univ _)) (fun B' => ?_) ?_
    · rw [hg B']; exact Commute.list_prod_right _ _ fun y hy => by
        obtain ⟨x', _, rfl⟩ := List.mem_map.1 hy; exact hc B' x'
    · rw [hg B]; exact hfac _ _ _ x (List.mem_finRange x) (fun x' => hc B x') (one1_idem (car_block B) _ _)
  have h2 : (evB (cc B) (cs B) (one1 (p x) (p' x)) : FM n A) *ᵥ v = v := by
    nth_rewrite 1 [← hv]; rw [mulVec_mulVec, h1, hv]
  have h3 := congrFun h2 ξ
  rw [one1_mulVec] at h3
  have h4 : 1 - (occ p p' ξ B x - 1) * (occ p p' ξ B x - 1) = 1 := mul_right_cancel₀ h (by rw [h3, one_mul])
  have h5 : occ p p' ξ B x - 1 = 0 := mul_self_eq_zero.1 (by linarith)
  linarith

end Fock

end PG
