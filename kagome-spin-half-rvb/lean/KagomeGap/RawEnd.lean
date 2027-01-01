import KagomeGap.RawStep
import KagomeGap.Small

/-! **After a loss**:  `T` is the lost window, `C` the rest, `v` any vector on the labels of `T` (one term of `sigma = ∑ v v^T`).
The functional `∑_k w_k |<v, y_k>|²` of `loc_raw` is, up to a constant that does not depend on the steps that are cut inside `C`, a form `Zr` of `C` that sees the end of `C` at the common open steps. -/

namespace KagomeGap.Kagome
open Finset

/-- independent coordinates: `u` sees the coordinates in `P`, `F` the others -/
theorem indep {E X Y : Type*} [Fintype E] [DecidableEq E] [Fintype X] [Fintype Y] (P : E → Prop) [DecidablePred P] (u F : (E → X) → (E → Y) → ℝ)
    (hu : ∀ c c' d d', (∀ e, P e → c e = d e ∧ c' e = d' e) → u c c' = u d d') (hF : ∀ c c' d d', (∀ e, ¬P e → c e = d e ∧ c' e = d' e) → F c c' = F d d') :
    (Fintype.card ((E → X) × (E → Y)) : ℝ) * ∑ c, ∑ c', u c c' * F c c' = (∑ c, ∑ c', u c c') * ∑ c, ∑ c', F c c' := by
  let mx : ((E → X) × (E → Y)) → ((E → X) × (E → Y)) → ((E → X) × (E → Y)) := fun k l => (fun e => if P e then k.1 e else l.1 e, fun e => if P e then k.2 e else l.2 e)
  let g : ((E → X) × (E → Y)) × ((E → X) × (E → Y)) → ((E → X) × (E → Y)) × ((E → X) × (E → Y)) := fun p => (mx p.1 p.2, mx p.2 p.1)
  have inv : Function.Involutive g := fun p => by
    refine Prod.ext (Prod.ext (funext fun e => ?_) (funext fun e => ?_)) (Prod.ext (funext fun e => ?_) (funext fun e => ?_)) <;> by_cases h : P e <;> simp [g, mx, h]
  have e1 : ∀ p, u (g p).1.1 (g p).1.2 * F (g p).1.1 (g p).1.2 = u p.1.1 p.1.2 * F p.2.1 p.2.2 := fun p => by
    rw [hu _ _ p.1.1 p.1.2 fun e h => ⟨if_pos h, if_pos h⟩, hF _ _ p.2.1 p.2.2 fun e h => ⟨if_neg h, if_neg h⟩]
  have e2 : ∑ p, u (g p).1.1 (g p).1.2 * F (g p).1.1 (g p).1.2 = ∑ p : ((E → X) × (E → Y)) × ((E → X) × (E → Y)), u p.1.1 p.1.2 * F p.1.1 p.1.2 :=
    Equiv.sum_comp inv.toPerm fun p => u p.1.1 p.1.2 * F p.1.1 p.1.2
  have s : ∀ G : (E → X) → (E → Y) → ℝ, ∑ c, ∑ c', G c c' = ∑ k : (E → X) × (E → Y), G k.1 k.2 := fun G => by rw [Fintype.sum_prod_type]
  rw [s fun c c' => u c c' * F c c', s u, s F, Fintype.sum_mul_sum]
  have c0 : ∀ G : ((E → X) × (E → Y)) → ℝ, (Fintype.card ((E → X) × (E → Y)) : ℝ) * ∑ k, G k = ∑ p : ((E → X) × (E → Y)) × ((E → X) × (E → Y)), G p.1 := fun G => by
    have b : ∑ p : ((E → X) × (E → Y)) × ((E → X) × (E → Y)), G p.1 = ∑ k : (E → X) × (E → Y), ∑ _l : (E → X) × (E → Y), G k := by rw [Fintype.sum_prod_type]
    rw [b, mul_sum]
    exact sum_congr rfl fun k _ => by rw [sum_const, card_univ, nsmul_eq_mul]
  calc _ = ∑ p : ((E → X) × (E → Y)) × ((E → X) × (E → Y)), u p.1.1 p.1.2 * F p.1.1 p.1.2 := c0 fun k => u k.1 k.2 * F k.1 k.2
    _ = ∑ p : ((E → X) × (E → Y)) × ((E → X) × (E → Y)), u p.1.1 p.1.2 * F p.2.1 p.2.2 := by rw [← e2]; exact sum_congr rfl fun p _ => e1 p
    _ = _ := by rw [Fintype.sum_prod_type]

section
variable {C T B : Finset Tri} {M M₀ M₁ N W W' S : Finset Site} {r : ℝ} {ι : Type*} [Fintype ι]

def rs (hC : C ⊆ B) {X : Type*} (c : Ends B → X) : Ends C → X := fun e => c (⟨e.1.1, sites_mono hC e.1.2⟩, e.2)
theorem res1 (hC : C ⊆ B) {X : Type*} [Fintype X] (d : X) : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ G : (Ends C → X) → ℝ, ∑ c : Ends B → X, G (rs hC c) = κ * ∑ a, G a := by
  refine ⟨(Fintype.card (Ends B → X) : ℝ) / Fintype.card (Ends C → X), by positivity, fun G => ?_⟩
  have A := avg d ∅ hC fun c : Ends B → X => G (rs hC c)
  have e : ∀ (c : Ends B → X) (a : Ends C → X), rs hC (ov d ∅ C B a c) = a := fun c a => funext fun e =>
    ov_in (e := (⟨e.1.1, sites_mono hC e.1.2⟩, e.2)) ⟨e.1.2, fun h => absurd h (notMem_empty _)⟩
  simp only [e] at A
  rw [sum_const, card_univ, nsmul_eq_mul] at A
  have p : (0 : ℝ) < Fintype.card (Ends C → X) := by
    haveI : Nonempty X := ⟨d⟩
    exact_mod_cast Fintype.card_pos
  rw [div_mul_eq_mul_div, eq_div_iff p.ne']; linarith

theorem leg_out {s : Site} {b : Bool} (hs : s ∈ sites C) (k : nb s b ∉ C) : s ∈ legs C := by
  have k' : nb s (!b) ∈ C := by rcases mem_sites'.1 hs with q | q <;> cases b <;> first | exact absurd q k | exact q
  exact leg_of k' (by rwa [Bool.not_not])
theorem in_sites {s : Site} {b : Bool} (k : nb s b ∈ C) : s ∈ sites C := mem_sites'.2 (by cases b; exacts [Or.inr k, Or.inl k])

/-- **an outer label is an own label**: `VM` with the label of the outside at the legs `S` = `VM` with own labels there -/
theorem VM_own {R : Finset Tri} (hS : ∀ s ∈ S, deg R s = 1 ∧ s ∉ M) (m : ↥S → Option (Fin 2)) (q : Site → Bool → Bool) (σ : Site → Bool → Fin 2) :
    VM R M (put S (fun _ => none) (flp m)) q (putE S σ m) = VM R (M ∪ S) (fun _ => none)
      (fun s b => if s ∈ S then decide (nb s b ∈ R) && (put S (fun _ => none) m s).isSome else q s b) (fun s b => if s ∈ S then (put S (fun _ => none) m s).getD 0 else σ s b) := by
  have eσ : putE S σ m = fun s b => if s ∈ S then (put S (fun _ => none) m s).getD 0 else σ s b := by
    funext s b
    change putS S (fun s => σ s b) m s = _
    by_cases h : s ∈ S
    · rw [putS_in h, if_pos h, put_in h]
    · rw [putS_out h, if_neg h]
  rw [eσ, VM_sum, VM_sum]
  refine sum_congr rfl fun c _ => if_congr ?_ rfl rfl
  refine (okM M c (put S (fun _ => none) (flp m)) q fun s b => if s ∈ S then (put S (fun _ => none) m s).getD 0 else σ s b).trans (Iff.trans ?_
    (okM (M ∪ S) c (fun _ => none) (fun s b => if s ∈ S then decide (nb s b ∈ R) && (put S (fun _ => none) m s).isSome else q s b) fun s b => if s ∈ S then (put S (fun _ => none) m s).getD 0 else σ s b).symm)
  refine forall₂_congr fun s hs => ?_
  beta_reduce
  by_cases h : s ∈ S
  · obtain ⟨d, n⟩ := hS s h
    have hη : ∃ η, nb s η ∈ R ∧ nb s (!η) ∉ R := by
      have d' := d
      rw [deg_eq] at d'
      by_cases a : nb s true ∈ R
      · by_cases b : nb s false ∈ R
        · rw [if_pos a, if_pos b] at d'; omega
        · exact ⟨true, a, b⟩
      · by_cases b : nb s false ∈ R
        · exact ⟨false, b, a⟩
        · rw [if_neg a, if_neg b] at d'; omega
    obtain ⟨η, h1, h2⟩ := hη
    have u1 := usedEnd_off c h2
    have u2 := one_end c h2
    rw [if_neg n, if_pos (mem_union_right _ h)]
    simp only [put_in h, if_pos h]
    rw [bool2 η, u1, u2]
    cases hm : m ⟨s, h⟩ <;> simp [flp, hm, d, h1, h2]
  · simp only [put_out h, h, mem_union, or_false, ite_false, if_false, ↓reduceIte]

/-- the end is a dummy for `C`: outside of `C`, or at a step with own labels -/
def pD (C : Finset Tri) (W' : Finset Site) (s : Site) (b : Bool) : Prop := ¬(nb s b ∈ C ∧ s ∉ W')
instance (C : Finset Tri) (W' : Finset Site) (s : Site) (b : Bool) : Decidable (pD C W' s b) := by unfold pD; infer_instance
noncomputable def Amp (C : Finset Tri) (M₁ W' : Finset Site) (o : ι → Label) (x : ι → ℂ) (a : Ends C → Bool) (a' : Ends C → Fin 2) : ℂ :=
  ∑ i, x i * (VM C M₁ (fun _ => none) (qT C (eL true (mq W' (o i) a))) (eL 0 (ms W' (o i) a')) : ℂ)
noncomputable def FC (r : ℝ) (C : Finset Tri) (M₁ W' : Finset Site) (o : ι → Label) (x : ι → ℂ) (a : Ends C → Bool) (a' : Ends C → Fin 2) : ℝ :=
  (if Tied M₁ a a' then 1 else 0) * (∏ e : Ends C, if pD C W' e.1.1 e.2 then 1 else if a e then 1 else r) * ‖Amp C M₁ W' o x a a'‖ ^ 2
noncomputable def uC (r : ℝ) (C : Finset Tri) (W' : Finset Site) (a : Ends C → Bool) : ℝ :=
  (if ∀ e : Ends C, nb e.1.1 e.2 ∉ C → e.1.1 ∉ W' → a e = false then 1 else 0) * ∏ e : Ends C, if pD C W' e.1.1 e.2 then (if a e then 1 else r) else 1

theorem Zr_uF (hO : ∀ s ∈ legs C, s ∈ M ∪ W') (o : ι → Label) (x : ι → ℂ) : Zr r C M W' o x = ∑ q, ∑ σ, uC r C W' q * FC r C (M ∪ W') W' o x q σ := by
  unfold Zr
  refine sum_congr rfl fun q _ => sum_congr rfl fun σ _ => ?_
  unfold FC
  by_cases t : Tied (M ∪ W') q σ
  · rw [if_pos t, if_pos t, one_mul]
    by_cases H : ∀ e : Ends C, nb e.1.1 e.2 ∉ C → e.1.1 ∉ W' → q e = false
    · have A : ∑ i, x i * (VM C (M ∪ W') (fun _ => none) (eL true (mq W' (o i) q)) (eL 0 (ms W' (o i) σ)) : ℂ) = Amp C (M ∪ W') W' o x q σ := by
        refine sum_congr rfl fun i _ => ?_
        have V : VM C (M ∪ W') (fun _ => none) (eL true (mq W' (o i) q)) (eL 0 (ms W' (o i) σ)) = VM C (M ∪ W') (fun _ => none) (qT C (eL true (mq W' (o i) q))) (eL 0 (ms W' (o i) σ)) := by
          refine VM_ext (fun _ _ => Iff.rfl) (fun s hs hM b => ?_) (fun _ _ _ _ => rfl) fun _ _ _ => rfl
          by_cases k : nb s b ∈ C
          · simp [qT, k]
          · have z : eL true (mq W' (o i) q) s b = false := by
              rw [eL_in true _ hs]
              by_cases w : s ∈ W'
              · simp [mq, w, k]
              · simp only [mq, if_neg w]; exact H (⟨s, hs⟩, b) k w
            simp [qT, z]
        rw [V]
      have P : wgt r q = (∏ e : Ends C, if pD C W' e.1.1 e.2 then (if q e then 1 else r) else 1) * ∏ e : Ends C, if pD C W' e.1.1 e.2 then 1 else if q e then 1 else r := by
        unfold wgt; rw [← prod_mul_distrib]
        refine prod_congr rfl fun e _ => ?_
        by_cases p : pD C W' e.1.1 e.2
        · rw [if_pos p, if_pos p, mul_one]
        · rw [if_neg p, if_neg p, one_mul]
      rw [A, P]; unfold uC; rw [if_pos H]; ring
    · have u0 : uC r C W' q = 0 := by unfold uC; rw [if_neg H, zero_mul]
      have z : ∀ i, VM C (M ∪ W') (fun _ => none) (eL true (mq W' (o i) q)) (eL 0 (ms W' (o i) σ)) = 0 := by
        push_neg at H
        obtain ⟨e, h1, h2, h3⟩ := H
        intro i
        refine VM_zero e.1.2 (hO _ (leg_out e.1.2 h1)) h1 ?_
        rw [eL_in true _ e.1.2]; simp only [mq, if_neg h2]; simpa using h3
      rw [u0, zero_mul, sum_eq_zero fun i _ => by rw [z i]; simp]; simp
  · rw [if_neg t, if_neg t]; simp

theorem FC_congr (hO : ∀ s ∈ legs C, s ∈ M₁) (hW' : W' ⊆ M₁) {o : ι → Label} {x : ι → ℂ} {a d : Ends C → Bool} {a' d' : Ends C → Fin 2}
    (H : ∀ e : Ends C, ¬pD C W' e.1.1 e.2 → a e = d e ∧ a' e = d' e) : FC r C M₁ W' o x a a' = FC r C M₁ W' o x d d' := by
  have H' : ∀ e : Ends C, nb e.1.1 e.2 ∈ C → e.1.1 ∉ W' → a e = d e ∧ a' e = d' e := fun e h1 h2 => H e (not_not.2 ⟨h1, h2⟩)
  have t : Tied M₁ a a' ↔ Tied M₁ d d' := by
    unfold Tied
    refine forall_congr' fun s => forall_congr' fun n => ?_
    have bi : ∀ b, nb s.1 b ∈ C := fun b => by
      by_contra k
      exact n (hO _ (leg_out s.2 k))
    have k1 : ∀ b, a (s, b) = d (s, b) := fun b => (H' (s, b) (bi b) fun q => n (hW' q)).1
    have k2 : ∀ b, a' (s, b) = d' (s, b) := fun b => (H' (s, b) (bi b) fun q => n (hW' q)).2
    simp only [k1, k2]
  have p : (∏ e : Ends C, if pD C W' e.1.1 e.2 then 1 else if a e then 1 else r) = ∏ e : Ends C, if pD C W' e.1.1 e.2 then 1 else if d e then 1 else r := prod_congr rfl fun e _ => by
    by_cases q : pD C W' e.1.1 e.2
    · rw [if_pos q, if_pos q]
    · rw [if_neg q, if_neg q, (H e q).1]
  have A : Amp C M₁ W' o x a a' = Amp C M₁ W' o x d d' := sum_congr rfl fun i _ => by
    have V : VM C M₁ (fun _ => none) (qT C (eL true (mq W' (o i) a))) (eL 0 (ms W' (o i) a')) = VM C M₁ (fun _ => none) (qT C (eL true (mq W' (o i) d))) (eL 0 (ms W' (o i) d')) := by
      refine VM_ext (fun _ _ => Iff.rfl) (fun s hs _ b => ?_) (fun s hs b k => ?_) fun _ _ n => absurd rfl n
      · by_cases k : nb s b ∈ C
        · unfold qT; rw [eL_in true _ hs, eL_in true _ hs]
          by_cases w : s ∈ W'
          · simp only [mq, if_pos w]
          · simp only [mq, if_neg w]; rw [(H' (⟨s, hs⟩, b) k w).1]
        · simp [qT, k]
      · rw [eL_in 0 _ hs, eL_in 0 _ hs]
        by_cases w : s ∈ W'
        · simp only [ms, if_pos w]
        · simp only [ms, if_neg w]; exact (H' (⟨s, hs⟩, b) k w).2
    rw [V]
  unfold FC; rw [if_congr t rfl rfl, p, A]

theorem uC_congr {a d : Ends C → Bool} (H : ∀ e : Ends C, pD C W' e.1.1 e.2 → a e = d e) : uC r C W' a = uC r C W' d := by
  unfold uC
  have c : (∀ e : Ends C, nb e.1.1 e.2 ∉ C → e.1.1 ∉ W' → a e = false) ↔ ∀ e : Ends C, nb e.1.1 e.2 ∉ C → e.1.1 ∉ W' → d e = false :=
    forall_congr' fun e => forall_congr' fun h1 => forall_congr' fun _ => by rw [H e fun q => h1 q.1]
  rw [if_congr c rfl rfl]
  congr 1
  refine prod_congr rfl fun e _ => ?_
  by_cases q : pD C W' e.1.1 e.2
  · rw [if_pos q, if_pos q, H e q]
  · rw [if_neg q, if_neg q]

theorem uC_pos (hr : 0 < r) : 0 < ∑ q : Ends C → Bool, ∑ _σ : Ends C → Fin 2, uC r C W' q := by
  have nn : ∀ q : Ends C → Bool, 0 ≤ uC r C W' q := fun q => by
    unfold uC
    refine mul_nonneg (by split_ifs <;> norm_num) (prod_nonneg fun e _ => ?_)
    split_ifs <;> first | exact zero_le_one | exact hr.le
  refine sum_pos' (fun q _ => sum_nonneg fun _ _ => nn q) ⟨fun _ => false, mem_univ _, sum_pos (fun _ _ => ?_) univ_nonempty⟩
  unfold uC
  rw [if_pos fun _ _ _ => rfl, one_mul]
  refine prod_pos fun e _ => ?_
  split_ifs <;> first | exact one_pos | exact hr

theorem Zr_prod (hO : ∀ s ∈ legs C, s ∈ M ∪ W') (o : ι → Label) (x : ι → ℂ) : (Fintype.card ((Ends C → Bool) × (Ends C → Fin 2)) : ℝ) * Zr r C M W' o x =
    (∑ q : Ends C → Bool, ∑ _σ : Ends C → Fin 2, uC r C W' q) * ∑ q, ∑ σ, FC r C (M ∪ W') W' o x q σ := by
  rw [Zr_uF hO]
  exact indep (fun e : Ends C => pD C W' e.1.1 e.2) (fun q _ => uC r C W' q) (FC r C (M ∪ W') W' o x) (fun _ _ _ _ H => uC_congr fun e p => (H e p).1)
    fun _ _ _ _ H => FC_congr hO subset_union_right H
end
#print axioms VM_own
#print axioms Zr_prod
end KagomeGap.Kagome
