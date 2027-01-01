import PairOrder.Projected
import PairOrder.Fock

/-!
# The weights depend on the pair function only

Every representation of the anticommutation relations with a vacuum gives the same norms. So the weights may be
computed in the Fock space, and a part of the sites may be treated as a system of its own.
-/

open Finset

namespace PairOrder

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- The pair creator written with creation on empty sites; on the vacuum it does the same as `creator`. -/
noncomputable def localCreator (c : Λ × Bool → H →L[ℂ] H) (g : Λ → Λ → ℂ) : H →L[ℂ] H :=
  (√2)⁻¹ • ∑ p : Λ × Λ, g p.1 p.2 • pairPut c p.1 p.2

theorem Electrons.creator_pow_vac [FiniteDimensional ℂ H] {c : Λ × Bool → H →L[ℂ] H} {vac : H}
    (he : Electrons c vac) (g : Λ → Λ → ℂ) (n : ℕ) :
    (creator c g ^ n) vac = (localCreator c g ^ n) vac := by
  have h1 : Commute (gutz c) (localCreator c g) :=
    Commute.smul_right (Commute.sum_right _ _ _ fun p _ => Commute.smul_right
      ((he.comm_gutz_put _).mul_right (he.comm_gutz_put _)) _) _
  have e : creator c g = localCreator c g * gutz c := he.creator_eq g
  have e2 : (localCreator c g * gutz c) ^ n = localCreator c g ^ n * gutz c ^ n := h1.symm.mul_pow n
  have e3 : ∀ m, (gutz c ^ m) vac = vac := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ContinuousLinearMap.mul_apply, he.gutz_vac, ih]
  rw [e, e2, ContinuousLinearMap.mul_apply, e3]

theorem Electrons.weight_creator [FiniteDimensional ℂ H] {c : Λ × Bool → H →L[ℂ] H} {vac : H}
    (he : Electrons c vac) (g : Λ → Λ → ℂ) (k : ℕ) :
    weight (creator c g) vac k = weight (localCreator c g) vac k := by
  rw [weight, weight, pairState, pairState, he.creator_pow_vac]

theorem real_smul_clm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (r : ℝ) (T : E →L[ℂ] E) :
    r • T = (r : ℂ) • T := (Complex.coe_smul _ _).symm

/-- The state made from the vacuum by the creation operators of the list. -/
noncomputable def word (c : Λ × Bool → H →L[ℂ] H) (vac : H) : List (Λ × Bool) → H
  | [] => vac
  | i :: l => star (c i) (word c vac l)

omit [Fintype Λ] in
theorem Electrons.c_star_apply {c : Λ × Bool → H →L[ℂ] H} {vac : H} (he : Electrons c vac)
    (i j : Λ × Bool) (u : H) :
    c i (star (c j) u) = (if i = j then (1 : ℂ) else 0) • u - star (c j) (c i u) := by
  have h := congrArg (fun T : H →L[ℂ] H => T u) (he.mixed i j)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply] at h
  rw [eq_sub_iff_add_eq, h]
  split_ifs <;> simp

section Tied

/-- Pairs of vectors with the same coordinates in two representations. -/
noncomputable def tied (c : Λ × Bool → H →L[ℂ] H) (vac : H) (c' : Λ × Bool → H' →L[ℂ] H') (vac' : H') :
    Submodule ℂ (H × H') := Submodule.span ℂ (Set.range fun l => (word c vac l, word c' vac' l))

/-- Two operators that act in the same way on such pairs. -/
def Follow (c : Λ × Bool → H →L[ℂ] H) (vac : H) (c' : Λ × Bool → H' →L[ℂ] H') (vac' : H')
    (a : H →L[ℂ] H) (a' : H' →L[ℂ] H') : Prop :=
  ∀ p ∈ tied c vac c' vac', (a p.1, a' p.2) ∈ tied c vac c' vac'

variable {c : Λ × Bool → H →L[ℂ] H} {vac : H} {c' : Λ × Bool → H' →L[ℂ] H'} {vac' : H'}

omit [Fintype Λ] [DecidableEq Λ] in
theorem follow_of_word {a : H →L[ℂ] H} {a' : H' →L[ℂ] H'}
    (h : ∀ l, (a (word c vac l), a' (word c' vac' l)) ∈ tied c vac c' vac') :
    Follow c vac c' vac' a a' := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp => obtain ⟨l, rfl⟩ := hp; exact h l
  | zero =>
    rw [Prod.fst_zero, Prod.snd_zero, map_zero, map_zero]
    exact Submodule.zero_mem _
  | add p q _ _ hp hq =>
    have := Submodule.add_mem _ hp hq
    simpa using this
  | smul r p _ hp =>
    have := Submodule.smul_mem _ r hp
    simpa using this

omit [Fintype Λ] [DecidableEq Λ] in
theorem word_mem (l) : (word c vac l, word c' vac' l) ∈ tied c vac c' vac' :=
  Submodule.subset_span ⟨l, rfl⟩

omit [Fintype Λ] [DecidableEq Λ] in
theorem follow_star (i) : Follow c vac c' vac' (star (c i)) (star (c' i)) :=
  follow_of_word fun l => word_mem (i :: l)

omit [Fintype Λ] in
theorem follow_c (he : Electrons c vac) (he' : Electrons c' vac') (i) :
    Follow c vac c' vac' (c i) (c' i) := by
  refine follow_of_word fun l => ?_
  induction l with
  | nil =>
    change (c i vac, c' i vac') ∈ _
    rw [he.vac_zero, he'.vac_zero]; exact Submodule.zero_mem _
  | cons j l ih =>
    change (c i (star (c j) _), c' i (star (c' j) _)) ∈ _
    rw [he.c_star_apply, he'.c_star_apply]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ (if i = j then (1 : ℂ) else 0) (word_mem l))
      (follow_star j _ ih)

namespace Follow

variable {a b : H →L[ℂ] H} {a' b' : H' →L[ℂ] H'}

omit [Fintype Λ] [DecidableEq Λ] in
theorem mul (h : Follow c vac c' vac' a a') (k : Follow c vac c' vac' b b') :
    Follow c vac c' vac' (a * b) (a' * b') := fun p hp => h _ (k p hp)

omit [Fintype Λ] [DecidableEq Λ] in
theorem one : Follow c vac c' vac' 1 1 := fun _ hp => hp

omit [Fintype Λ] [DecidableEq Λ] in
theorem sub (h : Follow c vac c' vac' a a') (k : Follow c vac c' vac' b b') :
    Follow c vac c' vac' (a - b) (a' - b') := fun p hp => Submodule.sub_mem _ (h p hp) (k p hp)

omit [Fintype Λ] [DecidableEq Λ] in
theorem smul (r : ℂ) (h : Follow c vac c' vac' a a') : Follow c vac c' vac' (r • a) (r • a') :=
  fun p hp => Submodule.smul_mem _ r (h p hp)

omit [Fintype Λ] [DecidableEq Λ] in
theorem sum {ι : Type*} (s : Finset ι) {f : ι → H →L[ℂ] H} {f' : ι → H' →L[ℂ] H'}
    (h : ∀ i, Follow c vac c' vac' (f i) (f' i)) :
    Follow c vac c' vac' (∑ i ∈ s, f i) (∑ i ∈ s, f' i) := by
  intro p hp
  have := Submodule.sum_mem (tied c vac c' vac') (t := s) fun i _ => h i p hp
  convert this using 1
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, ContinuousLinearMap.sum_apply]

omit [Fintype Λ] [DecidableEq Λ] in
theorem pow (h : Follow c vac c' vac' a a') (n : ℕ) : Follow c vac c' vac' (a ^ n) (a' ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

end Follow

omit [Fintype Λ] in
theorem inner_tied (he : Electrons c vac) (he' : Electrons c' vac') (l : List (Λ × Bool)) :
    ∀ p ∈ tied c vac c' vac', inner ℂ (word c vac l) p.1 = inner ℂ (word c' vac' l) p.2 := by
  induction l with
  | nil =>
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨m, rfl⟩ := hp
      cases m with
      | nil =>
        change inner ℂ vac vac = inner ℂ vac' vac'
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, he.vac_norm, he'.vac_norm]
      | cons j m =>
        change inner ℂ vac (star (c j) _) = inner ℂ vac' (star (c' j) _)
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
          he.vac_zero, he'.vac_zero, inner_zero_left, inner_zero_left]
    | zero => simp
    | add p q _ _ hp hq => simp only [Prod.fst_add, Prod.snd_add, inner_add_right, hp, hq]
    | smul r p _ hp => simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, hp]
  | cons i l ih =>
    intro p hp
    change inner ℂ (star (c i) _) _ = inner ℂ (star (c' i) _) _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    exact ih _ (follow_c he he' i p hp)

omit [Fintype Λ] in
theorem norm_tied (he : Electrons c vac) (he' : Electrons c' vac') {p : H × H'}
    (hp : p ∈ tied c vac c' vac') : ‖p.1‖ = ‖p.2‖ := by
  have h : ∀ q ∈ tied c vac c' vac', inner ℂ q.1 p.1 = inner ℂ q.2 p.2 := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem q hq => obtain ⟨l, rfl⟩ := hq; exact inner_tied he he' l p hp
    | zero => simp
    | add q r _ _ hq hr => simp only [Prod.fst_add, Prod.snd_add, inner_add_left, hq, hr]
    | smul r q _ hq => simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left, hq]
  have h1 := congrArg Complex.re (h p hp)
  have h2 : ‖p.1‖ ^ 2 = ‖p.2‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]; exact h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

theorem follow_localCreator (he : Electrons c vac) (he' : Electrons c' vac') (g : Λ → Λ → ℂ) :
    Follow c vac c' vac' (localCreator c g) (localCreator c' g) := by
  have h1 : ∀ i, Follow c vac c' vac' (put c i) (put c' i) := fun i =>
    (follow_star i).mul (Follow.one.sub ((follow_star _).mul (follow_c he he' _)))
  rw [localCreator, localCreator, real_smul_clm, real_smul_clm]
  exact Follow.smul _ (Follow.sum _ fun p => Follow.smul _ ((h1 _).mul (h1 _)))

/-- **The weights do not depend on the representation.** -/
theorem weight_eq (he : Electrons c vac) (he' : Electrons c' vac') (g : Λ → Λ → ℂ) (k : ℕ) :
    weight (localCreator c g) vac k = weight (localCreator c' g) vac' k := by
  have h := norm_tied he he' ((follow_localCreator he he' g).pow k _ (word_mem []))
  rw [weight, weight, pairState, pairState, norm_smul, norm_smul]
  exact congrArg (fun t => (‖((k.factorial : ℝ)⁻¹)‖ * t) ^ 2) h

end Tied

/-- The weights of the pair function `g`, computed in the Fock space. -/
noncomputable def wt (g : Λ → Λ → ℂ) (k : ℕ) : ℝ :=
  weight (localCreator (ann fun i => (Fintype.equivFin (Λ × Bool) i : ℕ)) g) (EuclideanSpace.single ∅ 1) k

theorem electrons_ref : Electrons (Λ := Λ) (ann fun i => (Fintype.equivFin (Λ × Bool) i : ℕ))
    (EuclideanSpace.single ∅ 1) :=
  electrons_fock (Fin.val_injective.comp (Fintype.equivFin _).injective)

theorem Electrons.weight_eq_wt {c : Λ × Bool → H →L[ℂ] H} {vac : H} (he : Electrons c vac)
    (g : Λ → Λ → ℂ) (k : ℕ) : weight (localCreator c g) vac k = wt g k :=
  weight_eq he electrons_ref g k

/-- Sites may be renamed, and a part of the sites is again a system of electrons. -/
theorem Electrons.comp {Λ' : Type*} [Fintype Λ'] [DecidableEq Λ'] {c : Λ × Bool → H →L[ℂ] H} {vac : H}
    (he : Electrons c vac) {σ : Λ' → Λ} (hσ : Function.Injective σ) :
    Electrons (fun i : Λ' × Bool => c (σ i.1, i.2)) vac where
  anti i j := he.anti _ _
  mixed i j := by
    rw [he.mixed]
    have : ((σ i.1, i.2) = (σ j.1, j.2)) ↔ i = j := by
      rw [Prod.ext_iff, Prod.ext_iff]; simp [hσ.eq_iff]
    simp only [this]
  vac_zero i := he.vac_zero _
  vac_norm := he.vac_norm

theorem wt_equiv {Λ' : Type*} [Fintype Λ'] [DecidableEq Λ'] (σ : Λ' ≃ Λ) (g : Λ → Λ → ℂ) (k : ℕ) :
    wt (fun x y => g (σ x) (σ y)) k = wt g k := by
  have he := electrons_ref (Λ := Λ)
  rw [← (he.comp σ.injective).weight_eq_wt, ← he.weight_eq_wt]
  congr 1
  rw [localCreator, localCreator]
  congr 1
  exact Fintype.sum_equiv (σ.prodCongr σ) _ _ fun p => rfl

end PairOrder
