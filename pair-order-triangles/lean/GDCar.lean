import GDTrace

/-!
# the particle-hole transformation

Traces of polynomials in fermion operators depend only on the anticommutation relations (`car_trace_unique`).
So the trace over the Fock space of `L ⊕ L` (left half, right half) can be computed in the representation
`c_y = c_y ⊗ 1`, `c_{ry} = e_y P ⊗ (c⁺_y P)`, `c⁺_{ry} = e_y P ⊗ (P c_y)`, in which the crossing hopping has the form (4.14).
-/

open Finset Matrix
open scoped Kronecker

noncomputable section

namespace GD

/-! ## Uniqueness of traces of Majorana words -/

section Majorana
variable {ι R R' : Type*} [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℝ R] [Ring R'] [Algebra ℝ R']

omit [Fintype ι] [DecidableEq ι] in
theorem maj_pass (γ : ι → R) (hγ : ∀ i j, i ≠ j → γ i * γ j = - (γ j * γ i)) (i : ι) (l : List ι)
    (hi : i ∉ l) : γ i * (l.map γ).prod = (-1 : ℝ) ^ l.length • ((l.map γ).prod * γ i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 : i ≠ a := fun h => hi (by simp [h])
    have h2 : i ∉ l := fun h => hi (by simp [h])
    rw [List.map_cons, List.prod_cons, ← mul_assoc, hγ i a h1, neg_mul, mul_assoc, ih h2,
      mul_smul_comm, List.length_cons, pow_succ, mul_assoc]
    simp

omit [Fintype ι] [DecidableEq ι] in
theorem exists_dup (w : List ι) (h : ¬ w.Nodup) :
    ∃ l1 k l2 l3, w = l1 ++ k :: (l2 ++ k :: l3) ∧ k ∉ l2 := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    by_cases ha : a ∈ w
    · obtain ⟨l2, l3, h1, h2⟩ := List.eq_append_cons_of_mem ha
      exact ⟨[], a, l2, l3, by simp [h1], h2⟩
    · have : ¬ w.Nodup := fun h' => h (List.nodup_cons.2 ⟨ha, h'⟩)
      obtain ⟨l1, k, l2, l3, h1, h2⟩ := ih this
      exact ⟨a :: l1, k, l2, l3, by simp [h1], h2⟩

omit [DecidableEq ι] in
/-- The trace of a product of distinct Majorana operators vanishes. -/
theorem maj_trace_zero (tr : R →ₗ[ℝ] ℝ) (htr : ∀ a b, tr (a * b) = tr (b * a)) (γ : ι → R) (η : ι → ℝ)
    (hη : ∀ i, η i * η i = 1) (hγ : ∀ i j, i ≠ j → γ i * γ j = - (γ j * γ i))
    (hsq : ∀ i, γ i * γ i = η i • (1 : R)) (heven : Even (Fintype.card ι)) (w : List ι) (hw : w.Nodup)
    (hne : w ≠ []) : tr (w.map γ).prod = 0 := by
  classical
  rcases Nat.even_or_odd w.length with he | ho
  · -- even length: move the first operator to the end
    obtain ⟨i, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hi := (List.nodup_cons.1 hw).1
    have ht : Odd t.length := by
      rw [List.length_cons] at he
      exact Nat.not_even_iff_odd.1 fun h => by simp [Nat.even_add_one, h] at he
    have h1 := maj_pass γ hγ i t hi
    rw [ht.neg_one_pow] at h1
    have h2 : tr (γ i * (t.map γ).prod) = - tr (γ i * (t.map γ).prod) := by
      conv_lhs => rw [h1]
      rw [map_smul, htr]; simp
    rw [List.map_cons, List.prod_cons]; linarith
  · -- odd length: conjugate with a missing operator
    obtain ⟨j, hj⟩ : ∃ j, j ∉ w := by
      by_contra hc
      push Not at hc
      have h1 : w.toFinset = univ := by ext x; simp [hc x]
      have h2 : w.length = Fintype.card ι := by
        rw [← List.toFinset_card_of_nodup hw, h1, card_univ]
      rw [h2] at ho
      exact (Nat.not_even_iff_odd.2 ho) heven
    have h1 := maj_pass γ hγ j w hj
    rw [ho.neg_one_pow] at h1
    have h2 : tr (γ j * (w.map γ).prod * γ j) = - tr ((w.map γ).prod * (γ j * γ j)) := by
      rw [h1, neg_one_smul, neg_mul, map_neg, mul_assoc]
    have h3 : tr (γ j * (w.map γ).prod * γ j) = tr ((w.map γ).prod * (γ j * γ j)) := by
      rw [mul_assoc, htr, mul_assoc]
    rw [h3, hsq, mul_smul_comm, mul_one, map_smul, smul_eq_mul] at h2
    have h4 : η j ≠ 0 := fun h => by have := hη j; simp [h] at this
    have h5 : η j * tr (w.map γ).prod = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_left h4

omit [DecidableEq ι] in
/-- Traces of words in Majorana operators are determined by the relations. -/
theorem maj_trace_unique (tr : R →ₗ[ℝ] ℝ) (htr : ∀ a b, tr (a * b) = tr (b * a))
    (tr' : R' →ₗ[ℝ] ℝ) (htr' : ∀ a b, tr' (a * b) = tr' (b * a)) (γ : ι → R) (γ' : ι → R') (η : ι → ℝ)
    (hη : ∀ i, η i * η i = 1) (hγ : ∀ i j, i ≠ j → γ i * γ j = - (γ j * γ i))
    (hsq : ∀ i, γ i * γ i = η i • (1 : R)) (hγ' : ∀ i j, i ≠ j → γ' i * γ' j = - (γ' j * γ' i))
    (hsq' : ∀ i, γ' i * γ' i = η i • (1 : R')) (heven : Even (Fintype.card ι)) (w : List ι) :
    tr (w.map γ).prod * tr' 1 = tr' (w.map γ').prod * tr 1 := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ N ih =>
    by_cases hw : w.Nodup
    · by_cases hne : w = []
      · subst hne; simp [mul_comm]
      · rw [maj_trace_zero tr htr γ η hη hγ hsq heven w hw hne,
          maj_trace_zero tr' htr' γ' η hη hγ' hsq' heven w hw hne]; simp
    · obtain ⟨l1, k, l2, l3, rfl, hk⟩ := exists_dup w hw
      have h1 := ih (l1 ++ (l2 ++ l3)).length (by rw [← hn]; simp) (l1 ++ (l2 ++ l3)) rfl
      have red : ((l1 ++ k :: (l2 ++ k :: l3)).map γ).prod
            = ((-1 : ℝ) ^ l2.length * η k) • ((l1 ++ (l2 ++ l3)).map γ).prod := by
        simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
        rw [← mul_assoc (γ k), maj_pass γ hγ k l2 hk, smul_mul_assoc, mul_assoc _ (γ k),
          ← mul_assoc (γ k), hsq]
        simp only [smul_mul_assoc, one_mul, mul_smul_comm, smul_smul]
      have red' : ((l1 ++ k :: (l2 ++ k :: l3)).map γ').prod
            = ((-1 : ℝ) ^ l2.length * η k) • ((l1 ++ (l2 ++ l3)).map γ').prod := by
        simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
        rw [← mul_assoc (γ' k), maj_pass γ' hγ' k l2 hk, smul_mul_assoc, mul_assoc _ (γ' k),
          ← mul_assoc (γ' k), hsq']
        simp only [smul_mul_assoc, one_mul, mul_smul_comm, smul_smul]
      rw [red, red', map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linear_combination ((-1 : ℝ) ^ l2.length * η k) * h1

end Majorana

/-! ## Uniqueness of traces of fermion polynomials -/

/-- Canonical anticommutation relations: `c` annihilates, `d` creates. -/
structure CAR {M R : Type*} [DecidableEq M] [Ring R] (c d : M → R) : Prop where
  cc : ∀ x y, c x * c y + c y * c x = 0
  dd : ∀ x y, d x * d y + d y * d x = 0
  cd : ∀ x y, c x * d y + d y * c x = if x = y then 1 else 0

/-- Polynomials in annihilation (`false`) and creation (`true`) operators. -/
abbrev Poly (M : Type*) := FreeAlgebra ℝ (M × Bool)

/-- Evaluation of a polynomial in a representation. -/
def ev {M R : Type*} [Ring R] [Algebra ℝ R] (c d : M → R) : Poly M →ₐ[ℝ] R :=
  FreeAlgebra.lift ℝ fun i => if i.2 then d i.1 else c i.1

/-- Majorana operators. -/
def maj {M R : Type*} [Ring R] (c d : M → R) (i : M × Bool) : R :=
  if i.2 then c i.1 + d i.1 else c i.1 - d i.1

section Unique
variable {M : Type*} [Fintype M] [DecidableEq M]

omit [Fintype M] in
theorem maj_anti {R : Type*} [Ring R] {c d : M → R} (h : CAR c d) (i j : M × Bool)
    (hij : i ≠ j) : maj c d i * maj c d j = - (maj c d j * maj c d i) := by
  obtain ⟨x, s⟩ := i
  obtain ⟨y, t⟩ := j
  have h1 := h.cc x y
  have h2 := h.dd x y
  have h3 := h.cd x y
  have h4 := h.cd y x
  rw [eq_neg_iff_add_eq_zero]
  by_cases hxy : x = y
  · subst hxy
    have hst : s ≠ t := fun h => hij (by rw [h])
    cases s <;> cases t <;> simp only [maj, ite_true, Bool.false_eq_true, ite_false] <;>
      first
        | exact absurd rfl hst
        | (have e : (c x * c x + c x * c x) - (d x * d x + d x * d x) = 0 := by rw [h1, h2, sub_zero]
           rw [← e]; noncomm_ring)
  · rw [ite_eq_right hxy] at h3
    rw [ite_eq_right (Ne.symm hxy)] at h4
    cases s <;> cases t <;> simp only [maj, ite_true, Bool.false_eq_true, ite_false]
    · have e : (c x * c y + c y * c x) + (d x * d y + d y * d x) - (c x * d y + d y * c x)
        - (c y * d x + d x * c y) = 0 := by rw [h1, h2, h3, h4]; simp
      rw [← e]; noncomm_ring
    · have e : (c x * c y + c y * c x) - (d x * d y + d y * d x) + (c x * d y + d y * c x)
        - (c y * d x + d x * c y) = 0 := by rw [h1, h2, h3, h4]; simp
      rw [← e]; noncomm_ring
    · have e : (c x * c y + c y * c x) - (d x * d y + d y * d x) - (c x * d y + d y * c x)
        + (c y * d x + d x * c y) = 0 := by rw [h1, h2, h3, h4]; simp
      rw [← e]; noncomm_ring
    · have e : (c x * c y + c y * c x) + (d x * d y + d y * d x) + (c x * d y + d y * c x)
        + (c y * d x + d x * c y) = 0 := by rw [h1, h2, h3, h4]; simp
      rw [← e]; noncomm_ring

omit [Fintype M] in
theorem maj_sq {R : Type*} [Ring R] [Algebra ℝ R] {c d : M → R} (h : CAR c d) (i : M × Bool) :
    maj c d i * maj c d i = (if i.2 then (1 : ℝ) else -1) • (1 : R) := by
  obtain ⟨x, s⟩ := i
  have two : ∀ a : R, a + a = 0 → a = 0 := fun a ha => by
    have : a = (1 / 2 : ℝ) • (a + a) := by module
    rw [this, ha, smul_zero]
  have h1 : c x * c x = 0 := two _ (h.cc x x)
  have h2 : d x * d x = 0 := two _ (h.dd x x)
  have h3 := h.cd x x
  simp only [ite_true] at h3
  cases s <;> simp only [maj, ite_true, Bool.false_eq_true, ite_false, one_smul, neg_smul]
  · rw [← h3]
    have e : (c x - d x) * (c x - d x) = c x * c x + d x * d x - (c x * d x + d x * c x) := by
      noncomm_ring
    rw [e, h1, h2]; simp
  · rw [← h3]
    have e : (c x + d x) * (c x + d x) = c x * c x + d x * d x + (c x * d x + d x * c x) := by
      noncomm_ring
    rw [e, h1, h2]; simp

/-- **Traces of fermion polynomials depend only on the anticommutation relations** and the trace of `1`. -/
theorem car_trace_unique {R R' : Type*} [Ring R] [Algebra ℝ R] [Ring R'] [Algebra ℝ R']
    (tr : R →ₗ[ℝ] ℝ) (htr : ∀ a b, tr (a * b) = tr (b * a))
    (tr' : R' →ₗ[ℝ] ℝ) (htr' : ∀ a b, tr' (a * b) = tr' (b * a))
    {c d : M → R} {c' d' : M → R'} (h : CAR c d) (h' : CAR c' d') (F : Poly M) :
    tr (ev c d F) * tr' 1 = tr' (ev c' d' F) * tr 1 := by
  -- polynomials in the Majorana operators
  let g : (M × Bool) → Poly M := fun i =>
    if i.2 then FreeAlgebra.ι ℝ (i.1, false) + FreeAlgebra.ι ℝ (i.1, true)
      else FreeAlgebra.ι ℝ (i.1, false) - FreeAlgebra.ι ℝ (i.1, true)
  have hev : ∀ {S : Type _} [Ring S] [Algebra ℝ S] (a b : M → S) (i), ev a b (g i) = maj a b i := by
    intro S _ _ a b i
    obtain ⟨x, s⟩ := i
    cases s <;> simp [ev, g, maj]
  have hev' : ∀ (i), ev c' d' (g i) = maj c' d' i := by
    intro i
    obtain ⟨x, s⟩ := i
    cases s <;> simp [ev, g, maj]
  have hspan : F ∈ Submodule.span ℝ (Submonoid.closure (Set.range g) : Set (Poly M)) := by
    have h1 : Algebra.adjoin ℝ (Set.range g) = ⊤ := by
      rw [eq_top_iff, ← FreeAlgebra.adjoin_range_ι]
      refine Algebra.adjoin_le ?_
      rintro _ ⟨⟨x, s⟩, rfl⟩
      have m1 : g (x, true) ∈ Algebra.adjoin ℝ (Set.range g) := Algebra.subset_adjoin ⟨_, rfl⟩
      have m2 : g (x, false) ∈ Algebra.adjoin ℝ (Set.range g) := Algebra.subset_adjoin ⟨_, rfl⟩
      cases s
      · have e : FreeAlgebra.ι ℝ (x, false) = (1 / 2 : ℝ) • (g (x, true) + g (x, false)) := by
          simp only [g, ite_true, Bool.false_eq_true, ite_false]; module
        rw [SetLike.mem_coe, e]; exact Subalgebra.smul_mem _ (add_mem m1 m2) _
      · have e : FreeAlgebra.ι ℝ (x, true) = (1 / 2 : ℝ) • (g (x, true) - g (x, false)) := by
          simp only [g, ite_true, Bool.false_eq_true, ite_false]; module
        rw [SetLike.mem_coe, e]; exact Subalgebra.smul_mem _ (sub_mem m1 m2) _
    have h2 : F ∈ Subalgebra.toSubmodule (Algebra.adjoin ℝ (Set.range g)) := by rw [h1]; trivial
    rwa [Algebra.adjoin_eq_span] at h2
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
    have : ∃ w : List (M × Bool), l = w.map g := by
      clear hx
      induction l with
      | nil => exact ⟨[], rfl⟩
      | cons a l ih =>
        obtain ⟨i, hi⟩ := hl a (by simp)
        obtain ⟨w, hw⟩ := ih fun y hy => hl y (by simp [hy])
        exact ⟨i :: w, by simp [hi, hw]⟩
    obtain ⟨w, rfl⟩ := this
    have e1 : ev c d (w.map g).prod = (w.map (maj c d)).prod := by
      rw [map_list_prod, List.map_map]; congr 1; exact List.map_congr_left fun i _ => hev c d i
    have e2 : ev c' d' (w.map g).prod = (w.map (maj c' d')).prod := by
      rw [map_list_prod, List.map_map]; congr 1; exact List.map_congr_left fun i _ => hev' i
    rw [e1, e2]
    exact maj_trace_unique tr htr tr' htr' (maj c d) (maj c' d') (fun i => if i.2 then (1 : ℝ) else -1)
      (fun i => by split_ifs <;> norm_num) (maj_anti h) (maj_sq h) (maj_anti h') (maj_sq h')
      (by rw [Fintype.card_prod, Fintype.card_bool]; exact even_two.mul_left _) w
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, add_mul, hx, hy]
  | smul r x _ hx => simp only [map_smul, smul_eq_mul, mul_assoc, hx]

end Unique

/-! ## The mirror representation -/

section Mirror
variable {L n : Type*} [Fintype L] [DecidableEq L] [Fintype n] [DecidableEq n]
  (c d : L → Matrix n n ℝ) (P : Matrix n n ℝ) (e : L → ℝ)

/-- Annihilation operators of `L ⊕ L` in the mirror representation. -/
def mc : L ⊕ L → Matrix (n × n) (n × n) ℝ
  | .inl y => c y ⊗ₖ 1
  | .inr y => e y • (P ⊗ₖ (d y * P))

/-- Creation operators of `L ⊕ L` in the mirror representation. -/
def md : L ⊕ L → Matrix (n × n) (n × n) ℝ
  | .inl y => d y ⊗ₖ 1
  | .inr y => e y • (P ⊗ₖ (P * c y))

variable {c d P e}

omit [Fintype L] in
/-- The mirror representation satisfies the anticommutation relations. -/
theorem mirror_CAR (h : CAR c d) (hP : P * P = 1) (hPc : ∀ y, P * c y = - (c y * P))
    (hPd : ∀ y, P * d y = - (d y * P)) (he : ∀ y, e y * e y = 1) : CAR (mc c d P e) (md c d P e) := by
  have k0 : ∀ A B : Matrix n n ℝ, A ⊗ₖ B + A ⊗ₖ (-B) = (0 : Matrix (n × n) (n × n) ℝ) := by
    intro A B; rw [← kronecker_add]; simp
  have ddP : ∀ x y, d x * P * (d y * P) = - (d x * d y) := by
    intro x y
    calc d x * P * (d y * P) = d x * (P * d y) * P := by simp only [mul_assoc]
      _ = - (d x * d y * (P * P)) := by rw [hPd]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = _ := by rw [hP, mul_one]
  have ccP : ∀ x y, P * c x * (P * c y) = - (c x * c y) := by
    intro x y
    calc P * c x * (P * c y) = (P * c x) * P * c y := by simp only [mul_assoc]
      _ = - (c x * (P * P) * c y) := by rw [hPc]; simp only [neg_mul, mul_assoc]
      _ = _ := by rw [hP, mul_one]
  have dcP : ∀ x y, d x * P * (P * c y) = d x * c y := by
    intro x y
    calc d x * P * (P * c y) = d x * (P * P) * c y := by simp only [mul_assoc]
      _ = _ := by rw [hP, mul_one]
  have cdP : ∀ x y, P * c x * (d y * P) = c x * d y := by
    intro x y
    calc P * c x * (d y * P) = (P * c x) * d y * P := by simp only [mul_assoc]
      _ = - (c x * (P * d y) * P) := by rw [hPc]; simp only [neg_mul, mul_assoc]
      _ = c x * d y * (P * P) := by rw [hPd]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = _ := by rw [hP, mul_one]
  have add0 : ∀ (r : ℝ) (A B B' : Matrix n n ℝ), B + B' = 0 → r • (A ⊗ₖ B) + r • (A ⊗ₖ B') = 0 := by
    intro r A B B' hB; rw [← smul_add, ← kronecker_add, hB]; simp
  have add0' : ∀ (r : ℝ) (A A' B : Matrix n n ℝ), A + A' = 0 → r • (A ⊗ₖ B) + r • (A' ⊗ₖ B) = 0 := by
    intro r A A' B hB; rw [← smul_add, ← add_kronecker, hB]; simp
  constructor
  · rintro (x | x) (y | y)
    · simp only [mc, ← mul_kronecker_mul, mul_one, ← add_kronecker, h.cc]; simp
    · simp only [mc, smul_mul_assoc, mul_smul_comm, ← mul_kronecker_mul, mul_one, one_mul]
      exact add0' _ _ _ _ (by rw [hPc]; simp)
    · simp only [mc, smul_mul_assoc, mul_smul_comm, ← mul_kronecker_mul, mul_one, one_mul]
      exact add0' _ _ _ _ (by rw [hPc]; simp)
    · simp only [mc, smul_mul_assoc, mul_smul_comm, ← mul_kronecker_mul, smul_smul, hP, ddP, mul_comm (e y)]
      exact add0 _ _ _ _ (by rw [← neg_add, h.dd, neg_zero])
  · rintro (x | x) (y | y)
    · simp only [md, ← mul_kronecker_mul, mul_one, ← add_kronecker, h.dd]; simp
    · simp only [md, smul_mul_assoc, mul_smul_comm, ← mul_kronecker_mul, mul_one, one_mul]
      exact add0' _ _ _ _ (by rw [hPd]; simp)
    · simp only [md, smul_mul_assoc, mul_smul_comm, ← mul_kronecker_mul, mul_one, one_mul]
      exact add0' _ _ _ _ (by rw [hPd]; simp)
    · simp only [md, smul_mul_assoc, mul_smul_comm, ← mul_kronecker_mul, smul_smul, hP, ccP, mul_comm (e y)]
      exact add0 _ _ _ _ (by rw [← neg_add, h.cc, neg_zero])
  · rintro (x | x) (y | y)
    · simp only [mc, md, ← mul_kronecker_mul, mul_one, ← add_kronecker, h.cd, Sum.inl.injEq]
      split_ifs <;> simp
    · simp only [mc, md, smul_mul_assoc, mul_smul_comm, ← mul_kronecker_mul, mul_one, one_mul,
        reduceCtorEq, ite_false]
      exact add0' _ _ _ _ (by rw [hPc]; simp)
    · simp only [mc, md, smul_mul_assoc, mul_smul_comm, ← mul_kronecker_mul, mul_one, one_mul,
        reduceCtorEq, ite_false]
      exact add0' _ _ _ _ (by rw [hPd]; simp)
    · simp only [mc, md, smul_mul_assoc, mul_smul_comm, ← mul_kronecker_mul, smul_smul, hP, dcP, cdP,
        mul_comm (e y), Sum.inr.injEq]
      have h1 : d x * c y + c y * d x = if x = y then 1 else 0 := by
        rw [add_comm, h.cd y x]; simp [eq_comm]
      rw [← smul_add, ← kronecker_add, h1]
      split_ifs with hxy
      · subst hxy; rw [he]; simp
      · simp

omit [Fintype L] [DecidableEq L] in
/-- The crossing hopping in the mirror representation: `c⁺_y c_{ry} + c⁺_{ry} c_y = e_y (C ⊗ C + C' ⊗ C')` with
`C = c⁺_y P`, `C' = P c_y`.  This is the coupling of (4.14). -/
theorem mirror_hopping (y : L) :
    md c d P e (.inl y) * mc c d P e (.inr y) + md c d P e (.inr y) * mc c d P e (.inl y)
      = e y • ((d y * P) ⊗ₖ (d y * P) + (P * c y) ⊗ₖ (P * c y)) := by
  simp only [mc, md, smul_mul_assoc, mul_smul_comm, ← mul_kronecker_mul, mul_one, one_mul, smul_add]

omit [Fintype L] in
/-- Hopping inside the right half: `c⁺_{rx} c_{ry} = e_x e_y (δ_xy - c⁺_y c_x)` on the second factor. -/
theorem mirror_right_hopping (h : CAR c d) (hP : P * P = 1) (hPc : ∀ y, P * c y = - (c y * P))
    (hPd : ∀ y, P * d y = - (d y * P)) (x y : L) :
    md c d P e (.inr x) * mc c d P e (.inr y)
      = (e x * e y) • ((1 : Matrix n n ℝ) ⊗ₖ ((if x = y then 1 else 0) - d y * c x)) := by
  have cdP : P * c x * (d y * P) = c x * d y := by
    calc P * c x * (d y * P) = (P * c x) * d y * P := by simp only [mul_assoc]
      _ = - (c x * (P * d y) * P) := by rw [hPc]; simp only [neg_mul, mul_assoc]
      _ = c x * d y * (P * P) := by rw [hPd]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = _ := by rw [hP, mul_one]
  simp only [mc, md, smul_mul_assoc, mul_smul_comm, ← mul_kronecker_mul, smul_smul, hP, cdP]
  rw [← h.cd x y, add_sub_cancel_right, mul_comm (e y)]

end Mirror

/-! ## The Fock space of the electrons -/

section FockTrace
variable {M : Type*} [Fintype M] [LinearOrder M]

omit [Fintype M] in
/-- The operators `an`, `cr` on functions of finite sets satisfy the anticommutation relations. -/
theorem fock_CAR : CAR (an : M → Module.End ℝ (Fock M)) cr where
  cc x y := by rw [an_an x y]; simp
  dd x y := by rw [cr_cr x y]; simp
  cd x y := by rw [an_cr x y]; simp

/-- **Particle-hole transformation for traces.**  The trace over the Fock space of the modes `M = left ⊔ right` of any
polynomial in the electron operators equals, up to the ratio of the dimensions, the trace in the mirror representation.
`φ` is the labelling of the modes: `φ (inl y)` is the mode `y` of the left half, `φ (inr y)` its mirror image. -/
theorem fock_trace_mirror {L n : Type*} [Fintype L] [DecidableEq L] [Fintype n] [DecidableEq n]
    {c d : L → Matrix n n ℝ} {P : Matrix n n ℝ} {e : L → ℝ} (h : CAR c d) (hP : P * P = 1)
    (hPc : ∀ y, P * c y = - (c y * P)) (hPd : ∀ y, P * d y = - (d y * P)) (he : ∀ y, e y * e y = 1)
    (φ : L ⊕ L ≃ M) (F : Poly (L ⊕ L)) :
    LinearMap.trace ℝ (Fock M) (ev (fun x => an (φ x)) (fun x => cr (φ x)) F) * (Fintype.card n : ℝ) ^ 2
      = trace (ev (mc c d P e) (md c d P e) F) * 2 ^ Fintype.card M := by
  have h1 : CAR (fun x : L ⊕ L => (an (φ x) : Module.End ℝ (Fock M))) (fun x => cr (φ x)) :=
    ⟨fun x y => fock_CAR.cc _ _, fun x y => fock_CAR.dd _ _, fun x y => by
      rw [fock_CAR.cd]; simp [φ.injective.eq_iff]⟩
  have h2 := car_trace_unique (LinearMap.trace ℝ (Fock M)) (LinearMap.trace_mul_comm ℝ)
    (Matrix.traceLinearMap (n × n) ℝ ℝ) (fun a b => trace_mul_comm a b) h1
    (mirror_CAR h hP hPc hPd he) F
  simp only [Matrix.traceLinearMap_apply, trace_one, LinearMap.trace_one, Module.finrank_fintype_fun_eq_card,
    Fintype.card_finset, Fintype.card_prod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h2
  rw [sq]; exact h2

end FockTrace

end GD
