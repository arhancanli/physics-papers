/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.AtomicEquilibrium

/-!
# The operators of a finite set of sites inside those of a larger one

`letters_top`: every matrix on the Fock space of `V` is a polynomial in the creation and annihilation operators.
`embed`: for an injective map `φ` of the sites with `φ(V) ⊆ V'` there is a homomorphism of the matrices on the Fock space of `V` into those of `V'` with
`c_{xs} ↦ c_{φ(x)s}`.  It is well defined because the normalised trace of a word depends only on the word (`mA_map` with `q = 1`).
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder Kronecker

namespace NoHallState

/-! ### The creation and annihilation operators generate all matrices -/

section Generate
variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-- The polynomials in the creation and annihilation operators. -/
def polys (Λ : Type) [LinearOrder Λ] [Fintype Λ] : Subalgebra ℂ (Matrix (Conf Λ) (Conf Λ) ℂ) :=
  Algebra.adjoin ℂ (Set.range fun l : Λ × Spin × Bool => let1 l.1 l.2.1 l.2.2)

theorem let1_mem (x : Λ) (s : Spin) (b : Bool) : let1 x s b ∈ polys Λ := Algebra.subset_adjoin ⟨(x, s, b), rfl⟩

theorem occ_up (x : Λ) : (diagonal fun C : Conf Λ => if x ∈ C.1 then (1 : ℂ) else 0) ∈ polys Λ := by
  have h : (diagonal fun C : Conf Λ => if x ∈ C.1 then (1 : ℂ) else 0) = let1 x .up true * let1 x .up false := by
    rw [let1, let1, if_pos rfl, if_neg (by decide), dE_up, cE, ← mul_kronecker_mul, Matrix.mul_one, ← diagonal_one]
    have := nn_diag x
    rw [nn] at this
    rw [this, diagonal_kronecker_diagonal]
    congr 1; funext C; simp
  rw [h]; exact mul_mem (let1_mem _ _ _) (let1_mem _ _ _)

theorem occ_dn (x : Λ) : (diagonal fun C : Conf Λ => if x ∈ C.2 then (1 : ℂ) else 0) ∈ polys Λ := by
  have h : (diagonal fun C : Conf Λ => if x ∈ C.2 then (1 : ℂ) else 0) = let1 x .dn true * let1 x .dn false := by
    rw [let1, let1, if_pos rfl, if_neg (by decide), dE_dn, cE, ← mul_kronecker_mul, par_sq, ← diagonal_one]
    have := nn_diag x
    rw [nn] at this
    rw [this, diagonal_kronecker_diagonal]
    congr 1; funext C; simp
  rw [h]; exact mul_mem (let1_mem _ _ _) (let1_mem _ _ _)

theorem diag_compl {f : Conf Λ → ℂ} (h : diagonal f ∈ polys Λ) : (diagonal fun C => 1 - f C) ∈ polys Λ := by
  have : (diagonal fun C => 1 - f C) = 1 - diagonal f := by
    rw [← diagonal_one]; ext C C'; simp only [Matrix.sub_apply, diagonal_apply]; split_ifs <;> simp
  rw [this]; exact sub_mem (one_mem _) h

theorem diag_prod {ι : Type} (s : Finset ι) (f : ι → Conf Λ → ℂ) (h : ∀ i, diagonal (f i) ∈ polys Λ) : (diagonal fun C => ∏ i ∈ s, f i C) ∈ polys Λ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; rw [show (diagonal fun _ : Conf Λ => (1 : ℂ)) = 1 from diagonal_one]; exact one_mem _
  | insert i s hi ih =>
    have : (diagonal fun C => ∏ j ∈ insert i s, f j C) = diagonal (f i) * diagonal fun C => ∏ j ∈ s, f j C := by
      rw [diagonal_mul_diagonal]; congr 1; funext C; rw [prod_insert hi]
    rw [this]; exact mul_mem (h i) ih

/-- The projections on one configuration. -/
theorem proj_mem (C : Conf Λ) : single C C (1 : ℂ) ∈ polys Λ := by
  have a := diag_prod univ (fun (x : Λ) (D : Conf Λ) => if x ∈ C.1 then (if x ∈ D.1 then (1 : ℂ) else 0) else 1 - (if x ∈ D.1 then (1 : ℂ) else 0)) fun x => by
    by_cases hx : x ∈ C.1
    · simp only [if_pos hx]; exact occ_up x
    · simp only [if_neg hx]; exact diag_compl (occ_up x)
  have b := diag_prod univ (fun (x : Λ) (D : Conf Λ) => if x ∈ C.2 then (if x ∈ D.2 then (1 : ℂ) else 0) else 1 - (if x ∈ D.2 then (1 : ℂ) else 0)) fun x => by
    by_cases hx : x ∈ C.2
    · simp only [if_pos hx]; exact occ_dn x
    · simp only [if_neg hx]; exact diag_compl (occ_dn x)
  have key : ∀ S D : Finset Λ, (∏ x, (if x ∈ S then (if x ∈ D then (1 : ℂ) else 0) else 1 - (if x ∈ D then (1 : ℂ) else 0))) = if S = D then 1 else 0 := by
    intro S D
    by_cases h : S = D
    · rw [if_pos h, h]; exact prod_eq_one fun x _ => by split_ifs <;> simp
    · rw [if_neg h]
      obtain ⟨x, hx⟩ : ∃ x, ¬ (x ∈ S ↔ x ∈ D) := by by_contra h'; push Not at h'; exact h (Finset.ext h')
      refine prod_eq_zero (mem_univ x) ?_
      by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ D <;> simp_all
  have e : single C C (1 : ℂ) = (diagonal fun D : Conf Λ => ∏ x, (if x ∈ C.1 then (if x ∈ D.1 then (1 : ℂ) else 0) else 1 - (if x ∈ D.1 then (1 : ℂ) else 0)))
      * diagonal fun D : Conf Λ => ∏ x, (if x ∈ C.2 then (if x ∈ D.2 then (1 : ℂ) else 0) else 1 - (if x ∈ D.2 then (1 : ℂ) else 0)) := by
    rw [diagonal_mul_diagonal]
    ext D D'
    rw [diagonal_apply, single_apply]
    simp only [key]
    by_cases h : D = D'
    · subst h
      rw [if_pos rfl]
      by_cases h1 : C.1 = D.1 <;> by_cases h2 : C.2 = D.2
      · rw [if_pos ⟨Prod.ext h1 h2, Prod.ext h1 h2⟩, if_pos h1, if_pos h2, one_mul]
      · rw [if_neg fun h => h2 (congrArg Prod.snd h.1), if_neg h2, mul_zero]
      · rw [if_neg fun h => h1 (congrArg Prod.fst h.1), if_neg h1, zero_mul]
      · rw [if_neg fun h => h1 (congrArg Prod.fst h.1), if_neg h1, zero_mul]
    · rw [if_neg h, if_neg fun h' => h (h'.1.symm.trans h'.2)]
  rw [e]; exact mul_mem a b

theorem unit_of_entry {M : Matrix (Conf Λ) (Conf Λ) ℂ} (hM : M ∈ polys Λ) {C D : Conf Λ} (h : M C D ≠ 0) : single C D (1 : ℂ) ∈ polys Λ := by
  have e : single C D (1 : ℂ) = (M C D)⁻¹ • (single C C (1 : ℂ) * M * single D D 1) := by
    rw [single_mul_mul_single, smul_single, one_mul, mul_one, smul_eq_mul, inv_mul_cancel₀ h]
  rw [e]; exact Subalgebra.smul_mem _ (mul_mem (mul_mem (proj_mem C) hM) (proj_mem D)) _

theorem unit_trans {C D F : Conf Λ} (h1 : single C D (1 : ℂ) ∈ polys Λ) (h2 : single D F (1 : ℂ) ∈ polys Λ) : single C F (1 : ℂ) ∈ polys Λ := by
  have := mul_mem h1 h2; rwa [single_mul_single_same, one_mul] at this

theorem sg_ne (u : Λ) (S : Finset Λ) : sg u S ≠ 0 := fun h => by have := sg_sq u S; rw [h] at this; simp at this

theorem fc_ins {x : Λ} {S : Finset Λ} (h : x ∉ S) : fc x (insert x S) S ≠ 0 := by rw [fc, of_apply, if_pos ⟨h, rfl⟩]; exact sg_ne _ _
theorem fa_ins {x : Λ} {S : Finset Λ} (h : x ∉ S) : fa x S (insert x S) ≠ 0 := by
  rw [fa, of_apply, if_pos ⟨mem_insert_self _ _, (erase_insert h).symm⟩]; exact sg_ne _ _
theorem par_ne (S : Finset Λ) : (par : Matrix (Finset Λ) (Finset Λ) ℂ) S S ≠ 0 := by rw [par, diagonal_apply_eq]; exact pow_ne_zero _ (by norm_num)

theorem unit_dn (T : Finset Λ) : single (∅, T) (∅, ∅) (1 : ℂ) ∈ polys Λ ∧ single (∅, ∅) (∅, T) (1 : ℂ) ∈ polys Λ := by
  induction T using Finset.induction_on with
  | empty => exact ⟨proj_mem _, proj_mem _⟩
  | insert x T hx ih =>
    refine ⟨unit_trans (unit_of_entry (let1_mem x .dn true) ?_) ih.1, unit_trans ih.2 (unit_of_entry (let1_mem x .dn false) ?_)⟩
    · rw [let1, if_pos rfl, dE_dn, kroneckerMap_apply]; exact mul_ne_zero (par_ne _) (fc_ins hx)
    · rw [let1, if_neg (by decide), cE, kroneckerMap_apply]; exact mul_ne_zero (par_ne _) (fa_ins hx)

theorem unit_up (S T : Finset Λ) : single (S, T) (∅, T) (1 : ℂ) ∈ polys Λ ∧ single (∅, T) (S, T) (1 : ℂ) ∈ polys Λ := by
  induction S using Finset.induction_on with
  | empty => exact ⟨proj_mem _, proj_mem _⟩
  | insert x S hx ih =>
    refine ⟨unit_trans (unit_of_entry (let1_mem x .up true) ?_) ih.1, unit_trans ih.2 (unit_of_entry (let1_mem x .up false) ?_)⟩
    · rw [let1, if_pos rfl, dE_up, kroneckerMap_apply, one_apply_eq]; exact mul_ne_zero (fc_ins hx) one_ne_zero
    · rw [let1, if_neg (by decide), cE, kroneckerMap_apply, one_apply_eq]; exact mul_ne_zero (fa_ins hx) one_ne_zero

/-- **Every matrix on the Fock space is a polynomial in the creation and annihilation operators.** -/
theorem letters_top : polys Λ = ⊤ := by
  rw [eq_top_iff]
  intro A _
  rw [matrix_eq_sum_single A]
  refine sum_mem fun C _ => sum_mem fun D _ => ?_
  have h : single C D (1 : ℂ) ∈ polys Λ :=
    unit_trans (unit_trans (unit_up C.1 C.2).1 (unit_dn C.2).1) (unit_trans (unit_dn D.2).2 (unit_up D.1 D.2).2)
  have e : single C D (A C D) = A C D • single C D (1 : ℂ) := by rw [smul_single, smul_eq_mul, mul_one]
  rw [e]; exact Subalgebra.smul_mem _ h _

end Generate

/-! ### The embedding -/

variable {d n : ℕ}

theorem wordV_eq (V : Finset (Site d n)) (w : List (Letter d n)) : wordV V w = (w.map (letV V)).prod := rfl

/-- Pairs of the same polynomial in the operators of `V` and in those of `V'`. -/
noncomputable def graph (φ : Site d n → Site d n) (V V' : Finset (Site d n)) : Subalgebra ℂ (Matrix (Conf V) (Conf V) ℂ × Matrix (Conf V') (Conf V') ℂ) :=
  Algebra.adjoin ℂ (Set.range fun l : V × Spin × Bool => (letV V ((l.1 : Site d n), l.2), letV V' (φ l.1, l.2)))

theorem graph_letter {φ : Site d n → Site d n} {V V' : Finset (Site d n)} (l : Letter d n) (h : l.1 ∈ V) : (letV V l, letV V' (φ l.1, l.2)) ∈ graph φ V V' :=
  Algebra.subset_adjoin ⟨(⟨l.1, h⟩, l.2), rfl⟩

theorem graph_word {φ : Site d n → Site d n} {V V' : Finset (Site d n)} (w : List (Letter d n)) (h : ∀ l ∈ w, l.1 ∈ V) :
    (wordV V w, wordV V' (mapW φ w)) ∈ graph φ V V' := by
  induction w with
  | nil => exact one_mem (graph φ V V')
  | cons l w ih =>
    have := mul_mem (graph_letter (φ := φ) (V' := V') l (h l List.mem_cons_self)) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))
    rwa [Prod.mk_mul_mk, ← wordV_cons, ← wordV_cons] at this

theorem graph_star {φ : Site d n → Site d n} {V V' : Finset (Site d n)} {p : Matrix (Conf V) (Conf V) ℂ × Matrix (Conf V') (Conf V') ℂ} (h : p ∈ graph φ V V') :
    (p.1ᴴ, p.2ᴴ) ∈ graph φ V V' := by
  refine Algebra.adjoin_induction (p := fun p _ => (p.1ᴴ, p.2ᴴ) ∈ graph φ V V') ?_ ?_ ?_ ?_ h
  · rintro _ ⟨⟨x, s, b⟩, rfl⟩
    have := graph_letter (φ := φ) (V' := V') (V := V) ((x : Site d n), s, !b) x.2
    cases b <;> simpa [letV] using this
  · intro r
    have e : ((algebraMap ℂ (Matrix (Conf V) (Conf V) ℂ × Matrix (Conf V') (Conf V') ℂ) r).1ᴴ, (algebraMap ℂ (Matrix (Conf V) (Conf V) ℂ × Matrix (Conf V') (Conf V') ℂ) r).2ᴴ)
        = algebraMap ℂ (Matrix (Conf V) (Conf V) ℂ × Matrix (Conf V') (Conf V') ℂ) (conj r) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      refine Prod.ext ?_ ?_ <;> simp [conjTranspose_smul]
    rw [e]; exact Subalgebra.algebraMap_mem _ _
  · intro a b _ _ ha hb
    simpa [conjTranspose_add] using add_mem ha hb
  · intro a b _ _ ha hb
    simpa [conjTranspose_mul] using mul_mem hb ha

/-- The normalised trace. -/
theorem graph_trace {φ : Site d n → Site d n} (hφ : Function.Injective φ) {V V' : Finset (Site d n)} (hV : ∀ x ∈ V, φ x ∈ V')
    {p : Matrix (Conf V) (Conf V) ℂ × Matrix (Conf V') (Conf V') ℂ} (h : p ∈ graph φ V V') :
    trace (rhoA (Λ := V) 1 * p.1) = trace (rhoA (Λ := V') 1 * p.2) := by
  have h' : p ∈ Submodule.span ℂ ((Submonoid.closure (Set.range fun l : V × Spin × Bool => (letV V ((l.1 : Site d n), l.2), letV V' (φ l.1, l.2)))
      : Submonoid (Matrix (Conf V) (Conf V) ℂ × Matrix (Conf V') (Conf V') ℂ)) : Set _) := by
    rw [← Algebra.adjoin_eq_span]; exact h
  refine Submodule.span_induction (p := fun p _ => trace (rhoA (Λ := V) 1 * p.1) = trace (rhoA (Λ := V') 1 * p.2)) ?_ ?_ ?_ ?_ h'
  · intro x hx
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
    obtain ⟨w, hw, e⟩ : ∃ w : List (Letter d n), (∀ a ∈ w, a.1 ∈ V) ∧ l.prod = (wordV V w, wordV V' (mapW φ w)) := by
      clear hx
      induction l with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons a l ih =>
        obtain ⟨w, hw, e⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
        obtain ⟨⟨x, sb⟩, hx⟩ := hl a List.mem_cons_self
        refine ⟨((x : Site d n), sb) :: w, ?_, ?_⟩
        · intro a ha
          rcases List.mem_cons.1 ha with rfl | ha
          · exact x.2
          · exact hw a ha
        · rw [List.prod_cons, e, ← hx, Prod.mk_mul_mk, wordV_cons]
          rw [show mapW φ (((x : Site d n), sb) :: w) = (φ x, sb) :: mapW φ w from rfl, wordV_cons]
    rw [e]
    exact mA_map one_pos hφ V V' w.length w le_rfl hw fun a ha => hV _ (hw a ha)
  · simp
  · intro a b _ _ ha hb; simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, trace_add, ha, hb]
  · intro r a _ ha; simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mul_smul, trace_smul, ha]

theorem rhoA_one (V : Finset (Site d n)) : rhoA (Λ := V) 1 = (((1 + 1 : ℝ) ^ (2 * Fintype.card V))⁻¹ : ℝ) • 1 := by
  rw [rhoA, dq]; simp

theorem graph_unique {φ : Site d n → Site d n} (hφ : Function.Injective φ) {V V' : Finset (Site d n)} (hV : ∀ x ∈ V, φ x ∈ V')
    {A : Matrix (Conf V) (Conf V) ℂ} {B B' : Matrix (Conf V') (Conf V') ℂ} (h : (A, B) ∈ graph φ V V') (h' : (A, B') ∈ graph φ V V') : B = B' := by
  have h0 : ((0 : Matrix (Conf V) (Conf V) ℂ), B - B') ∈ graph φ V V' := by simpa using sub_mem h h'
  have h1 := mul_mem (graph_star h0) h0
  have h2 := graph_trace hφ hV h1
  simp only [Prod.mk_mul_mk, Matrix.mul_zero, trace_zero] at h2
  rw [rhoA_one, smul_mul_assoc, Matrix.one_mul, trace_smul] at h2
  have h3 : trace ((B - B')ᴴ * (B - B')) = 0 := by
    rcases smul_eq_zero.1 h2.symm with h | h
    · exact absurd h (by positivity)
    · exact h
  exact sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1 h3)

theorem graph_total (φ : Site d n → Site d n) (V V' : Finset (Site d n)) (A : Matrix (Conf V) (Conf V) ℂ) : ∃ B, (A, B) ∈ graph φ V V' := by
  have h : A ∈ polys V := by rw [letters_top]; exact Algebra.mem_top
  refine Algebra.adjoin_induction (p := fun A _ => ∃ B, (A, B) ∈ graph φ V V') ?_ ?_ ?_ ?_ h
  · rintro _ ⟨⟨x, s, b⟩, rfl⟩
    refine ⟨letV V' (φ x, s, b), ?_⟩
    have := graph_letter (φ := φ) (V' := V') (V := V) ((x : Site d n), s, b) x.2
    rwa [letV_coe (V := V) (l := ((x : Site d n), s, b)) x.2] at this
  · intro r; exact ⟨algebraMap ℂ _ r, Subalgebra.algebraMap_mem (graph φ V V') r⟩
  · rintro a b _ _ ⟨B, hB⟩ ⟨B', hB'⟩; exact ⟨B + B', add_mem hB hB'⟩
  · rintro a b _ _ ⟨B, hB⟩ ⟨B', hB'⟩; exact ⟨B * B', mul_mem hB hB'⟩

/-- **The embedding of the operators of `V` into those of `V'`.** -/
theorem exists_embed {φ : Site d n → Site d n} (hφ : Function.Injective φ) {V V' : Finset (Site d n)} (hV : ∀ x ∈ V, φ x ∈ V') :
    ∃ ι : Matrix (Conf V) (Conf V) ℂ →ₐ[ℂ] Matrix (Conf V') (Conf V') ℂ, ∀ A, (A, ι A) ∈ graph φ V V' := by
  choose f hf using graph_total φ V V'
  have u : ∀ {A B}, (A, B) ∈ graph φ V V' → f A = B := fun h => graph_unique hφ hV (hf _) h
  exact ⟨{ toFun := f, map_one' := u (one_mem _), map_mul' := fun A B => u (mul_mem (hf A) (hf B)), map_zero' := u (zero_mem _),
           map_add' := fun A B => u (add_mem (hf A) (hf B)), commutes' := fun r => u (Subalgebra.algebraMap_mem _ r) }, hf⟩

section Props
variable {φ : Site d n → Site d n} (hφ : Function.Injective φ) {V V' : Finset (Site d n)} (hV : ∀ x ∈ V, φ x ∈ V')
  {ι : Matrix (Conf V) (Conf V) ℂ →ₐ[ℂ] Matrix (Conf V') (Conf V') ℂ} (hι : ∀ A, (A, ι A) ∈ graph φ V V')

include hφ hV hι in
theorem embed_letter (l : Letter d n) (h : l.1 ∈ V) : ι (letV V l) = letV V' (φ l.1, l.2) := graph_unique hφ hV (hι _) (graph_letter l h)

include hφ hV hι in
theorem embed_word (w : List (Letter d n)) (h : ∀ l ∈ w, l.1 ∈ V) : ι (wordV V w) = wordV V' (mapW φ w) := graph_unique hφ hV (hι _) (graph_word w h)

include hφ hV hι in
theorem embed_star (A : Matrix (Conf V) (Conf V) ℂ) : ι Aᴴ = (ι A)ᴴ := graph_unique hφ hV (hι _) (graph_star (hι A))

include hι in
/-- What commutes with the letters of `φ(V)` commutes with the image of the embedding. -/
theorem embed_commute {Y : Matrix (Conf V') (Conf V') ℂ} (h : ∀ x ∈ V, ∀ s b, Commute (letV V' (φ x, s, b)) Y) (A : Matrix (Conf V) (Conf V) ℂ) :
    Commute (ι A) Y := by
  refine Algebra.adjoin_induction (p := fun p _ => Commute p.2 Y) ?_ ?_ ?_ ?_ (hι A)
  · rintro _ ⟨⟨x, s, b⟩, rfl⟩; exact h x x.2 s b
  · intro r; exact Algebra.commutes r Y
  · intro a b _ _ ha hb; exact ha.add_left hb
  · intro a b _ _ ha hb; exact ha.mul_left hb

end Props

end NoHallState
