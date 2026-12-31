/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Series
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Identity (3.2): two orientations of one multigraph are two independent currents

The edges on which two orientations of the same multigraph agree, and those on which they differ, are two independent currents. -/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical Nat

namespace RotatorCurrents

noncomputable section

variable {V E₀ : Type*} [Fintype V] [Fintype E₀] {src tgt : E₀ → V} {b : E₀ → ℝ}

/-- Charge of one oriented edge: `1` at the start, `-1` at the end. -/
def charge (src tgt : E₀ → V) (e : E₀) (t : Bool) : V → ℤ := if t then pt (tgt e) - pt (src e) else pt (src e) - pt (tgt e)

lemma charge_not (e : E₀) (t : Bool) : charge src tgt e (!t) = -charge src tgt e t := by cases t <;> simp [charge]

lemma div_eq_charge {n : ℕ} (f : Fin n → E₀) (a : Fin n → Bool) : div (posOf src tgt f) a = ∑ i, charge src tgt (f i) (a i) := by
  funext v
  rw [div, sum_filter, Fintype.sum_prod_type, Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  cases h : a i <;> simp [sg, out, posOf, h, charge, pt, eq_comm (a := v)] <;> split_ifs <;> ring

abbrev Alg (V : Type*) := AddMonoidAlgebra ℝ ((V → ℤ) × (V → ℤ))

lemma prod_single' {ι : Type*} (S : Finset ι) (d : ι → (V → ℤ) × (V → ℤ)) (c : ι → ℝ) :
    ∏ i ∈ S, (AddMonoidAlgebra.single (d i) (c i) : Alg V) = AddMonoidAlgebra.single (∑ i ∈ S, d i) (∏ i ∈ S, c i) := by
  induction S using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert i S hi ih => rw [prod_insert hi, sum_insert hi, prod_insert hi, ih, AddMonoidAlgebra.single_mul_single]

/-- The currents of the edges where the two orientations agree (`g = true`) and where they differ. -/
def part (src tgt : E₀ → V) {n : ℕ} (f : Fin n → E₀) (g a : Fin n → Bool) (t : Bool) : V → ℤ :=
  ∑ i, if g i = t then charge src tgt (f i) (a i) else 0

/-- Weighted number of multigraphs with `n` edges with two orientations. -/
lemma pairs_count {n : ℕ} (f : Fin n → E₀) (s₁ s₂ : V → ℤ) :
    (orient (posOf src tgt f) (s₁ + s₂)).card * (orient (posOf src tgt f) (s₁ - s₂)).card
      = (univ.filter fun q : (Fin n → Bool) × (Fin n → Bool) => part src tgt f q.1 q.2 true = s₁ ∧ part src tgt f q.1 q.2 false = s₂).card := by
  rw [← card_product]
  refine card_nbij' (fun q => (fun i => q.1 i == q.2 i, q.1)) (fun q => (q.2, fun i => if q.1 i then q.2 i else !q.2 i)) ?_ ?_ ?_ ?_
  · rintro ⟨a, a'⟩ hq
    simp only [coe_product, Set.mem_prod, mem_coe, mem_orient, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
    obtain ⟨h1, h2⟩ := hq
    have e1 : part src tgt f (fun i => a i == a' i) a true + part src tgt f (fun i => a i == a' i) a false = s₁ + s₂ := by
      rw [← h1, div_eq_charge, part, part, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      cases a i <;> cases a' i <;> simp
    have e2 : part src tgt f (fun i => a i == a' i) a true - part src tgt f (fun i => a i == a' i) a false = s₁ - s₂ := by
      rw [← h2, div_eq_charge, part, part, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      have := charge_not (src := src) (tgt := tgt) (f i) (a i)
      cases h3 : a i <;> cases h4 : a' i <;> simp [h3] at this ⊢ <;> simp [this]
    constructor <;> funext v <;> have e3 := congrFun e1 v <;> have e4 := congrFun e2 v <;> simp only [Pi.add_apply, Pi.sub_apply] at e3 e4 <;> omega
  · rintro ⟨g, a⟩ hq
    simp only [coe_product, Set.mem_prod, mem_coe, mem_orient, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
    obtain ⟨h1, h2⟩ := hq
    constructor
    · rw [← h1, ← h2, div_eq_charge, part, part, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      cases g i <;> simp
    · rw [← h1, ← h2, div_eq_charge, part, part, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      have := charge_not (src := src) (tgt := tgt) (f i) (a i)
      cases h3 : g i <;> simp [this]
  · rintro ⟨a, a'⟩ _
    refine Prod.ext rfl (funext fun i => ?_)
    simp only
    cases a i <;> cases a' i <;> rfl
  · rintro ⟨g, a⟩ _
    refine Prod.ext (funext fun i => ?_) rfl
    simp only
    cases g i <;> cases a i <;> rfl

/-- Weighted number of multigraphs with `n` edges and one orientation of divergence `s`. -/
def layer (src tgt : E₀ → V) (b : E₀ → ℝ) (n : ℕ) (s : V → ℤ) : ℝ := ∑ f : Fin n → E₀, (∏ i, b (f i) / 2) * ((orient (posOf src tgt f) s).card : ℝ)

/-- One letter: an oriented edge with its charge in the first (`t = true`) or in the second place. -/
def letter (src tgt : E₀ → V) (b : E₀ → ℝ) (t : Bool) : Alg V :=
  ∑ e, ∑ a : Bool, AddMonoidAlgebra.single (if t then (charge src tgt e a, 0) else (0, charge src tgt e a)) (b e / 2)

lemma letter_pow (t : Bool) (n : ℕ) : letter src tgt b t ^ n
    = ∑ f : Fin n → E₀, ∑ a : Fin n → Bool, AddMonoidAlgebra.single (if t then (div (posOf src tgt f) a, 0) else (0, div (posOf src tgt f) a)) (∏ i, b (f i) / 2) := by
  rw [letter, Fintype.sum_pow]
  refine sum_congr rfl fun f _ => ?_
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [prod_single', div_eq_charge]
  congr 1
  cases t <;> refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]

/-- A sum of a constant over an event; the ways to decide and to list do not matter. -/
lemma sum_ite_card {α R : Type*} [CommSemiring R] (I₁ I₂ : Fintype α) (p : α → Prop) (i₁ i₂ : DecidablePred p) (c : R) :
    (@Finset.sum α R _ (@univ α I₁) fun a => @ite _ (p a) (i₁ a) c 0) = c * ((@filter α p i₂ (@univ α I₂)).card : R) := by
  have h1 : I₁ = I₂ := Subsingleton.elim _ _
  have h2 : i₁ = i₂ := Subsingleton.elim _ _
  subst h1; subst h2
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

lemma letter_pow_true (n : ℕ) : letter src tgt b true ^ n = ∑ f : Fin n → E₀, ∑ a : Fin n → Bool,
    (AddMonoidAlgebra.single (div (posOf src tgt f) a, (0 : V → ℤ)) (∏ i, b (f i) / 2) : Alg V) := by
  rw [letter_pow]; rfl

lemma letter_pow_false (n : ℕ) : letter src tgt b false ^ n = ∑ f : Fin n → E₀, ∑ a : Fin n → Bool,
    (AddMonoidAlgebra.single ((0 : V → ℤ), div (posOf src tgt f) a) (∏ i, b (f i) / 2) : Alg V) := by
  rw [letter_pow]; rfl

lemma coeff_pair {α β : Type*} [Fintype α] [Fintype β] (d : α → V → ℤ) (d' : β → V → ℤ) (P Q : ℝ) (s₁ s₂ : V → ℤ) :
    ((∑ a, (AddMonoidAlgebra.single (d a, (0 : V → ℤ)) P : Alg V)) * ∑ a', (AddMonoidAlgebra.single ((0 : V → ℤ), d' a') Q : Alg V)).coeff (s₁, s₂)
      = (∑ a, if d a = s₁ then P else 0) * ∑ a', if d' a' = s₂ then Q else 0 := by
  rw [sum_mul_sum, sum_mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine sum_congr rfl fun a' _ => ?_
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases e1 : d a = s₁ <;> by_cases e2 : d' a' = s₂ <;> simp [e1, e2]

lemma coeff_mul (k m : ℕ) (s₁ s₂ : V → ℤ) :
    (letter src tgt b true ^ k * letter src tgt b false ^ m).coeff (s₁, s₂) = layer src tgt b k s₁ * layer src tgt b m s₂ := by
  have key : ∀ (f : Fin k → E₀) (g : Fin m → E₀),
      ((∑ a, (AddMonoidAlgebra.single (div (posOf src tgt f) a, (0 : V → ℤ)) (∏ i, b (f i) / 2) : Alg V))
        * ∑ a', (AddMonoidAlgebra.single ((0 : V → ℤ), div (posOf src tgt g) a') (∏ i, b (g i) / 2) : Alg V)).coeff (s₁, s₂)
      = ((∏ i, b (f i) / 2) * ((orient (posOf src tgt f) s₁).card : ℝ)) * ((∏ i, b (g i) / 2) * ((orient (posOf src tgt g) s₂).card : ℝ)) := fun f g => by
    rw [coeff_pair]
    congr 1
    · unfold orient; exact sum_ite_card _ _ _ _ _ _
    · unfold orient; exact sum_ite_card _ _ _ _ _ _
  rw [letter_pow_true, letter_pow_false, sum_mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, layer, layer, sum_mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact sum_congr rfl fun g _ => key f g

lemma letters_pow (n : ℕ) (s₁ s₂ : V → ℤ) : ((letter src tgt b true + letter src tgt b false) ^ n).coeff (s₁, s₂)
    = ∑ f : Fin n → E₀, (∏ i, b (f i) / 2) * (((orient (posOf src tgt f) (s₁ + s₂)).card : ℝ) * (orient (posOf src tgt f) (s₁ - s₂)).card) := by
  have h1 : letter src tgt b true + letter src tgt b false = ∑ e, ∑ q : Bool × Bool,
      (AddMonoidAlgebra.single (if q.1 then charge src tgt e q.2 else 0, if q.1 then 0 else charge src tgt e q.2) (b e / 2) : Alg V) := by
    rw [letter, letter, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp
  rw [h1, Fintype.sum_pow, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine sum_congr rfl fun f _ => ?_
  rw [Fintype.prod_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, ← Nat.cast_mul, pairs_count]
  rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)).symm]
  have h2 : ∀ q : (Fin n → Bool) × (Fin n → Bool),
      ((∏ i, (AddMonoidAlgebra.single (if (((Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)).symm q) i).1
          then charge src tgt (f i) (((Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)).symm q) i).2 else 0,
          if (((Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)).symm q) i).1 then 0
          else charge src tgt (f i) (((Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)).symm q) i).2) (b (f i) / 2) : Alg V))).coeff (s₁, s₂)
        = if part src tgt f q.1 q.2 true = s₁ ∧ part src tgt f q.1 q.2 false = s₂ then ∏ i, b (f i) / 2 else 0 := by
    rintro ⟨g, a⟩
    rw [prod_single', AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have e1 : (∑ i, (if g i then charge src tgt (f i) (a i) else 0, if g i then 0 else charge src tgt (f i) (a i)) : (V → ℤ) × (V → ℤ))
        = (part src tgt f g a true, part src tgt f g a false) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]; rfl
      · rw [Prod.snd_sum]; exact sum_congr rfl fun i _ => by cases g i <;> simp
    refine if_congr ?_ rfl rfl
    rw [← Prod.mk.injEq, ← e1]; rfl
  rw [sum_congr rfl fun q _ => h2 q, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- **Identity (3.2).** The sum over all multigraphs with two orientations of divergences `s₁ + s₂` and `s₁ - s₂` is the product `Z_{s₁} Z_{s₂}`. -/
theorem two_orientations (s₁ s₂ : V → ℤ) :
    total b (fun n f => ((orient (posOf src tgt f) (s₁ + s₂)).card : ℝ) * (orient (posOf src tgt f) (s₁ - s₂)).card)
      = Zc src tgt b s₁ * Zc src tgt b s₂ := by
  have h0 : ∀ (n : ℕ) (G : (Fin n → E₀) → ℝ), ∑ f : Fin n → E₀, wt b f * G f = (∑ f : Fin n → E₀, (∏ i, b (f i) / 2) * G f) / n ! := fun n G => by
    rw [sum_div]; exact sum_congr rfl fun f _ => by rw [wt]; ring
  have hs : ∀ s : V → ℤ, Summable fun n => ‖∑ f : Fin n → E₀, wt b f * ((orient (posOf src tgt f) s).card : ℝ)‖ := fun s => by
    have h := summable_total (b := b) fun _ f => orient_le (src := src) (tgt := tgt) f s
    simpa only [Real.norm_eq_abs] using h.abs
  rw [Zc, Zc, total, total, total, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hs s₁) (hs s₂)]
  refine tsum_congr fun n => ?_
  rw [h0, ← letters_pow, (Commute.all _ _).add_pow', AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, sum_div]
  refine sum_congr rfl fun km hkm => ?_
  have hk : km.1 + km.2 = n := mem_antidiagonal.1 hkm
  rw [h0, h0, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_mul, layer, layer, nsmul_eq_mul]
  subst hk
  have := Nat.add_choose_mul_factorial_mul_factorial km.1 km.2
  rw [← Nat.choose_symm_add] at this
  have h3 : (((km.1 + km.2).choose km.1 : ℕ) : ℝ) * km.1 ! * km.2 ! = (km.1 + km.2)! := by exact_mod_cast this
  rw [← h3]
  have : (((km.1 + km.2).choose km.1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  field_simp

end

end RotatorCurrents
