/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Random clusters of the Potts model with a ghost, by counting colourings

`V` sites, `C` colours, `o` the favoured colour, `none : Option V` the ghost, whose colour is `o`. An edge joins two points of `Option V`.
For a set `A` of open edges `Hc A` is the set of the colourings that are constant along the edges of `A`. No clusters are counted: the sets `Hc A` are closed under
every pointwise operation of two colourings that fixes `o` (`Cl`), and this gives

* `card_eqs`: adding the condition "equal colours at `a` and `b`" divides the number of colourings by `|C|` or changes nothing;
* `states`: for three points only the five partitions occur;
* `fk_fkg`: positive association (`fkg` of Mathlib).
-/

open Finset Function

namespace Potts.FK

section closed
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- The colouring with the ghost. -/
def ex (o : C) (s : V → C) : Option V → C
  | none => o
  | some x => s x

/-- Closed under pointwise operations that fix `o`. -/
def Cl (o : C) (H : Finset (V → C)) : Prop :=
  (fun _ => o) ∈ H ∧ ∀ φ : C → C → C, φ o o = o → ∀ s ∈ H, ∀ t ∈ H, (fun x => φ (s x) (t x)) ∈ H

/-- The colourings of `H` with equal colours at `a` and `b`. -/
def eqs (o : C) (H : Finset (V → C)) (a b : Option V) : Finset (V → C) := H.filter fun s => ex o s a = ex o s b

/-- Always equal colours at `a` and `b`. -/
def Aw (o : C) (H : Finset (V → C)) (a b : Option V) : Prop := ∀ s ∈ H, ex o s a = ex o s b

variable {o : C} {H H' : Finset (V → C)} {a b c : Option V}

omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] in
theorem ex_map (φ : C → C → C) (hφ : φ o o = o) (s t : V → C) (a : Option V) : ex o (fun x => φ (s x) (t x)) a = φ (ex o s a) (ex o t a) := by
  cases a
  · exact hφ.symm
  · rfl

omit [Fintype V] [DecidableEq V] [Fintype C] in
theorem Cl.join (h : Cl o H) (a b : Option V) : Cl o (eqs o H a b) := by
  refine ⟨mem_filter.2 ⟨h.1, by cases a <;> cases b <;> rfl⟩, fun φ hφ s hs t ht => ?_⟩
  obtain ⟨hs1, hs2⟩ := mem_filter.1 hs
  obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
  refine mem_filter.2 ⟨h.2 φ hφ s hs1 t ht1, ?_⟩
  rw [ex_map φ hφ, ex_map φ hφ, hs2, ht2]

omit [Fintype V] [DecidableEq V] [Fintype C] in
theorem eqs_comm (H : Finset (V → C)) (a b : Option V) : eqs o H a b = eqs o H b a := filter_congr fun _ _ => eq_comm

omit [Fintype V] [DecidableEq V] [Fintype C] in
theorem Aw.eqs_eq (h : Aw o H a b) : eqs o H a b = H := filter_true_of_mem h

omit [Fintype V] [DecidableEq V] [Fintype C] in
theorem eqs_sub (H : Finset (V → C)) (a b : Option V) : eqs o H a b ⊆ H := filter_subset _ _

omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] in
theorem Cl.pos (h : Cl o H) : 0 < H.card := card_pos.2 ⟨_, h.1⟩

omit [Fintype V] in
/-- One condition divides the number of colourings by the number of colours. -/
theorem card_eqs (h : Cl o H) (hab : ¬ Aw o H a b) : Fintype.card C * (eqs o H a b).card = H.card := by
  unfold Aw at hab
  push Not at hab
  obtain ⟨t, ht, hne⟩ := hab
  have key : ∀ a b : Option V, ex o t a ≠ ex o t b → ex o t a ≠ o → Fintype.card C * (eqs o H a b).card = H.card := by
    intro a b hne ha
    have hq : NeZero (Fintype.card C) := ⟨(Fintype.card_pos_iff.2 ⟨o⟩).ne'⟩
    let e : C ≃ ZMod (Fintype.card C) := Fintype.equivOfCardEq (ZMod.card _).symm
    let φ : ZMod (Fintype.card C) → C → C → C := fun l u v => if v = ex o t a then e.symm (e u + l) else u
    have hφ : ∀ l, φ l o o = o := fun l => if_neg (Ne.symm ha)
    let F : ZMod (Fintype.card C) → (V → C) → V → C := fun l r x => φ l (r x) (t x)
    have Fa : ∀ l r, ex o (F l r) a = e.symm (e (ex o r a) + l) := fun l r => (ex_map (φ l) (hφ l) r t a).trans (if_pos rfl)
    have Fb : ∀ l r, ex o (F l r) b = ex o r b := fun l r => (ex_map (φ l) (hφ l) r t b).trans (if_neg (Ne.symm hne))
    have Fm : ∀ l, ∀ r ∈ H, F l r ∈ H := fun l r hr => h.2 (φ l) (hφ l) r hr t ht
    have FF : ∀ l l' r, F l (F l' r) = F (l' + l) r := fun l l' r => by
      funext x
      show φ l (φ l' (r x) (t x)) (t x) = φ (l' + l) (r x) (t x)
      simp only [φ]
      split_ifs
      · rw [Equiv.apply_symm_apply, add_assoc]
      · rfl
    have F0 : ∀ r, F 0 r = r := fun r => by
      funext x
      show φ 0 (r x) (t x) = r x
      simp only [φ]
      split_ifs
      · rw [add_zero, Equiv.symm_apply_apply]
      · rfl
    have h1 : ((univ : Finset (ZMod (Fintype.card C))) ×ˢ eqs o H a b).card = H.card := by
      refine card_nbij' (fun p => F p.1 p.2) (fun r => (e (ex o r a) - e (ex o r b), F (e (ex o r b) - e (ex o r a)) r)) ?_ ?_ ?_ ?_
      · intro p hp
        exact mem_coe.2 (Fm _ _ (mem_filter.1 (mem_product.1 (mem_coe.1 hp)).2).1)
      · intro r hr
        refine mem_coe.2 (mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨Fm _ _ (mem_coe.1 hr), ?_⟩⟩)
        show ex o (F _ r) a = ex o (F _ r) b
        rw [Fa, Fb, add_sub_cancel, Equiv.symm_apply_apply]
      · intro p hp
        have hp2 := (mem_filter.1 (mem_product.1 (mem_coe.1 hp)).2).2
        show (e (ex o (F p.1 p.2) a) - e (ex o (F p.1 p.2) b), F (e (ex o (F p.1 p.2) b) - e (ex o (F p.1 p.2) a)) (F p.1 p.2)) = p
        rw [Fa, Fb, hp2, Equiv.apply_symm_apply, FF]
        have e1 : e (ex o p.2 b) + p.1 - e (ex o p.2 b) = p.1 := by abel
        have e2 : p.1 + (e (ex o p.2 b) - (e (ex o p.2 b) + p.1)) = 0 := by abel
        rw [e1, e2, F0]
      · intro r _
        show F (e (ex o r a) - e (ex o r b)) (F (e (ex o r b) - e (ex o r a)) r) = r
        rw [FF]
        have e2 : e (ex o r b) - e (ex o r a) + (e (ex o r a) - e (ex o r b)) = 0 := by abel
        rw [e2, F0]
    rw [card_product, card_univ, ZMod.card] at h1
    exact h1
  by_cases ha : ex o t a = o
  · rw [eqs_comm]; exact key b a hne.symm fun hb => hne (ha.trans hb.symm)
  · exact key a b hne ha

omit [Fintype V] [DecidableEq V] [Fintype C] in
/-- If `c` is separated from `a` and from `b`, it is still separated from them after `a` and `b` are joined. -/
theorem sep3 (h : Cl o H) (h1 : ¬ Aw o H c a) (h2 : ¬ Aw o H c b) : ¬ Aw o (eqs o H a b) a c := by
  unfold Aw at h1 h2
  push Not at h1 h2
  obtain ⟨t1, m1, n1⟩ := h1
  obtain ⟨t2, m2, n2⟩ := h2
  obtain ⟨g, hg⟩ : ∃ g : C, g ≠ o := by
    by_contra hc; push Not at hc; exact n1 ((hc _).trans (hc _).symm)
  intro hall
  by_cases hu : ex o t1 c = o ∧ ex o t2 c = o
  · let φ : C → C → C := fun x y => if x = o ∧ y = o then o else g
    have hφ : φ o o = o := if_pos ⟨rfl, rfl⟩
    have m := h.2 φ hφ t1 m1 t2 m2
    have ea : ex o (fun x => φ (t1 x) (t2 x)) a = g := (ex_map φ hφ t1 t2 a).trans (if_neg fun hh => n1 (hu.1.trans hh.1.symm))
    have eb : ex o (fun x => φ (t1 x) (t2 x)) b = g := (ex_map φ hφ t1 t2 b).trans (if_neg fun hh => n2 (hu.2.trans hh.2.symm))
    have ec : ex o (fun x => φ (t1 x) (t2 x)) c = o := (ex_map φ hφ t1 t2 c).trans (if_pos hu)
    exact hg ((ea.symm.trans (hall _ (mem_filter.2 ⟨m, ea.trans eb.symm⟩))).trans ec)
  · let φ : C → C → C := fun x y => if x = ex o t1 c ∧ y = ex o t2 c then g else o
    have hφ : φ o o = o := if_neg fun hh => hu ⟨hh.1.symm, hh.2.symm⟩
    have m := h.2 φ hφ t1 m1 t2 m2
    have ea : ex o (fun x => φ (t1 x) (t2 x)) a = o := (ex_map φ hφ t1 t2 a).trans (if_neg fun hh => n1 hh.1.symm)
    have eb : ex o (fun x => φ (t1 x) (t2 x)) b = o := (ex_map φ hφ t1 t2 b).trans (if_neg fun hh => n2 hh.2.symm)
    have ec : ex o (fun x => φ (t1 x) (t2 x)) c = g := (ex_map φ hφ t1 t2 c).trans (if_pos ⟨rfl, rfl⟩)
    exact hg ((ec.symm.trans (hall _ (mem_filter.2 ⟨m, ea.trans eb.symm⟩)).symm).trans ea)

/-- The share of the colourings of `H` with equal colours at `a` and `b`. -/
noncomputable def ra (o : C) (H : Finset (V → C)) (a b : Option V) : ℝ := (eqs o H a b).card / H.card

omit [Fintype V] [DecidableEq V] [Fintype C] in
theorem ra_mul (h : Cl o H) (a b : Option V) : (H.card : ℝ) * ra o H a b = (eqs o H a b).card :=
  mul_div_cancel₀ _ (by exact_mod_cast h.pos.ne')

omit [Fintype V] [DecidableEq V] [Fintype C] in
theorem ra_one (h : Cl o H) (hab : Aw o H a b) : ra o H a b = 1 := by
  rw [ra, hab.eqs_eq]; exact div_self (by exact_mod_cast h.pos.ne')

omit [Fintype V] in
theorem ra_q (h : Cl o H) (hab : ¬ Aw o H a b) : ra o H a b = 1 / Fintype.card C := by
  have h1 := card_eqs h hab
  have h2 : (0 : ℝ) < H.card := by exact_mod_cast h.pos
  have h3 : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos_iff.2 ⟨o⟩
  rw [ra, div_eq_div_iff h2.ne' h3.ne', one_mul, mul_comm]
  exact_mod_cast h1

/-- The share of the colourings with three equal colours. -/
noncomputable def ra3 (o : C) (H : Finset (V → C)) (a b c : Option V) : ℝ := ra o H a b * ra o (eqs o H a b) a c

omit [Fintype V] in
/-- **Five partitions of three points.** Order: `(a, b)`, `(b, c)`, `(a, c)`, all three. -/
theorem states (h : Cl o H) (a b c : Option V) :
    (Aw o H a b ∧ Aw o H b c ∧ Aw o H a c ∧ ra o H a b = 1 ∧ ra o H b c = 1 ∧ ra o H a c = 1 ∧ ra3 o H a b c = 1) ∨
    (Aw o H a b ∧ ¬ Aw o H b c ∧ ¬ Aw o H a c ∧ ra o H a b = 1 ∧ ra o H b c = 1 / Fintype.card C ∧ ra o H a c = 1 / Fintype.card C
      ∧ ra3 o H a b c = 1 / Fintype.card C) ∨
    (¬ Aw o H a b ∧ Aw o H b c ∧ ¬ Aw o H a c ∧ ra o H a b = 1 / Fintype.card C ∧ ra o H b c = 1 ∧ ra o H a c = 1 / Fintype.card C
      ∧ ra3 o H a b c = 1 / Fintype.card C) ∨
    (¬ Aw o H a b ∧ ¬ Aw o H b c ∧ Aw o H a c ∧ ra o H a b = 1 / Fintype.card C ∧ ra o H b c = 1 / Fintype.card C ∧ ra o H a c = 1
      ∧ ra3 o H a b c = 1 / Fintype.card C) ∨
    (¬ Aw o H a b ∧ ¬ Aw o H b c ∧ ¬ Aw o H a c ∧ ra o H a b = 1 / Fintype.card C ∧ ra o H b c = 1 / Fintype.card C ∧ ra o H a c = 1 / Fintype.card C
      ∧ ra3 o H a b c = 1 / Fintype.card C * (1 / Fintype.card C)) := by
  by_cases h1 : Aw o H a b <;> by_cases h2 : Aw o H b c <;> by_cases h3 : Aw o H a c
  · exact Or.inl ⟨h1, h2, h3, ra_one h h1, ra_one h h2, ra_one h h3, by rw [ra3, h1.eqs_eq, ra_one h h1, ra_one h h3, one_mul]⟩
  · exact absurd (fun s hs => (h1 s hs).trans (h2 s hs)) h3
  · exact absurd (fun s hs => (h1 s hs).symm.trans (h3 s hs)) h2
  · exact Or.inr (Or.inl ⟨h1, h2, h3, ra_one h h1, ra_q h h2, ra_q h h3, by rw [ra3, h1.eqs_eq, ra_one h h1, ra_q h h3, one_mul]⟩)
  · exact absurd (fun s hs => (h3 s hs).trans (h2 s hs).symm) h1
  · refine Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, ra_q h h1, ra_one h h2, ra_q h h3, ?_⟩))
    have h4 : Aw o (eqs o H a b) a c := fun s hs => (mem_filter.1 hs).2.trans (h2 s (mem_filter.1 hs).1)
    rw [ra3, ra_q h h1, ra_one (h.join a b) h4, mul_one]
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, ra_q h h1, ra_q h h2, ra_one h h3, ?_⟩)))
    have h4 : Aw o (eqs o H a b) a c := fun s hs => h3 s (mem_filter.1 hs).1
    rw [ra3, ra_q h h1, ra_one (h.join a b) h4, mul_one]
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, ra_q h h1, ra_q h h2, ra_q h h3, ?_⟩)))
    have h4 := sep3 h (a := a) (b := b) (c := c) (fun hh => h3 fun s hs => (hh s hs).symm) fun hh => h2 fun s hs => (hh s hs).symm
    rw [ra3, ra_q h h1, ra_q (h.join a b) h4]

omit [Fintype V] in
theorem ra_nonneg (o : C) (H : Finset (V → C)) (a b : Option V) : 0 ≤ ra o H a b := by unfold ra; positivity

omit [Fintype V] in
/-- More open edges, more pairs with equal colours. -/
theorem ra_mono (h : Cl o H) (h' : Cl o H') (hsub : H' ⊆ H) (a b : Option V) : ra o H a b ≤ ra o H' a b := by
  have hq : (1 : ℝ) ≤ Fintype.card C := by exact_mod_cast Fintype.card_pos_iff.2 ⟨o⟩
  by_cases h1 : Aw o H a b
  · rw [ra_one h h1, ra_one h' fun s hs => h1 s (hsub hs)]
  · rw [ra_q h h1]
    by_cases h2 : Aw o H' a b
    · rw [ra_one h' h2, div_le_one (by linarith)]; exact hq
    · rw [ra_q h' h2]
end closed

section clusters
variable {V C E : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
variable (o : C) (src tgt : E → Option V)

/-- The colourings that are constant along the edges of `A`. -/
def Hc (A : Finset E) : Finset (V → C) := univ.filter fun s => ∀ e ∈ A, ex o s (src e) = ex o s (tgt e)

theorem Hc_cl (A : Finset E) : Cl o (Hc (V := V) o src tgt A) := by
  refine ⟨mem_filter.2 ⟨mem_univ _, fun e _ => by cases src e <;> cases tgt e <;> rfl⟩, fun φ hφ s hs t ht => mem_filter.2 ⟨mem_univ _, fun e he => ?_⟩⟩
  rw [ex_map φ hφ, ex_map φ hφ, (mem_filter.1 hs).2 e he, (mem_filter.1 ht).2 e he]

theorem Hc_insert (e : E) (A : Finset E) : Hc (V := V) o src tgt (insert e A) = eqs o (Hc o src tgt A) (src e) (tgt e) := by
  ext s; simp only [Hc, eqs, mem_filter, mem_univ, true_and, forall_mem_insert]; exact and_comm

theorem Hc_anti {A B : Finset E} (h : A ⊆ B) : Hc (V := V) o src tgt B ⊆ Hc o src tgt A := fun _ hs =>
  mem_filter.2 ⟨mem_univ _, fun e he => (mem_filter.1 hs).2 e (h he)⟩

theorem super (D : Finset E) : ∀ A B : Finset E, A ⊆ B →
    ((Hc (V := V) o src tgt B).card : ℝ) * (Hc (V := V) o src tgt (A ∪ D)).card ≤ (Hc (V := V) o src tgt A).card * (Hc (V := V) o src tgt (B ∪ D)).card := by
  induction D using Finset.induction_on with
  | empty => intro A B _; rw [union_empty, union_empty, mul_comm]
  | insert e D _ ih =>
    intro A B hAB
    have h1 := ih A B hAB
    have cA := Hc_cl (V := V) o src tgt (A ∪ D)
    have cB := Hc_cl (V := V) o src tgt (B ∪ D)
    have h2 := ra_mono cA cB (Hc_anti o src tgt (union_subset_union_left hAB)) (src e) (tgt e)
    rw [union_insert, union_insert, Hc_insert, Hc_insert, ← ra_mul cA, ← ra_mul cB, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul h1 h2 (ra_nonneg _ _ _ _) (by positivity)

/-- The weight of a colouring. -/
noncomputable def Gs (j : E → ℝ) (s : V → C) : ℝ := ∏ e, (1 + j e * if ex o s (src e) = ex o s (tgt e) then 1 else 0)

/-- The weight of a set of open edges. -/
noncomputable def mu (j : E → ℝ) (A : Finset E) : ℝ := (∏ e ∈ A, j e) * (Hc (V := V) o src tgt A).card

variable {j : E → ℝ}

theorem mu_nonneg (hj : ∀ e, 0 ≤ j e) (A : Finset E) : 0 ≤ mu (V := V) o src tgt j A := mul_nonneg (prod_nonneg fun e _ => hj e) (Nat.cast_nonneg _)

/-- **Expansion in open edges.** -/
theorem expand (j : E → ℝ) (F : (V → C) → ℝ) :
    ∑ s, Gs o src tgt j s * F s = ∑ A : Finset E, (∏ e ∈ A, j e) * ∑ s ∈ Hc (V := V) o src tgt A, F s := by
  have h : ∀ s : V → C, Gs o src tgt j s = ∑ A : Finset E, (∏ e ∈ A, j e) * if s ∈ Hc (V := V) o src tgt A then 1 else 0 := fun s => by
    rw [Gs, Finset.prod_one_add, powerset_univ]
    refine sum_congr rfl fun A _ => ?_
    rw [prod_mul_distrib]
    refine congrArg _ ?_
    by_cases hs : s ∈ Hc (V := V) o src tgt A
    · rw [if_pos hs]; exact prod_eq_one fun e he => if_pos ((mem_filter.1 hs).2 e he)
    · rw [if_neg hs]
      obtain ⟨e, he, hne⟩ : ∃ e ∈ A, ¬ ex o s (src e) = ex o s (tgt e) := by
        by_contra hc; push Not at hc; exact hs (mem_filter.2 ⟨mem_univ _, hc⟩)
      exact prod_eq_zero he (if_neg hne)
  simp only [h, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_sum, ← sum_filter_add_sum_filter_not univ (fun s => s ∈ Hc (V := V) o src tgt A)]
  have h1 : ∑ s ∈ univ.filter (fun s => s ∉ Hc (V := V) o src tgt A), (∏ e ∈ A, j e) * (if s ∈ Hc (V := V) o src tgt A then 1 else 0) * F s = 0 :=
    sum_eq_zero fun s hs => by rw [if_neg (mem_filter.1 hs).2]; ring
  rw [h1, add_zero, filter_mem_eq_inter, univ_inter]
  exact sum_congr rfl fun s hs => by rw [if_pos hs]; ring

/-- **Positive association.** -/
theorem fk_fkg (hj : ∀ e, 0 ≤ j e) {f g : Finset E → ℝ} (hf0 : ∀ A, 0 ≤ f A) (hg0 : ∀ A, 0 ≤ g A) (hf : Monotone f) (hg : Monotone g) :
    (∑ A, mu (V := V) o src tgt j A * f A) * ∑ A, mu (V := V) o src tgt j A * g A
      ≤ (∑ A, mu (V := V) o src tgt j A) * ∑ A, mu (V := V) o src tgt j A * (f A * g A) := by
  refine fkg (μ := mu (V := V) o src tgt j) (f := f) (g := g) (fun A => mu_nonneg o src tgt hj A) hf0 hg0 hf hg fun A B => ?_
  have h1 := super (V := V) o src tgt B (A ∩ B) A inter_subset_left
  rw [union_eq_right.2 (inter_subset_right : A ∩ B ⊆ B)] at h1
  have h2 : (∏ e ∈ A ∪ B, j e) * ∏ e ∈ A ∩ B, j e = (∏ e ∈ A, j e) * ∏ e ∈ B, j e := prod_union_inter
  show mu o src tgt j A * mu o src tgt j B ≤ mu o src tgt j (A ∩ B) * mu o src tgt j (A ∪ B)
  unfold mu
  calc (∏ e ∈ A, j e) * ((Hc (V := V) o src tgt A).card : ℝ) * ((∏ e ∈ B, j e) * (Hc (V := V) o src tgt B).card)
      = ((∏ e ∈ A, j e) * ∏ e ∈ B, j e) * (((Hc (V := V) o src tgt A).card : ℝ) * (Hc (V := V) o src tgt B).card) := by ring
    _ ≤ ((∏ e ∈ A, j e) * ∏ e ∈ B, j e) * (((Hc (V := V) o src tgt (A ∩ B)).card : ℝ) * (Hc (V := V) o src tgt (A ∪ B)).card) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (prod_nonneg fun e _ => hj e) (prod_nonneg fun e _ => hj e))
    _ = _ := by rw [← h2]; ring
end clusters

end Potts.FK
