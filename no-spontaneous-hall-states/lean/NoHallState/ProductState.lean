/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.Product

/-!
# The product state of the infinite lattice

`atomic d n q`: the means of all products of creation and annihilation operators follow from those of shorter products, so they do not depend on the finite
set and are invariant under translations.
-/

open Matrix Finset Filter Topology
open NormedSpace (exp)
open scoped ComplexConjugate ComplexOrder Kronecker

namespace NoHallState

variable {d n : ℕ}

/-- A letter as a matrix. -/
noncomputable def letV (V : Finset (Site d n)) (l : Letter d n) : Matrix (Conf V) (Conf V) ℂ := if l.2.2 then (cV V l.1 l.2.1)ᴴ else cV V l.1 l.2.1

theorem letV_coe {V : Finset (Site d n)} {l : Letter d n} (h : l.1 ∈ V) : letV V l = let1 (⟨l.1, h⟩ : V) l.2.1 l.2.2 := by
  rw [letV, let1, ← cV_coe]

theorem wordV_cons (V : Finset (Site d n)) (l : Letter d n) (w : List (Letter d n)) : wordV V (l :: w) = letV V l * wordV V w := by
  simp [wordV, letV]

/-- The anticommutator of two letters. -/
noncomputable def kap (l l' : Letter d n) : ℂ := if l.1 = l'.1 ∧ l.2.1 = l'.2.1 ∧ l.2.2 ≠ l'.2.2 then 1 else 0

theorem letV_anti {V : Finset (Site d n)} {l l' : Letter d n} (h : l.1 ∈ V) (h' : l'.1 ∈ V) :
    letV V l * letV V l' + letV V l' * letV V l = kap l l' • 1 := by
  rw [letV_coe h, letV_coe h', let1_anti, kap]
  simp only [Subtype.mk.injEq]
  split_ifs <;> simp

/-- The terms that appear when a letter is moved through a word: coefficients and shorter words. -/
noncomputable def terms (l : Letter d n) : List (Letter d n) → List (ℂ × List (Letter d n))
  | [] => []
  | l₁ :: w => ((-1) ^ w.length * kap l₁ l, w) :: (terms l w).map fun t => (t.1, l₁ :: t.2)

theorem terms_length (l : Letter d n) (w : List (Letter d n)) : ∀ t ∈ terms l w, t.2.length + 1 = w.length ∧ ∀ a ∈ t.2, a ∈ w := by
  induction w with
  | nil => intro t ht; simp [terms] at ht
  | cons l₁ w ih =>
    intro t ht
    rw [terms, List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | ⟨u, hu, rfl⟩
    · exact ⟨by simp, fun a ha => List.mem_cons_of_mem _ ha⟩
    · obtain ⟨h1, h2⟩ := ih u hu
      refine ⟨by simp only [List.length_cons]; omega, fun a ha => ?_⟩
      rcases List.mem_cons.1 ha with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h2 a h)

theorem word_move {V : Finset (Site d n)} {l : Letter d n} (hl : l.1 ∈ V) (w : List (Letter d n)) (hw : ∀ a ∈ w, a.1 ∈ V) :
    wordV V w * letV V l = (-1 : ℂ) ^ w.length • (letV V l * wordV V w) + ((terms l w).map fun t => t.1 • wordV V t.2).sum := by
  induction w with
  | nil => simp [terms, wordV]
  | cons l₁ w ih =>
    have h1 : l₁.1 ∈ V := hw l₁ List.mem_cons_self
    have a1 : letV V l₁ * letV V l = kap l₁ l • 1 - letV V l * letV V l₁ := eq_sub_of_add_eq (letV_anti h1 hl)
    rw [wordV_cons, Matrix.mul_assoc, ih fun a ha => hw a (List.mem_cons_of_mem _ ha), Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, a1,
      terms, List.map_cons, List.sum_cons, List.map_map, List.length_cons, pow_succ, Matrix.sub_mul, smul_sub, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    have : letV V l₁ * ((terms l w).map fun t => t.1 • wordV V t.2).sum
        = ((terms l w).map ((fun t => t.1 • wordV V t.2) ∘ fun t => (t.1, l₁ :: t.2))).sum := by
      rw [← List.sum_map_mul_left]; congr 1
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp, wordV_cons, Matrix.mul_smul]
    rw [this, mul_neg_one, neg_smul, Matrix.mul_assoc]; abel

theorem word_par (V : Finset (Site d n)) (w : List (Letter d n)) (hw : ∀ a ∈ w, a.1 ∈ V) :
    (par ⊗ₖ par) * wordV V w = (-1 : ℂ) ^ w.length • (wordV V w * (par ⊗ₖ par)) := by
  induction w with
  | nil => simp [wordV]
  | cons l w ih =>
    rw [wordV_cons, ← Matrix.mul_assoc, letV_coe (hw l List.mem_cons_self), let1_par, Matrix.neg_mul, Matrix.mul_assoc,
      ih fun a ha => hw a (List.mem_cons_of_mem _ ha), Matrix.mul_smul, List.length_cons, pow_succ, mul_neg_one, neg_smul, Matrix.mul_assoc]

/-- The mean of a word in the product state. -/
noncomputable def mA (q : ℝ) (V : Finset (Site d n)) (w : List (Letter d n)) : ℂ := trace (rhoA (Λ := V) q * wordV V w)

/-- The means of the product state are determined by shorter words. -/
theorem mA_rec {q : ℝ} {V : Finset (Site d n)} (l : Letter d n) (w : List (Letter d n)) (hl : l.1 ∈ V) (hw : ∀ a ∈ w, a.1 ∈ V) :
    (((if l.2.2 then 1 else q : ℝ) : ℂ) - ((if l.2.2 then q else 1 : ℝ) : ℂ) * (-1) ^ w.length) * mA q V (l :: w)
      = ((if l.2.2 then q else 1 : ℝ) : ℂ) * ((terms l w).map fun t => t.1 * mA q V t.2).sum := by
  have h1 := congrArg (fun X => trace (X * wordV V w)) (let1_rho q (⟨l.1, hl⟩ : V) l.2.1 l.2.2)
  simp only [← letV_coe hl, Matrix.smul_mul, trace_smul, smul_eq_mul] at h1
  have h2 : trace (letV V l * rhoA q * wordV V w) = (-1) ^ w.length * mA q V (l :: w) + ((terms l w).map fun t => t.1 * mA q V t.2).sum := by
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, word_move hl w hw, Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, smul_eq_mul, mA,
      wordV_cons]
    congr 1
    rw [← List.sum_map_mul_left, ← Matrix.traceAddMonoidHom_apply, map_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp [mA, Function.comp]
  rw [h2, Matrix.mul_assoc, ← wordV_cons, ← mA] at h1
  linear_combination h1

theorem mA_odd {q : ℝ} {V : Finset (Site d n)} (w : List (Letter d n)) (hw : ∀ a ∈ w, a.1 ∈ V) (ho : Odd w.length) : mA q V w = 0 := by
  have h1 : (par ⊗ₖ par : Matrix (Conf V) (Conf V) ℂ) * (par ⊗ₖ par) = 1 := by rw [← mul_kronecker_mul, par_sq, one_kronecker_one]
  have h2 : rhoA (Λ := V) q * (par ⊗ₖ par) = (par ⊗ₖ par) * rhoA q := by
    rw [rhoA, Matrix.smul_mul, Matrix.mul_smul, ← mul_kronecker_mul, ← mul_kronecker_mul, dq_par]
  have h3 : mA q V w = -mA q V w := by
    calc mA q V w = trace (rhoA q * ((par ⊗ₖ par) * (par ⊗ₖ par)) * wordV V w) := by rw [h1, Matrix.mul_one, mA]
      _ = trace (rhoA q * (par ⊗ₖ par) * ((par ⊗ₖ par) * wordV V w)) := by simp only [Matrix.mul_assoc]
      _ = -trace ((par ⊗ₖ par) * (rhoA q * wordV V w * (par ⊗ₖ par))) := by
          rw [word_par V w hw, ho.neg_one_pow, neg_one_smul, h2, Matrix.mul_neg, trace_neg]; simp only [Matrix.mul_assoc]
      _ = -mA q V w := by rw [trace_mul_comm, Matrix.mul_assoc, h1, Matrix.mul_one, mA]
  exact self_eq_neg.1 h3

theorem mA_nil {q : ℝ} (hq : 0 < q) (V : Finset (Site d n)) : mA q V [] = 1 := by simp [mA, wordV, rhoA_trace hq]

/-- A map of the sites, applied to a word. -/
def mapW (φ : Site d n → Site d n) (w : List (Letter d n)) : List (Letter d n) := w.map fun l => (φ l.1, l.2)

theorem terms_map {φ : Site d n → Site d n} (hφ : Function.Injective φ) (l : Letter d n) (w : List (Letter d n)) :
    terms (φ l.1, l.2) (mapW φ w) = (terms l w).map fun t => (t.1, mapW φ t.2) := by
  induction w with
  | nil => simp [terms, mapW]
  | cons l₁ w ih =>
    have e : mapW φ (l₁ :: w) = (φ l₁.1, l₁.2) :: mapW φ w := rfl
    rw [e, terms, ih, terms, List.map_cons, List.map_map, List.map_map]
    congr 1
    refine Prod.ext ?_ rfl
    simp only [mapW, List.length_map, kap, hφ.eq_iff]

/-- **The means do not depend on the finite set, and they are invariant under injective maps of the sites.** -/
theorem mA_map {q : ℝ} (hq : 0 < q) {φ : Site d n → Site d n} (hφ : Function.Injective φ) (V V' : Finset (Site d n)) (N : ℕ) :
    ∀ w : List (Letter d n), w.length ≤ N → (∀ a ∈ w, a.1 ∈ V) → (∀ a ∈ w, φ a.1 ∈ V') → mA q V w = mA q V' (mapW φ w) := by
  have hmem : ∀ w : List (Letter d n), (∀ a ∈ w, φ a.1 ∈ V') → ∀ a ∈ mapW φ w, a.1 ∈ V' := by
    intro w h a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact h b hb
  induction N with
  | zero =>
    intro w hN _ _
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hN)]
    rw [mA_nil hq]; exact (mA_nil hq V').symm
  | succ N ih =>
    intro w hN h1 h2
    rcases Nat.even_or_odd w.length with he | ho
    · cases w with
      | nil => rw [mA_nil hq]; exact (mA_nil hq V').symm
      | cons l w =>
        have hodd : Odd w.length := by rw [List.length_cons] at he; exact (Nat.even_add_one.1 he) |> Nat.not_even_iff_odd.1
        have r1 := mA_rec (q := q) l w (h1 l List.mem_cons_self) fun a ha => h1 a (List.mem_cons_of_mem _ ha)
        have r2 := mA_rec (q := q) (V := V') (φ l.1, l.2) (mapW φ w) (h2 l List.mem_cons_self) (hmem w fun a ha => h2 a (List.mem_cons_of_mem _ ha))
        have hlen : (mapW φ w).length = w.length := by simp [mapW]
        rw [terms_map hφ, List.map_map, hlen] at r2
        have hs : ((terms l w).map fun t => t.1 * mA q V t.2).sum
            = ((terms l w).map ((fun t : ℂ × List (Letter d n) => t.1 * mA q V' t.2) ∘ fun t => (t.1, mapW φ t.2))).sum := by
          congr 1
          refine List.map_congr_left fun t ht => ?_
          obtain ⟨t1, t2⟩ := terms_length l w t ht
          simp only [Function.comp]
          rw [ih t.2 (by rw [List.length_cons] at hN; omega) (fun a ha => h1 a (List.mem_cons_of_mem _ (t2 a ha)))
            fun a ha => h2 a (List.mem_cons_of_mem _ (t2 a ha))]
        rw [hs] at r1
        rw [hodd.neg_one_pow] at r1 r2
        have hne : ((if l.2.2 then 1 else q : ℝ) : ℂ) - ((if l.2.2 then q else 1 : ℝ) : ℂ) * (-1) ≠ 0 := by
          rw [mul_neg_one, sub_neg_eq_add, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
          split_ifs <;> positivity
        exact mul_left_cancel₀ hne (r1.trans r2.symm)
    · rw [mA_odd w h1 ho, mA_odd (mapW φ w) (hmem w h2) (by simpa [mapW] using ho)]

/-- **The product state.** -/
noncomputable def atomic (d n : ℕ) (q : ℝ) (hq : 0 < q) : LState d n where
  ρ V := rhoA (Λ := V) q
  pos V := by
    rw [rhoA_diag]
    refine PosSemidef.diagonal fun C => ?_
    exact Complex.zero_le_real.2 (by positivity)
  tr V := rhoA_trace hq
  cons V V' hV w hw := by
    have := mA_map hq (φ := id) Function.injective_id V V' w.length w le_rfl hw fun a ha => hV (hw a ha)
    rwa [show mapW id w = w by simp [mapW]] at this

theorem atomic_mean {q : ℝ} (hq : 0 < q) (w : List (Letter d n)) {V : Finset (Site d n)} (h : ∀ l ∈ w, l.1 ∈ V) :
    (atomic d n q hq).mean w = mA q V w := ((atomic d n q hq).mean_eq w h).symm

theorem atomic_periodic {q : ℝ} (hq : 0 < q) : (atomic d n q hq).Periodic := by
  refine ⟨1, one_pos, fun k w => ?_⟩
  have h1 : ∀ l ∈ w, l.1 ∈ supp w := fun l hl => by rw [supp, List.mem_toFinset]; exact List.mem_map_of_mem hl
  have h2 : ∀ l ∈ shiftWord (((1 : ℕ) : ℤ) • k) w, l.1 ∈ supp (shiftWord (((1 : ℕ) : ℤ) • k) w) := fun l hl => by
    rw [supp, List.mem_toFinset]; exact List.mem_map_of_mem hl
  rw [atomic_mean hq w h1, atomic_mean hq _ h2]
  refine (mA_map hq (shift_inj (((1 : ℕ) : ℤ) • k)) _ _ w.length w le_rfl h1 fun a ha => ?_).symm
  exact h2 (shift (((1 : ℕ) : ℤ) • k) a.1, a.2) (List.mem_map_of_mem (f := fun l : Letter d n => (shift (((1 : ℕ) : ℤ) • k) l.1, l.2)) ha)

theorem atomic_charge {q : ℝ} (hq : 0 < q) (x : Site d n) : (atomic d n q hq).bond x x = ((2 * q / (1 + q) : ℝ) : ℂ) := by
  have h : ∀ s, (atomic d n q hq).mean [(x, s, true), (x, s, false)] = ((q / (1 + q) : ℝ) : ℂ) := by
    intro s
    rw [atomic_mean hq _ (V := {x}) (by simp)]
    have r := mA_rec (q := q) (V := {x}) (x, s, true) [(x, s, false)] (by simp) (by simp)
    simp only [terms, kap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, mA_nil hq] at r
    simp at r
    have h1 : ((1 + q : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
    rw [Complex.ofReal_div, eq_div_iff h1, ← r]; push_cast; ring
  rw [LState.bond, sum_spin, h, h, ← Complex.ofReal_add]; congr 1; ring

end NoHallState
