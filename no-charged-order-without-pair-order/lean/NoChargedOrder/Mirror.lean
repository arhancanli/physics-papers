/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoChargedOrder.Fock
import NoChargedOrder.Flow

/-!
# Positivity under the exchange of the spins (Lieb 1989, Kubo and Kishi 1990)

`Mir X`: `X = ∑ B_i ⊗ conj B_i`.  Products of such operators are such operators.  For real `u, v` this gives
`Tr (X (u ⊗ u)) ≥ 0` and `|Tr (X (u ⊗ v))|² ≤ Tr (X (u ⊗ u)) Tr (X (v ⊗ v))` (`Mir.mp`); the property `MP` is kept in limits.
A word in the pair operators with as many creation as annihilation operators is `w ⊗ w` with a real `w` (`word_eq`).
-/

open Matrix Finset
open scoped ComplexConjugate Kronecker ComplexOrder

namespace NoChargedOrder

variable {m : Type} [Fintype m] [DecidableEq m]

/-- `X = ∑ B_i ⊗ conj B_i`. -/
def Mir (X : Matrix (m × m) (m × m) ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (B : ι → Matrix m m ℂ), X = ∑ i, B i ⊗ₖ (B i).map conj

omit [Fintype m] in
theorem Mir.single (B : Matrix m m ℂ) : Mir (B ⊗ₖ B.map conj) := ⟨Unit, inferInstance, fun _ => B, by simp⟩

omit [Fintype m] in
theorem Mir.one : Mir (1 : Matrix (m × m) (m × m) ℂ) := by
  have := Mir.single (1 : Matrix m m ℂ)
  rwa [show (1 : Matrix m m ℂ).map conj = 1 from Matrix.map_one _ (map_zero _) (map_one _), one_kronecker_one] at this

omit [DecidableEq m] in
theorem Mir.mul {X Y : Matrix (m × m) (m × m) ℂ} (hX : Mir X) (hY : Mir Y) : Mir (X * Y) := by
  obtain ⟨ι, _, B, rfl⟩ := hX
  obtain ⟨κ, _, C, rfl⟩ := hY
  refine ⟨ι × κ, inferInstance, fun i => B i.1 * C i.2, ?_⟩
  rw [Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← mul_kronecker_mul, Matrix.map_mul]

theorem Mir.pow {X : Matrix (m × m) (m × m) ℂ} (hX : Mir X) (N : ℕ) : Mir (X ^ N) := by
  induction N with
  | zero => rw [pow_zero]; exact Mir.one
  | succ N ih => rw [pow_succ]; exact ih.mul hX

theorem Mir.list {ι : Type} (l : List ι) (X : ι → Matrix (m × m) (m × m) ℂ) (h : ∀ i, Mir (X i)) : Mir (l.map X).prod := by
  induction l with
  | nil => simpa using Mir.one
  | cons i l ih => simpa using (h i).mul ih

omit [Fintype m] in
theorem Mir.gate (L : Matrix m m ℂ) (hL : L.map conj = L) (κ : ℝ) (hκ : 0 ≤ κ) : Mir (1 + (κ : ℂ) • L ⊗ₖ L) := by
  refine ⟨Bool, inferInstance, fun b => if b then 1 else ((Real.sqrt κ : ℝ) : ℂ) • L, ?_⟩
  have h1 : (((Real.sqrt κ : ℝ) : ℂ) • L).map conj = ((Real.sqrt κ : ℝ) : ℂ) • L := by
    ext i j
    have := congrFun (congrFun hL i) j
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal] at this ⊢
    rw [this]
  have h2 : ((Real.sqrt κ : ℝ) : ℂ) * ((Real.sqrt κ : ℝ) : ℂ) = κ := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hκ]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
  rw [h1, show (1 : Matrix m m ℂ).map conj = 1 from Matrix.map_one _ (map_zero _) (map_one _), one_kronecker_one, smul_kronecker,
    kronecker_smul, smul_smul, h2]

/-- Positivity and Schwarz's inequality for real operators `u ⊗ v`. -/
def MP (E : Matrix (m × m) (m × m) ℂ) : Prop :=
  ∀ u v : Matrix m m ℂ, u.map conj = u → v.map conj = v → 0 ≤ trace (E * u ⊗ₖ u) ∧
    ‖trace (E * u ⊗ₖ v)‖ ^ 2 ≤ (trace (E * u ⊗ₖ u)).re * (trace (E * v ⊗ₖ v)).re

omit [DecidableEq m] in
theorem Mir.mp {X : Matrix (m × m) (m × m) ℂ} (hX : Mir X) : MP X := by
  obtain ⟨ι, _, B, rfl⟩ := hX
  have key : ∀ u v : Matrix m m ℂ, v.map conj = v →
      trace ((∑ i, B i ⊗ₖ (B i).map conj) * u ⊗ₖ v) = ∑ i, trace (B i * u) * conj (trace (B i * v)) := by
    intro u v hv
    rw [sum_mul, trace_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_kronecker_mul, trace_kronecker]
    congr 1
    nth_rewrite 1 [← hv]
    rw [← Matrix.map_mul]
    simp only [trace, diag_apply, map_apply, map_sum]
  have sq : ∀ u : Matrix m m ℂ, u.map conj = u →
      trace ((∑ i, B i ⊗ₖ (B i).map conj) * u ⊗ₖ u) = ((∑ i, ‖trace (B i * u)‖ ^ 2 : ℝ) : ℂ) := by
    intro u hu
    rw [key u u hu, Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  intro u v hu hv
  refine ⟨?_, ?_⟩
  · rw [sq u hu]; exact Complex.zero_le_real.2 (sum_nonneg fun i _ => sq_nonneg _)
  · rw [sq u hu, sq v hv, key u v hv, Complex.ofReal_re, Complex.ofReal_re]
    calc _ ≤ (∑ i, ‖trace (B i * u)‖ * ‖trace (B i * v)‖) ^ 2 := by
          gcongr
          refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
          rw [norm_mul, RCLike.norm_conj]
      _ ≤ _ := sum_mul_sq_le_sq_mul_sq _ _ _

/-- The property passes to limits. -/
theorem MP.lim {X : ℕ → Matrix (m × m) (m × m) ℂ} {E : Matrix (m × m) (m × m) ℂ} (h : ∀ᶠ N in Filter.atTop, MP (X N))
    (hlim : Filter.Tendsto X Filter.atTop (nhds E)) : MP E := by
  have tr : ∀ w, Filter.Tendsto (fun N => trace (X N * w)) Filter.atTop (nhds (trace (E * w))) := fun w =>
    ((continuous_id.matrix_mul continuous_const).matrix_trace.tendsto E).comp hlim
  intro u v hu hv
  refine ⟨ge_of_tendsto (tr _) (h.mono fun N hN => (hN u v hu hv).1), ?_⟩
  exact le_of_tendsto_of_tendsto ((tr _).norm.pow 2)
    (((Complex.continuous_re.tendsto _).comp (tr _)).mul ((Complex.continuous_re.tendsto _).comp (tr _)))
    (h.mono fun N hN => (hN u v hu hv).2)

/-! ### Words in the pair operators -/

section Words
variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-- A word: letters `(x, true)` for creation, `(x, false)` for annihilation. -/
abbrev Word (Λ : Type) := List (Λ × Bool)

/-- One kind of fermions. -/
def w1 (l : Word Λ) : Matrix (Finset Λ) (Finset Λ) ℂ := (l.map fun p => if p.2 then fc p.1 else fa p.1).prod

/-- Pairs of electrons. -/
def w2 (l : Word Λ) : Matrix (Conf Λ) (Conf Λ) ℂ := (l.map fun p => if p.2 then pc dE p.1 else pa cE p.1).prod

/-- The numbers of creation and annihilation operators. -/
def nc (l : Word Λ) : ℕ := (l.map fun p => if p.2 then 1 else 0).sum
def na (l : Word Λ) : ℕ := (l.map fun p => if p.2 then 0 else 1).sum

theorem w1_real (l : Word Λ) : (w1 l).map conj = w1 l := by
  induction l with
  | nil => exact Matrix.map_one _ (map_zero _) (map_one _)
  | cons p l ih =>
    rw [w1, List.map_cons, List.prod_cons, ← w1, Matrix.map_mul, ih]
    congr 1
    split_ifs
    · exact fc_real _
    · exact fa_real _

theorem pa_eq (x : Λ) : pa cE x = (par * fa x) ⊗ₖ fa x := by rw [pa, cE, cE, ← mul_kronecker_mul, mul_one]

theorem pc_eq (x : Λ) : pc dE x = -((par * fc x) ⊗ₖ fc x) := by
  rw [pc, dE_up, dE_dn, ← mul_kronecker_mul, one_mul, eq_neg_of_add_eq_zero_right (par_fc x)]
  ext i j; simp [kroneckerMap_apply]

/-- The exponent of the sign. -/
def ex : Word Λ → ℕ
  | [] => 0
  | p :: l => (if p.2 then 1 else 0) + l.length + ex l

theorem ex_eq (l : Word Λ) : 2 * ex l + l.length = 2 * nc l + l.length * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have : nc (p :: l) = (if p.2 then 1 else 0) + nc l := by simp [nc]
    rw [ex, this, List.length_cons]
    nlinarith

theorem len_eq (l : Word Λ) : nc l + na l = l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have h1 : nc (p :: l) = (if p.2 then 1 else 0) + nc l := by simp [nc]
    have h2 : na (p :: l) = (if p.2 then 0 else 1) + na l := by simp [na]
    rw [h1, h2, List.length_cons, ← ih]
    split_ifs <;> ring

theorem par_pow (l : ℕ) (a : Matrix (Finset Λ) (Finset Λ) ℂ) (h : par * a + a * par = 0) : a * par ^ l = (-1 : ℂ) ^ l • (par ^ l * a) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h1 : a * par = -(par * a) := eq_neg_of_add_eq_zero_right h
    rw [pow_succ par, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h1, mul_neg, ← mul_assoc, pow_succ, mul_smul]
    simp

theorem word_gen (l : Word Λ) : w2 l = (-1 : ℂ) ^ ex l • ((par ^ l.length * w1 l) ⊗ₖ w1 l) := by
  induction l with
  | nil => simp [w1, w2, ex, one_kronecker_one]
  | cons p l ih =>
    have key : ∀ a : Matrix (Finset Λ) (Finset Λ) ℂ, par * a + a * par = 0 → ((par * a) ⊗ₖ a) * ((par ^ l.length * w1 l) ⊗ₖ w1 l)
        = (-1 : ℂ) ^ l.length • ((par ^ (l.length + 1) * (a * w1 l)) ⊗ₖ (a * w1 l)) := by
      intro a ha
      rw [← mul_kronecker_mul, mul_assoc, ← mul_assoc a, par_pow _ a ha, smul_mul_assoc, mul_smul_comm, smul_kronecker, pow_succ']
      simp only [mul_assoc]
    rw [w2, List.map_cons, List.prod_cons, ← w2, w1, List.map_cons, List.prod_cons, ← w1, ih, ex, List.length_cons, mul_smul_comm]
    by_cases hp : p.2
    · simp only [hp, if_true]
      rw [pc_eq, neg_mul, key _ (par_fc p.1), pow_add (-1 : ℂ), pow_add (-1 : ℂ), mul_smul, mul_smul, smul_neg, smul_comm ((-1 : ℂ) ^ ex l)]
      simp
    · simp only [hp, Bool.false_eq_true, if_false]
      rw [pa_eq, key _ (par_fa p.1), pow_add (-1 : ℂ), pow_add (-1 : ℂ), mul_smul, mul_smul, smul_comm ((-1 : ℂ) ^ ex l)]
      simp

/-- **A balanced word in the pair operators is `w ⊗ w`.** -/
theorem word_eq (l : Word Λ) (h : nc l = na l) : w2 l = w1 l ⊗ₖ w1 l := by
  have h1 := len_eq l
  have h2 := ex_eq l
  have hl : l.length = 2 * nc l := by omega
  have he : ex l = 2 * (nc l * nc l) := by rw [hl] at h2; nlinarith
  rw [word_gen, he, hl, pow_mul (-1 : ℂ), pow_mul par]
  simp [sq, par_sq]

end Words

end NoChargedOrder
