import Heat.Kernel
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# From words to traces, for one group of spins

`ten A` is the tensor product of the matrices `A x` over the vertices. `Ψ S` sends the variable `X_x` to the matrix `S x` at the vertex `x`; it is an algebra
homomorphism from the commutative polynomials. `vert T₁ T₂ M` is the trace of one vertex with `M (k, a)` letters `T_a` at the time step `k`.
`words`: the sum over all words on the bonds of product kernels is the trace of an ordered product of polynomials in the spins.
-/

open Finset Matrix

namespace Heat

section Ten
variable {V s : Type} [Fintype V] [DecidableEq V] [Fintype s] [DecidableEq s]

/-- Tensor product over the vertices. -/
def ten (A : V → Matrix s s ℂ) : Matrix (V → s) (V → s) ℂ := fun η ζ => ∏ x, A x (η x) (ζ x)

theorem ten_mul (A B : V → Matrix s s ℂ) : ten A * ten B = ten (A * B) := by
  ext m n
  rw [Matrix.mul_apply]; unfold ten; simp only [← prod_mul_distrib, Pi.mul_apply, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem ten_one : ten (1 : V → Matrix s s ℂ) = 1 := by
  ext m n; unfold ten; simp only [Pi.one_apply, Matrix.one_apply]; rw [Finset.prod_ite_zero]; simp [funext_iff]

theorem ten_trace (A : V → Matrix s s ℂ) : (ten A).trace = ∏ x, (A x).trace := by
  unfold Matrix.trace
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]; rfl

/-- `ten` as a homomorphism. -/
def tenHom : (V → Matrix s s ℂ) →* Matrix (V → s) (V → s) ℂ where
  toFun := ten
  map_one' := ten_one
  map_mul' A B := (ten_mul A B).symm

theorem site_ten (x : V) (A : Matrix s s ℂ) : site x A = ten fun y => if y = x then A else 1 := by
  ext η ζ
  have key : ∏ y, (if y = x then A else (1 : Matrix s s ℂ)) (η y) (ζ y) = A (η x) (ζ x) * (if ∀ y ∈ univ.erase x, η y = ζ y then 1 else 0) := by
    have h0 : (if ∀ y ∈ univ.erase x, η y = ζ y then (1 : ℂ) else 0) = ∏ y ∈ univ.erase x, if η y = ζ y then 1 else 0 := by
      rw [Finset.prod_ite_zero]; simp
    rw [← mul_prod_erase univ (fun y => (if y = x then A else (1 : Matrix s s ℂ)) (η y) (ζ y)) (mem_univ x), h0]
    congr 1
    · simp
    · refine prod_congr rfl fun y hy => ?_
      rw [if_neg (ne_of_mem_erase hy), Matrix.one_apply]
  change (if ∀ y, y ≠ x → η y = ζ y then A (η x) (ζ x) else 0) = ∏ y, (if y = x then A else (1 : Matrix s s ℂ)) (η y) (ζ y)
  rw [key]; simp only [mem_erase, mem_univ, and_true]; split_ifs <;> simp

/-- The monomials. -/
def monHom (S : V → Matrix s s ℂ) : Multiplicative (V →₀ ℕ) →* Matrix (V → s) (V → s) ℂ where
  toFun m := ten fun x => S x ^ (m.toAdd x)
  map_one' := by rw [← ten_one]; congr 1
  map_mul' m m' := by rw [ten_mul]; congr 1; funext x; simp [pow_add]

/-- The variable `X_x` becomes the matrix `S x` at the vertex `x`. -/
noncomputable def Ψ (S : V → Matrix s s ℂ) : MvPolynomial V ℂ →ₐ[ℂ] Matrix (V → s) (V → s) ℂ :=
  AddMonoidAlgebra.lift ℂ (Matrix (V → s) (V → s) ℂ) (V →₀ ℕ) (monHom S)

theorem Ψ_mon (S : V → Matrix s s ℂ) (m : V →₀ ℕ) : Ψ S (MvPolynomial.monomial m 1) = ten fun x => S x ^ m x := by
  have : Ψ S (MvPolynomial.monomial m 1) = (1 : ℂ) • monHom S (Multiplicative.ofAdd m) := AddMonoidAlgebra.lift_single _ _ _
  rw [this, one_smul]; rfl

theorem Ψ_X (S : V → Matrix s s ℂ) (x : V) : Ψ S (MvPolynomial.X x) = site x (S x) := by
  unfold MvPolynomial.X; rw [Ψ_mon, site_ten]; congr 1; funext y
  by_cases h : y = x
  · subst h; simp
  · simp [h, Finsupp.single_eq_of_ne h]

theorem Ψ_prod (S : V → Matrix s s ℂ) (M : V → ℕ) : Ψ S (∏ x, MvPolynomial.X x ^ M x) = ten fun x => S x ^ M x := by
  have : ∏ x, (MvPolynomial.X x : MvPolynomial V ℂ) ^ M x = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm M) 1 := by
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]; rfl
  rw [this, Ψ_mon]; rfl

end Ten

/-! ### Ordered products -/

/-- The ordered product over the time steps. -/
def ord {A : Type} [Monoid A] {n : ℕ} (f : Fin n → A) : A := (List.ofFn f).prod

theorem ord_succ {A : Type} [Monoid A] {n : ℕ} (f : Fin (n + 1) → A) : ord f = f 0 * ord fun k => f k.succ := by
  unfold ord; rw [List.ofFn_succ, List.prod_cons]

theorem ord_sum {A : Type} [Semiring A] {E : Type} [Fintype E] : ∀ {n : ℕ} (G : Fin n → E → A), ∑ σ : Fin n → E, ord (fun k => G k (σ k)) = ord fun k => ∑ a, G k a
  | 0, G => by simp [ord]
  | n + 1, G => by
    rw [← (Fin.consEquiv fun _ => E).sum_comp, Fintype.sum_prod_type, ord_succ, ← ord_sum, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun σ _ => ?_
    rw [ord_succ]; rfl

theorem ord_smul {A : Type} [Ring A] [Algebra ℂ A] : ∀ {n : ℕ} (c : Fin n → ℂ) (f : Fin n → A), ord (fun k => c k • f k) = (∏ k, c k) • ord f
  | 0, c, f => by simp [ord]
  | n + 1, c, f => by rw [ord_succ, ord_smul, ord_succ, Fin.prod_univ_succ, smul_mul_smul_comm]

/-! ### Half-edges of the torus -/
section Edges
variable {d L : ℕ} [NeZero L]

/-- The half-edges at a vertex. -/
abbrev Dir (d : ℕ) := Fin d × Bool

/-- Labels on half-edges are pairs of labels on bonds. -/
def halves (A : Type) : (Site d L → Dir d → A) ≃ (Bond d L → A × A) where
  toFun a b := (a b.1 (b.2, true), a (head b) (b.2, false))
  invFun ζ x c := if c.2 = true then (ζ (x, c.1)).1 else (ζ (x - ev c.1, c.1)).2
  left_inv a := by
    funext x ⟨i, e⟩; cases e
    · simp [head]
    · simp
  right_inv ζ := by
    funext ⟨x, i⟩; simp [head]

theorem prod_halves {M : Type} [CommMonoid M] (f : Site d L → Dir d → M) : ∏ x, ∏ c, f x c = ∏ b : Bond d L, f b.1 (b.2, true) * f (head b) (b.2, false) := by
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, prod_mul_distrib]
  congr 1
  rw [prod_comm, prod_comm (s := (univ : Finset (Site d L)))]
  refine prod_congr rfl fun i _ => ?_
  exact (Equiv.prod_comp (Equiv.addRight (ev i : Site d L)) fun x => f x (i, false)).symm

end Edges

/-! ### The main identity -/
section Main
variable {d L : ℕ} [NeZero L] {s : Type} [Fintype s] [DecidableEq s]

/-- The polynomial of a bond between `x` and `y` with the matrix `β`. -/
noncomputable def bf {V : Type} (β : M2) (x y : V) : MvPolynomial V ℂ :=
  ∑ a : Bool × Bool, MvPolynomial.C ((β a.1 a.2 : ℝ) : ℂ) * ((MvPolynomial.X x) ^ (if a.1 = true then 1 else 0) * (MvPolynomial.X y) ^ (if a.2 = true then 1 else 0))

theorem one_letter (β : Bond d L → M2) : ∑ a : Site d L → Dir d → Bool, MvPolynomial.C (∏ b : Bond d L, ((β b (a b.1 (b.2, true)) (a (head b) (b.2, false)) : ℝ) : ℂ))
      * ∏ x, MvPolynomial.X x ^ (∑ c, if a x c = true then 1 else 0) = ∏ b : Bond d L, bf (β b) b.1 (head b) := by
  unfold bf
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, ← (halves Bool).sum_comp]
  refine sum_congr rfl fun a _ => ?_
  rw [map_prod, prod_mul_distrib]; congr 1
  simp only [← prod_pow_eq_pow_sum]
  exact prod_halves fun x c => (MvPolynomial.X x : MvPolynomial (Site d L) ℂ) ^ (if a x c = true then 1 else 0)

/-- The letters of one group: a time step and the kind of the matrix. -/
abbrev Let (n : ℕ) := Fin n × Bool

/-- The number of bonds at the vertex that carry the letter `i`. -/
def cnt {n : ℕ} (σ : Dir d → Wd (Let n)) (i : Let n) : ℕ := ∑ c, if σ c i = true then 1 else 0

/-- The trace of one vertex. -/
noncomputable def vert {n : ℕ} (T₁ T₂ : Matrix s s ℂ) (M : Let n → ℕ) : ℂ := (ord fun k : Fin n => T₁ ^ M (k, true) * T₂ ^ M (k, false)).trace

/-- The time step `k` of the sum over words: first the matrices `T₁`, then `T₂`. -/
noncomputable def stepOp {n : ℕ} (T₁ T₂ : Site d L → Matrix s s ℂ) (β : Bond d L → Let n → M2) (k : Fin n) : Matrix (Site d L → s) (Site d L → s) ℂ :=
  Ψ T₁ (∏ b : Bond d L, bf (β b (k, true)) b.1 (head b)) * Ψ T₂ (∏ b : Bond d L, bf (β b (k, false)) b.1 (head b))

/-- Exchange of the order of the arguments. -/
def turnAround (n : ℕ) : (Fin n → Bool → Site d L → Dir d → Bool) ≃ (Site d L → Dir d → Wd (Let n)) where
  toFun τ x c i := τ i.1 i.2 x c
  invFun σ k a x c := σ x c (k, a)
  left_inv _ := rfl
  right_inv _ := rfl

theorem vert_prod {n : ℕ} (T₁ T₂ : Site d L → Matrix s s ℂ) (M : Site d L → Let n → ℕ) :
    ∏ x, vert (T₁ x) (T₂ x) (M x) = (ord fun k : Fin n => Ψ T₁ (∏ x, MvPolynomial.X x ^ M x (k, true)) * Ψ T₂ (∏ x, MvPolynomial.X x ^ M x (k, false))).trace := by
  have e : (ord fun k : Fin n => Ψ T₁ (∏ x, MvPolynomial.X x ^ M x (k, true)) * Ψ T₂ (∏ x, MvPolynomial.X x ^ M x (k, false)))
      = ten fun x => ord fun k : Fin n => T₁ x ^ M x (k, true) * T₂ x ^ M x (k, false) := by
    have h1 : (fun x => ord fun k : Fin n => T₁ x ^ M x (k, true) * T₂ x ^ M x (k, false))
        = (List.ofFn fun k : Fin n => fun x => T₁ x ^ M x (k, true) * T₂ x ^ M x (k, false)).prod := by
      funext x; rw [Pi.list_prod_apply, List.map_ofFn]; rfl
    have h2 := map_list_prod (tenHom (V := Site d L) (s := s)) (List.ofFn fun k : Fin n => fun x => T₁ x ^ M x (k, true) * T₂ x ^ M x (k, false))
    rw [List.map_ofFn] at h2
    rw [h1]; refine Eq.trans ?_ h2.symm
    unfold ord; congr 2; funext k
    rw [Ψ_prod, Ψ_prod, ten_mul]; rfl
  rw [e, ten_trace]; rfl

/-- One time step at fixed letters. -/
noncomputable def stepTerm {n : ℕ} (T₁ T₂ : Site d L → Matrix s s ℂ) (β : Bond d L → Let n → M2) (k : Fin n) (t : Bool → Site d L → Dir d → Bool) :
    Matrix (Site d L → s) (Site d L → s) ℂ :=
  Ψ T₁ (MvPolynomial.C (∏ b : Bond d L, ((β b (k, true) (t true b.1 (b.2, true)) (t true (head b) (b.2, false)) : ℝ) : ℂ))
      * ∏ x, MvPolynomial.X x ^ (∑ c, if t true x c = true then 1 else 0))
    * Ψ T₂ (MvPolynomial.C (∏ b : Bond d L, ((β b (k, false) (t false b.1 (b.2, true)) (t false (head b) (b.2, false)) : ℝ) : ℂ))
      * ∏ x, MvPolynomial.X x ^ (∑ c, if t false x c = true then 1 else 0))

/-- **Words to traces.** -/
theorem words {n : ℕ} (T₁ T₂ : Site d L → Matrix s s ℂ) (β : Bond d L → Let n → M2) :
    ∑ σ : Site d L → Dir d → Wd (Let n), (∏ x, vert (T₁ x) (T₂ x) (cnt (σ x))) *
      ∏ b : Bond d L, ((tens (β b) (σ b.1 (b.2, true)) (σ (head b) (b.2, false)) : ℝ) : ℂ) = (ord (stepOp T₁ T₂ β)).trace := by
  rw [← (turnAround n).sum_comp]
  have e : ∀ τ : Fin n → Bool → Site d L → Dir d → Bool, (∏ x, vert (T₁ x) (T₂ x) (cnt (turnAround n τ x))) *
      ∏ b : Bond d L, ((tens (β b) (turnAround n τ b.1 (b.2, true)) (turnAround n τ (head b) (b.2, false)) : ℝ) : ℂ)
      = (ord fun k => stepTerm T₁ T₂ β k (τ k)).trace := by
    intro τ
    rw [vert_prod]
    have h1 : ∏ b : Bond d L, ((tens (β b) (turnAround n τ b.1 (b.2, true)) (turnAround n τ (head b) (b.2, false)) : ℝ) : ℂ)
        = ∏ k : Fin n, ((∏ b : Bond d L, ((β b (k, true) (τ k true b.1 (b.2, true)) (τ k true (head b) (b.2, false)) : ℝ) : ℂ))
          * ∏ b : Bond d L, ((β b (k, false) (τ k false b.1 (b.2, true)) (τ k false (head b) (b.2, false)) : ℝ) : ℂ)) := by
      unfold tens
      simp only [Complex.ofReal_prod]
      rw [Finset.prod_comm, Fintype.prod_prod_type]
      exact prod_congr rfl fun k _ => by rw [Fintype.prod_bool]; rfl
    rw [h1, mul_comm, ← smul_eq_mul, ← Matrix.trace_smul, ← ord_smul]
    congr 2; funext k
    unfold stepTerm; simp only [← MvPolynomial.smul_eq_C_mul, map_smul, smul_mul_smul_comm]; rfl
  rw [sum_congr rfl fun τ _ => e τ, ← Matrix.trace_sum, ord_sum (stepTerm T₁ T₂ β)]
  congr 2; funext k; unfold stepTerm
  rw [← (Equiv.boolArrowEquivProd _).symm.sum_comp, Fintype.sum_prod_type]
  unfold stepOp
  rw [← one_letter, ← one_letter, map_sum, map_sum, sum_mul_sum, sum_comm]
  rfl

end Main

/-! ### The polynomials of the special kernels -/
section Special
variable {V : Type} (x y : V)
open MvPolynomial in
theorem bf_dg (a : ℝ) : bf (dg a) x y = 1 + C (a : ℂ) * (X x * X y) := by
  unfold bf; rw [Fintype.sum_prod_type]; simp [dg]; ring
open MvPolynomial in
theorem bf_uu : bf uu x y = (X x : MvPolynomial V ℂ) := by unfold bf; rw [Fintype.sum_prod_type]; simp [uu]
open MvPolynomial in
theorem bf_uuT : bf uuᵀ x y = (X y : MvPolynomial V ℂ) := by unfold bf; rw [Fintype.sum_prod_type]; simp [uu]
open MvPolynomial in
theorem bf_e0 : bf e0 x y = (1 : MvPolynomial V ℂ) := by unfold bf; rw [Fintype.sum_prod_type]; simp [e0]
open MvPolynomial in
theorem bf_e1 : bf e1 x y = (X x * X y : MvPolynomial V ℂ) := by unfold bf; rw [Fintype.sum_prod_type]; simp [e1]
theorem bf_zero : bf 0 x y = (0 : MvPolynomial V ℂ) := by unfold bf; simp
end Special

end Heat
