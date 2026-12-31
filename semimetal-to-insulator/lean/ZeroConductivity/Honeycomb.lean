/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Ward

/-!
# The Hubbard model on the honeycomb torus and its conductivity

Everything that is needed to read the main theorem.  The torus has `L × L` cells; the cell `(i, j)` has the A-site
`x = i l₁ + j l₂` and the B-site `x + δ₁`, where `l₁ = (3/2, √3/2)`, `l₂ = (3/2, -√3/2)`, `δ₁ = (1, 0)`,
`δ₂ = (-1/2, √3/2) = δ₁ - l₂`, `δ₃ = (-1/2, -√3/2) = δ₁ - l₁`.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder

namespace ZeroConductivity

/-- A site of the honeycomb torus: the sublattice (`true` for A) and the cell. -/
structure Site (L : ℕ) where
  sub : Bool
  i : ZMod L
  j : ZMod L

/-- The sites as triples. -/
def siteEquiv (L : ℕ) : Bool × ZMod L × ZMod L ≃ Site L where
  toFun p := ⟨p.1, p.2.1, p.2.2⟩
  invFun s := (s.sub, s.i, s.j)
  left_inv _ := rfl
  right_inv _ := rfl

variable {L : ℕ} [NeZero L]

instance : Fintype (Site L) := Fintype.ofEquiv _ (siteEquiv L)

/-- Some order of the sites; the order is needed only for the signs of the fermion operators. -/
noncomputable instance : LinearOrder (Site L) := LinearOrder.lift' (Fintype.equivFin (Site L)) (Equiv.injective _)

/-- The A-site of a cell. -/
def aS (p : ZMod L × ZMod L) : Site L := ⟨true, p.1, p.2⟩

/-- The three neighbours `x + δ₁`, `x + δ₂`, `x + δ₃` of the A-site `x` of the cell `p`. -/
def nb (p : ZMod L × ZMod L) : Fin 3 → Site L
  | 0 => ⟨false, p.1, p.2⟩
  | 1 => ⟨false, p.1, p.2 - 1⟩
  | 2 => ⟨false, p.1 - 1, p.2⟩

/-- The components of `δ₁`, `δ₂`, `δ₃`. -/
noncomputable def del : Fin 3 → Fin 2 → ℝ
  | 0 => ![1, 0]
  | 1 => ![-1 / 2, √3 / 2]
  | 2 => ![-1 / 2, -√3 / 2]

/-- Operators on the Fock space of all particle numbers. -/
abbrev Op (L : ℕ) [NeZero L] := Matrix (Conf (Site L)) (Conf (Site L)) ℂ

/-- **The Hamiltonian** `H = -t ∑_{x ∈ A} ∑_{k,s} (c*_{x,s} c_{x+δ_k,s} + h.c.) + (U/2) ∑_z (n_z - 1)²`. -/
noncomputable def ham (L : ℕ) [NeZero L] (t U : ℝ) : Op L :=
  -((t : ℂ) • ∑ p : ZMod L × ZMod L, ∑ k, bondD cE dE (aS p) (nb p k))
    + ((U / 2 : ℝ) : ℂ) • ∑ z, (num cE dE z - 1) * (num cE dE z - 1)

/-- **The current** `J_l = i e t ∑_{x,k,s} (δ_k)_l (c*_{x,s} c_{x+δ_k,s} - c*_{x+δ_k,s} c_{x,s})`. -/
noncomputable def curJ (L : ℕ) [NeZero L] (e t : ℝ) (l : Fin 2) : Op L :=
  (Complex.I * e * t) • ∑ p : ZMod L × ZMod L, ∑ k, ((del k l : ℝ) : ℂ) • (hop cE dE (aS p) (nb p k) - hop cE dE (nb p k) (aS p))

/-- The mean value `⟨X⟩` at the inverse temperature `β`. -/
noncomputable def mean {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (β : ℝ) (X : Matrix n n ℂ) : ℂ :=
  trace (NormedSpace.exp (β • -H) * X) / trace (NormedSpace.exp (β • -H))

/-- The correlation `⟨X(τ) Y⟩ = Tr (e^{-(β-τ)H} X e^{-τH} Y) / Tr e^{-βH}`. -/
noncomputable def corr {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (β τ : ℝ) (X Y : Matrix n n ℂ) : ℂ :=
  trace (NormedSpace.exp ((β - τ) • -H) * X * NormedSpace.exp (τ • -H) * Y) / trace (NormedSpace.exp (β • -H))

/-- `K_{lm}(p) = L⁻² ∫_0^β e^{ipτ} ⟨J_l(τ) J_m⟩ dτ`. -/
noncomputable def kub (L : ℕ) [NeZero L] (e t U β p : ℝ) (l m : Fin 2) : ℂ :=
  1 / (L : ℂ) ^ 2 * ∫ τ in (0 : ℝ)..β, Complex.exp (Complex.I * p * τ) * corr (ham L t U) β τ (curJ L e t l) (curJ L e t m)

/-- **The conductivity** (formula of Kubo) of the torus at the inverse temperature `β` and the frequency `p`:
`σ_{lm}(p) = -(2/(3√3)) (1/p) [K_{lm}(p) - (e² t / L²) ∑_{x,k} (δ_k)_l (δ_k)_m ⟨D_{x,k}⟩]`. -/
noncomputable def sigma (L : ℕ) [NeZero L] (e t U β p : ℝ) (l m : Fin 2) : ℂ :=
  -((2 / (3 * √3) : ℝ) : ℂ) * (1 / p) * (kub L e t U β p l m
    - (e ^ 2 * t : ℂ) / (L : ℂ) ^ 2 * ∑ q : ZMod L × ZMod L, ∑ k, ((del k l * del k m : ℝ) : ℂ)
      * mean (ham L t U) β (bondD cE dE (aS q) (nb q k)))

/-! ### The hopping matrix -/

/-- The bonds of the lattice as a function of two sites. -/
noncomputable def adj (x y : Site L) : ℝ := if x.sub then ∑ k, (if nb (x.i, x.j) k = y then 1 else 0) else 0

/-- The hopping matrix. -/
noncomputable def Kh (t : ℝ) (x y : Site L) : ℝ := t * (adj x y + adj y x)

theorem Kh_symm (t : ℝ) (x y : Site L) : Kh t x y = Kh t y x := by rw [Kh, Kh, add_comm]

theorem adj_nonneg (x y : Site L) : 0 ≤ adj x y := by
  unfold adj; split_ifs
  · exact sum_nonneg fun k _ => by split_ifs <;> norm_num
  · exact le_rfl

theorem Kh_nonneg {t : ℝ} (ht : 0 ≤ t) (x y : Site L) : 0 ≤ Kh t x y := mul_nonneg ht (add_nonneg (adj_nonneg _ _) (adj_nonneg _ _))

omit [NeZero L] in
theorem nb_sub (p : ZMod L × ZMod L) (k : Fin 3) : (nb p k).sub = false := by fin_cases k <;> rfl

/-- What a bond is. -/
theorem adj_ne {x y : Site L} (h : adj x y ≠ 0) : ∃ p k, x = aS p ∧ y = nb p k := by
  unfold adj at h
  split_ifs at h with hx
  · obtain ⟨k, _, hk⟩ := exists_ne_zero_of_sum_ne_zero h
    refine ⟨(x.i, x.j), k, ?_, ?_⟩
    · obtain ⟨s, i, j⟩ := x; simp only at hx; rw [hx]; rfl
    · by_contra e; exact hk (if_neg fun e' => e e'.symm)
  · exact absurd rfl h

theorem Kh_ne {t : ℝ} {x y : Site L} (h : Kh t x y ≠ 0) : (∃ p k, x = aS p ∧ y = nb p k) ∨ ∃ p k, y = aS p ∧ x = nb p k := by
  by_cases h1 : adj x y = 0
  · by_cases h2 : adj y x = 0
    · exact absurd (by rw [Kh, h1, h2]; ring) h
    · exact .inr (adj_ne h2)
  · exact .inl (adj_ne h1)

theorem Kh_self (t : ℝ) (x : Site L) : Kh t x x = 0 := by
  by_contra h
  rcases Kh_ne h with ⟨p, k, a, b⟩ | ⟨p, k, a, b⟩ <;>
  · have h1 := congrArg Site.sub a
    have h2 := congrArg Site.sub b
    rw [nb_sub] at h2
    rw [h1] at h2; exact Bool.noConfusion h2

/-- A sum over the sites. -/
theorem sum_site {M : Type*} [AddCommMonoid M] (f : Site L → M) :
    ∑ z, f z = ∑ p : ZMod L × ZMod L, f (aS p) + ∑ p : ZMod L × ZMod L, f ⟨false, p.1, p.2⟩ := by
  rw [← (siteEquiv L).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]; rfl

/-- A sum over the bonds. -/
theorem sum_adj {M : Type*} [AddCommGroup M] [Module ℂ M] (F : Site L → Site L → M) :
    ∑ x, ∑ y, ((adj x y : ℝ) : ℂ) • F x y = ∑ p : ZMod L × ZMod L, ∑ k, F (aS p) (nb p k) := by
  rw [sum_site, add_eq_left.2]
  · refine sum_congr rfl fun p _ => ?_
    have : ∀ y, ((adj (aS p) y : ℝ) : ℂ) • F (aS p) y = ∑ k, if nb p k = y then F (aS p) y else 0 := fun y => by
      rw [adj, if_pos (show (aS p).sub = true from rfl)]
      push_cast
      rw [sum_smul]
      refine sum_congr rfl fun k _ => ?_
      change (((if nb p k = y then (1 : ℝ) else 0 : ℝ)) : ℂ) • F (aS p) y = if nb p k = y then F (aS p) y else 0
      split_ifs <;> simp
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_ite_eq, if_pos (mem_univ _)]
  · refine sum_eq_zero fun p _ => sum_eq_zero fun y _ => ?_
    simp [adj]

/-- For every type of bond each B-site belongs to one bond. -/
theorem nb_bij (k : Fin 3) (y : Site L) (hy : y.sub = false) : ∃ p, ∀ q, nb q k = y ↔ q = p := by
  obtain ⟨s, i, j⟩ := y
  simp only at hy
  subst hy
  fin_cases k
  · exact ⟨(i, j), fun q => by simp [nb, Prod.ext_iff]⟩
  · exact ⟨(i, j + 1), fun q => by simp [nb, Prod.ext_iff, sub_eq_iff_eq_add]⟩
  · exact ⟨(i + 1, j), fun q => by simp [nb, Prod.ext_iff, sub_eq_iff_eq_add]⟩

/-- Every site has three neighbours. -/
theorem Kh_row {t : ℝ} (x : Site L) : ∑ y, Kh t x y = 3 * t := by
  have e : ∑ y, (adj x y + adj y x) = 3 := by
    rw [sum_add_distrib]
    by_cases hx : x.sub = true
    · have h1 : ∑ y, adj x y = 3 := by
        simp only [adj, if_pos hx]
        rw [sum_comm]
        simp only [sum_ite_eq, mem_univ, if_true]
        simp
      have h2 : ∑ y, adj y x = 0 := sum_eq_zero fun y _ => by
        by_contra h
        obtain ⟨p, k, _, b⟩ := adj_ne h
        rw [b, nb_sub] at hx; exact Bool.noConfusion hx
      rw [h1, h2, add_zero]
    · have hx' : x.sub = false := by simpa using hx
      have h1 : ∑ y, adj x y = 0 := sum_eq_zero fun y _ => by simp [adj, hx']
      have h2 : ∑ y, adj y x = 3 := by
        rw [sum_site, sum_eq_zero (s := univ) (f := fun p : ZMod L × ZMod L => adj ⟨false, p.1, p.2⟩ x) fun p _ => by simp [adj], add_zero]
        have : ∀ p : ZMod L × ZMod L, adj (aS p) x = ∑ k, if nb p k = x then (1 : ℝ) else 0 := fun p => by
          rw [adj, if_pos (show (aS p).sub = true from rfl)]; rfl
        simp only [this]
        rw [sum_comm]
        have one : ∀ k, ∑ p : ZMod L × ZMod L, (if nb p k = x then (1 : ℝ) else 0) = 1 := fun k => by
          obtain ⟨p, hp⟩ := nb_bij k x hx'
          simp only [hp]
          rw [sum_ite_eq', if_pos (mem_univ _)]
        simp [one]
      rw [h1, h2, zero_add]
  simp only [Kh]
  rw [← mul_sum, e]; ring

/-- The Hamiltonian is the one of the general theorems. -/
theorem ham_eq (t U : ℝ) : ham L t U = HK (Kh t) U := by
  have h : Kin (Kh t) = (t : ℂ) • ∑ p : ZMod L × ZMod L, ∑ k, bondD (cE (Λ := Site L)) dE (aS p) (nb p k) := by
    have e1 : (Kin (Kh t) : Op L) = (t : ℂ) • (∑ x, ∑ y, ((adj x y : ℝ) : ℂ) • hop cE dE x y + ∑ x, ∑ y, ((adj y x : ℝ) : ℂ) • hop cE dE x y) := by
      rw [Kin, ← sum_add_distrib, smul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib, smul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [← add_smul, smul_smul, Kh]; push_cast; rfl
    rw [e1, sum_adj, sum_comm (f := fun x y => ((adj y x : ℝ) : ℂ) • hop cE dE x y), sum_adj (fun x y => hop cE dE y x), ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_add_distrib]; rfl
  rw [ham, HK, h]; abel

/-- The sign of the sublattice. -/
def eps (x : Site L) : ℂ := if x.sub then 1 else -1

theorem eps_Kh {t : ℝ} (x y : Site L) (h : Kh t x y ≠ 0) : eps x + eps y = 0 := by
  rcases Kh_ne h with ⟨p, k, rfl, rfl⟩ | ⟨p, k, rfl, rfl⟩ <;> simp [eps, aS, nb_sub]

omit [NeZero L] in
theorem aS_ne_nb (p q : ZMod L × ZMod L) (k : Fin 3) : aS p ≠ nb q k := fun h => by
  have := congrArg Site.sub h
  rw [nb_sub] at this; exact Bool.noConfusion this

/-- The bonds are different if `L ≥ 2`. -/
theorem bond_inj (hL : 2 ≤ L) : Function.Injective fun b : (ZMod L × ZMod L) × Fin 3 => (aS b.1, nb b.1 b.2) := by
  have h1 : (1 : ZMod L) ≠ 0 := by
    haveI : Fact (1 < L) := ⟨hL⟩
    exact one_ne_zero
  rintro ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩ h
  simp only [Prod.mk.injEq, aS, Site.mk.injEq, true_and] at h
  obtain ⟨⟨rfl, rfl⟩, h⟩ := h
  refine Prod.ext rfl ?_
  have a : ∀ x : ZMod L, x ≠ x - 1 := fun x h => h1 (by linear_combination h)
  have b : ∀ x : ZMod L, x - 1 ≠ x := fun x h => a x h.symm
  fin_cases k <;> fin_cases k' <;> first | rfl | (exfalso; simp [nb] at h; first | exact a _ h | exact b _ h | exact h1 h | exact h1 h.1 | exact h1 h.2)

end ZeroConductivity
