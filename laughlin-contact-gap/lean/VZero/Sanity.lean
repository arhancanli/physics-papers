/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VZero.Pair
import Mathlib.Algebra.MvPolynomial.Funext
/-! What the definitions mean: the inner product on monomials, `P_ij` as the projector on relative angular momentum 0, the Laughlin state with
energy 0, and two false gaps.  Only the definitions are imported, not the theorem. -/
namespace Sanity
open VZero Finset
open scoped ComplexConjugate InnerProductSpace
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `<z^a, z^b> = δ a!`. -/
theorem inner_monomial (a b : ι →₀ ℕ) : ⟪(show Fock ι from MvPolynomial.monomial a 1), (show Fock ι from MvPolynomial.monomial b 1)⟫_ℂ
    = if a = b then ((∏ i, (a i).factorial : ℕ) : ℂ) else 0 := by
  have h : ∀ c m, co m (show Fock ι from MvPolynomial.monomial c 1) = if c = m then 1 else 0 := fun c m => MvPolynomial.coeff_monomial m c 1
  rw [inner_eq _ _ (s := {a}) (fun m hm => by rw [h, ite_eq_right (by simpa [eq_comm] using hm)]), sum_singleton, h, h, ite_eq_left rfl]
  by_cases e : a = b
  · subst e; simp [wt]
  · simp [e, Ne.symm e]

omit [Fintype ι] in
theorem Pr_mul (i j : ι) (f g : MvPolynomial ι ℂ) : prH i j (f * g) = prH i j f * prH i j g := map_mul _ _ _

theorem Pr_X (i j : ι) : prH i j (MvPolynomial.X i) = prH i j (MvPolynomial.X j) := by
  rw [prH, MvPolynomial.aeval_X, MvPolynomial.aeval_X, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]
theorem Pr_d' (i j : ι) (g : MvPolynomial ι ℂ) : prH i j (MvPolynomial.X i * g) = prH i j (MvPolynomial.X j * g) :=
  (Pr_mul i j _ g).trans ((congrArg (· * prH i j g) (Pr_X i j)).trans (Pr_mul i j _ g).symm)
theorem Pr_d (i j : ι) (g : Fock ι) : Pr i j (dF i g) = Pr i j (dF j g) := Pr_d' i j g

/-- `f - P_ij f` is a multiple of `z_i - z_j`. -/
theorem sub_Pr (i j : ι) (f : Fock ι) : ∃ g : Fock ι, f - Pr i j f = dF i g - dF j g := by
  have key : ∀ f : MvPolynomial ι ℂ, ∃ g : MvPolynomial ι ℂ, f - prH i j f = (MvPolynomial.X i - MvPolynomial.X j) * g := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨0, by rw [MvPolynomial.algHom_C]; simp [MvPolynomial.algebraMap_eq]⟩
    | add p q hp hq => obtain ⟨g, hg⟩ := hp; obtain ⟨h, hh⟩ := hq; exact ⟨g + h, by rw [map_add]; linear_combination hg + hh⟩
    | mul_X p x hp =>
      obtain ⟨g, hg⟩ := hp
      have h2 : (MvPolynomial.C (1/2 : ℂ) + MvPolynomial.C (1/2 : ℂ) : MvPolynomial ι ℂ) = 1 := by
        rw [← MvPolynomial.C_add, ← MvPolynomial.C_1]; norm_num
      have hx : ∃ c : MvPolynomial ι ℂ, MvPolynomial.X x - prH i j (MvPolynomial.X x) = (MvPolynomial.X i - MvPolynomial.X j) * c := by
        by_cases h : x = i ∨ x = j
        · rw [prH, MvPolynomial.aeval_X, ite_eq_left h]
          rcases h with rfl | rfl
          · exact ⟨MvPolynomial.C (1/2), by linear_combination -(MvPolynomial.X x) * h2⟩
          · exact ⟨-MvPolynomial.C (1/2), by linear_combination -(MvPolynomial.X x) * h2⟩
        · exact ⟨0, by rw [prH, MvPolynomial.aeval_X, ite_eq_right h]; ring⟩
      obtain ⟨c, hc⟩ := hx
      exact ⟨g * MvPolynomial.X x + prH i j p * c, by rw [Pr_mul]; linear_combination MvPolynomial.X x * hg + prH i j p * hc⟩
  obtain ⟨g, hg⟩ := key f
  exact ⟨g, hg.trans (sub_mul _ _ _)⟩

/-- **Range of `P_ij`: the kernel of the relative angular momentum** `(1/2)(z_i - z_j)(∂_i - ∂_j)`. -/
theorem Pr_eq_self_iff {i j : ι} (h : i ≠ j) (f : Fock ι) : Pr i j f = f ↔ cF i f - cF j f = 0 := by
  constructor
  · intro hf
    refine ext_inner_right ℂ fun g => ?_
    rw [inner_sub_left, adj_c, adj_c, ← inner_sub_right, inner_zero_left, ← hf, Pr_sym h, map_sub, Pr_d, sub_self, inner_zero_right]
  · intro hf
    obtain ⟨g, hg⟩ := sub_Pr i j f
    have e1 : ⟪f - Pr i j f, f - Pr i j f⟫_ℂ = 0 := by
      have : ⟪f - Pr i j f, f - Pr i j f⟫_ℂ = ⟪f, f - Pr i j f⟫_ℂ := by
        rw [inner_sub_left, Pr_sym h, map_sub, Pr_idem, sub_self, inner_zero_right, sub_zero]
      rw [this, hg, inner_sub_right, ← adj_c, ← adj_c, ← inner_sub_left, hf, inner_zero_left]
    exact (sub_eq_zero.1 (inner_self_eq_zero.1 e1)).symm

/-- `P_ij` kills every eigenvector of the relative angular momentum with eigenvalue `m ≠ 0`. -/
theorem Pr_rel (i j : ι) (f : Fock ι) (m : ℂ) (hm : m ≠ 0)
    (h : (1 / 2 : ℂ) • (dF i (cF i f - cF j f) - dF j (cF i f - cF j f)) = m • f) : Pr i j f = 0 := by
  have := congrArg (Pr i j) h
  rw [map_smul, map_sub, Pr_d, sub_self, smul_zero, map_smul] at this
  exact (smul_eq_zero.1 this.symm).resolve_left hm

/-- Kernel of `P_ij`: the multiples of `z_i - z_j`, that is, the functions that vanish when the two particles meet. -/
theorem Pr_eq_zero_iff (i j : ι) (f : Fock ι) : Pr i j f = 0 ↔ ∃ g : Fock ι, f = dF i g - dF j g := by
  constructor
  · intro h; obtain ⟨g, hg⟩ := sub_Pr i j f; exact ⟨g, by rw [← hg, h, sub_zero]⟩
  · rintro ⟨g, rfl⟩; rw [map_sub, Pr_d, sub_self]
end

variable {N : ℕ}

/-- The Laughlin state `∏_{i≠j} (z_i - z_j) = ± ∏_{i<j} (z_i - z_j)^2`. -/
noncomputable def lau (N : ℕ) : MvPolynomial (Fin N) ℂ := ∏ i, ∏ j, if i = j then 1 else MvPolynomial.X i - MvPolynomial.X j

theorem lau_boson (N : ℕ) : Boson (show Fock (Fin N) from lau N) := by
  intro σ
  show MvPolynomial.rename σ (lau N) = lau N
  simp only [lau, map_prod]
  rw [← Equiv.prod_comp σ (fun i => ∏ j, if i = j then (1 : MvPolynomial (Fin N) ℂ) else MvPolynomial.X i - MvPolynomial.X j)]
  refine prod_congr rfl fun i _ => ?_
  rw [← Equiv.prod_comp σ (fun j => if σ i = j then (1 : MvPolynomial (Fin N) ℂ) else MvPolynomial.X (σ i) - MvPolynomial.X j)]
  refine prod_congr rfl fun j _ => ?_
  simp only [EmbeddingLike.apply_eq_iff_eq]
  split_ifs <;> simp

theorem lau_ne_zero (N : ℕ) : lau N ≠ 0 := by
  refine prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j _ => ?_
  split_ifs with h
  · exact one_ne_zero
  · intro e
    have := congrArg (MvPolynomial.eval fun x : Fin N => ((x : ℕ) : ℂ)) e
    simp only [map_sub, MvPolynomial.eval_X, map_zero, sub_eq_zero, Nat.cast_inj] at this
    exact h (Fin.ext this)

/-- **Zero energy**: `H ψ = 0` for the Laughlin state, every `N`. -/
theorem lau_zero (N : ℕ) : Ham N (show Fock (Fin N) from lau N) = 0 := by
  rw [Ham_apply]
  refine sum_eq_zero fun p hp => ?_
  have hne := ne_of_lt (mem_filter.1 hp).2
  show prH p.1 p.2 (lau N) = 0
  rw [lau, map_prod]
  refine prod_eq_zero (mem_univ p.1) ?_
  rw [map_prod]
  refine prod_eq_zero (mem_univ p.2) ?_
  rw [ite_eq_right hne, map_sub, prH, MvPolynomial.aeval_X, MvPolynomial.aeval_X, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl), sub_self]

/-- `N = 2`: the constant polynomial has energy 1. -/
theorem two_one : Ham 2 (vac : Fock (Fin 2)) = (((1 : ℝ) : ℝ) : ℂ) • vac := by
  have h : ∀ i j : Fin 2, Pr i j (vac : Fock (Fin 2)) = vac := fun i j => (prH i j).commutes 1
  have e : (univ.filter fun p : Fin 2 × Fin 2 => p.1 < p.2) = {(0, 1)} := by decide
  rw [Ham_apply, sum_congr rfl fun p _ => h p.1 p.2, e]; simp
theorem vac_boson (N : ℕ) : Boson (vac : Fock (Fin N)) := MvPolynomial.IsSymmetric.C 1
theorem vac_ne : (vac : Fock (Fin N)) ≠ 0 := by
  intro h; have := inner_vac (ι := Fin N); rw [h, inner_zero_left] at this; exact zero_ne_one this

/-- `Gap c` is false for `c > 1`. -/
theorem not_gap_one {c : ℝ} (hc : 1 < c) : ¬ Gap c := fun h => by
  rcases h.eigenvalue (vac_boson 2) vac_ne two_one with h | h <;> linarith

/-- `N = 3`: `(z_0+z_1-2z_2)(z_1+z_2-2z_0)(z_2+z_0-2z_1)` has energy 3/4. -/
noncomputable def cub : MvPolynomial (Fin 3) ℂ :=
  (MvPolynomial.X 0 + MvPolynomial.X 1 - 2 * MvPolynomial.X 2) * (MvPolynomial.X 1 + MvPolynomial.X 2 - 2 * MvPolynomial.X 0)
    * (MvPolynomial.X 2 + MvPolynomial.X 0 - 2 * MvPolynomial.X 1)

theorem ev_pr (i j : Fin 3) (f : MvPolynomial (Fin 3) ℂ) (z : Fin 3 → ℂ) :
    MvPolynomial.aeval z (prH i j f) = MvPolynomial.aeval (fun x => if x = i ∨ x = j then (z i + z j) / 2 else z x) f := by
  have h : ((MvPolynomial.aeval z : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ).comp (prH i j))
      = (MvPolynomial.aeval (fun x => if x = i ∨ x = j then (z i + z j) / 2 else z x) : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ) := by
    refine MvPolynomial.algHom_ext fun x => ?_
    rw [AlgHom.comp_apply, prH, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    split_ifs with h
    · rw [map_mul, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.algHom_C]
      show (1 / 2 : ℂ) * _ = _
      ring
    · rw [MvPolynomial.aeval_X]
  exact congrArg (fun T : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ => T f) h

theorem cub_ev (z : Fin 3 → ℂ) : MvPolynomial.aeval z cub = (z 0 + z 1 - 2 * z 2) * (z 1 + z 2 - 2 * z 0) * (z 2 + z 0 - 2 * z 1) := by
  simp [cub]

theorem cub_eig : Ham 3 (show Fock (Fin 3) from cub) = ((3 / 4 : ℝ) : ℂ) • (show Fock (Fin 3) from cub) := by
  have e : (univ.filter fun p : Fin 3 × Fin 3 => p.1 < p.2) = {(0, 1), (0, 2), (1, 2)} := by decide
  have h : prH 0 1 cub + (prH 0 2 cub + prH 1 2 cub) = ((3 / 4 : ℝ) : ℂ) • cub := by
    refine MvPolynomial.funext fun z => ?_
    simp only [← MvPolynomial.aeval_eq_eval]
    show MvPolynomial.aeval z _ = MvPolynomial.aeval z _
    rw [map_add, map_add, map_smul, ev_pr, ev_pr, ev_pr, cub_ev, cub_ev, cub_ev, cub_ev, smul_eq_mul]
    simp
    ring
  rw [Ham_apply, e, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  exact h

theorem cub_boson : Boson (show Fock (Fin 3) from cub) := by
  intro σ
  show MvPolynomial.rename σ cub = cub
  have h : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z → (MvPolynomial.X x + MvPolynomial.X y - 2 * MvPolynomial.X z)
      * (MvPolynomial.X y + MvPolynomial.X z - 2 * MvPolynomial.X x) * (MvPolynomial.X z + MvPolynomial.X x - 2 * MvPolynomial.X y)
      = cub := by
    intro x y z
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [cub] <;> ring
  have e : MvPolynomial.rename σ (2 : MvPolynomial (Fin 3) ℂ) = 2 := map_ofNat _ 2
  simp only [cub, map_mul, map_add, map_sub, MvPolynomial.rename_X, e]
  exact h _ _ _ (by simp) (by simp) (by simp)

theorem cub_ne : (show Fock (Fin 3) from cub) ≠ 0 := by
  intro h
  have h' : cub = 0 := h
  have := cub_ev (fun x => if x = 0 then 1 else 0)
  rw [h', map_zero] at this
  norm_num at this

/-- `Gap c` is false for `c > 3/4`. -/
theorem not_gap_three {c : ℝ} (hc : 3 / 4 < c) : ¬ Gap c := fun h => by
  rcases h.eigenvalue cub_boson cub_ne cub_eig with h | h <;> linarith

/-- `N = 0, 1`: no pairs, `H = 0`. -/
theorem ham_zero : Ham 0 = 0 ∧ Ham 1 = 0 := by
  constructor <;> (rw [Ham]; exact sum_eq_zero fun p hp => absurd (mem_filter.1 hp).2 (by have := p.1.2; have := p.2.2; omega))
end Sanity
