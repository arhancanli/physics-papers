import BoseConvex.Final
import BoseConvex.Sanity
import Laws.Main

/-!
# The same theorems for wave functions of the occupation numbers

Textbook definitions, independent of the other files: complex functions `ψ(n)` of the occupation numbers `n : V → ℕ`, the operators
`a_x |n⟩ = √n_x |n - 1_x⟩` and `a*_x`, the Hamiltonian of the paper with the sum over the ordered pairs `x ≠ y`, the sector with `N` particles, its inner
product and the set of the eigenvalues. Proved here: the polynomials of `Laws/Statement.lean` are these wave functions (`wv_ann`, `wv_cre`, `wv_ham`,
`ip_eq`, `eig_eq`), and the theorems hold in this form:

* `density`: Theorem 1 of the paper; `wick`: Theorem 5, case (i);
* `gaps`: the first inequality of Theorem 2 for every eigenvalue other than `E(N)`; `simple`: `E(N)` is a simple eigenvalue.

Everywhere `U_x` is finite and the states are ground states (temperature zero). `Levels.lean` has Theorem 2 with multiplicities.
-/

open Finset
open scoped ComplexConjugate

namespace Occupation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Textbook definitions -/

/-- Complex functions of the occupation numbers `n : V → ℕ`. -/
abbrev Wave (V : Type*) := (V → ℕ) → ℂ

/-- `(a_x ψ)(n) = √(n_x + 1) ψ(n + 1_x)`. -/
noncomputable def ann (x : V) (ψ : Wave V) : Wave V := fun n => ((√((n x : ℝ) + 1) : ℝ) : ℂ) * ψ (n + Pi.single x 1)

/-- `(a*_x ψ)(n) = √n_x ψ(n - 1_x)`, and `0` if `n_x = 0`. -/
noncomputable def cre (x : V) (ψ : Wave V) : Wave V := fun n => if n x = 0 then 0 else ((√(n x : ℝ) : ℝ) : ℂ) * ψ (n - Pi.single x 1)

/-- `n_x = a*_x a_x`. -/
noncomputable def nop (x : V) (ψ : Wave V) : Wave V := cre x (ann x ψ)

/-- `H = - ∑_{x ≠ y} t_xy a*_x a_y + ∑_x v_x n_x + ∑_x (U_x / 2) n_x (n_x - 1)`, the Hamiltonian of the paper. -/
noncomputable def hamil (t : V → V → ℝ) (v U : V → ℝ) (ψ : Wave V) : Wave V := fun n =>
  -(∑ x, ∑ y, if x ≠ y then (t x y : ℂ) * cre x (ann y ψ) n else 0) + ∑ x, (v x : ℂ) * nop x ψ n
    + ∑ x, ((U x / 2 : ℝ) : ℂ) * nop x (fun k => nop x ψ k - ψ k) n

/-- Only configurations with `N` particles occur. -/
def InSec (N : ℕ) (ψ : Wave V) : Prop := ∀ n, ∑ x, n x ≠ N → ψ n = 0

/-- `⟨φ, ψ⟩` on the `N`-particle sector. -/
noncomputable def ipr (N : ℕ) (φ ψ : Wave V) : ℂ := ∑ n ∈ piAntidiag univ N, conj (φ n) * ψ n

/-- The eigenvalues of `H_N`. -/
def EigSet (t : V → V → ℝ) (v U : V → ℝ) (N : ℕ) : Set ℝ :=
  {e | ∃ ψ : Wave V, ψ ≠ 0 ∧ InSec N ψ ∧ hamil t v U ψ = fun n => (e : ℂ) * ψ n}

/-- `ψ` is a normalised ground state of `N` bosons, with energy `E = E(N)`. -/
def IsGround (t : V → V → ℝ) (v U : V → ℝ) (N : ℕ) (E : ℝ) (ψ : Wave V) : Prop :=
  IsLeast (EigSet t v U N) E ∧ InSec N ψ ∧ ipr N ψ ψ = 1 ∧ hamil t v U ψ = fun n => (E : ℂ) * ψ n

/-- The hypotheses of the paper for finite `U`: `t` symmetric, `t ≥ 0`, the graph of the pairs with `t_xy > 0` connected, `U ≥ 0`. -/
structure Hyp (t : V → V → ℝ) (U : V → ℝ) : Prop where
  symm : ∀ x y, t x y = t y x
  nonneg : ∀ x y, 0 ≤ t x y
  conn : (SimpleGraph.fromRel fun x y => 0 < t x y).Connected
  rep : ∀ x, 0 ≤ U x

/-- `⟨n_x⟩`, `⟨n_x n_y⟩` as means in the probability distribution `|ψ(n)|²`. -/
noncomputable def rho (N : ℕ) (ψ : Wave V) (x : V) : ℝ := ∑ n ∈ piAntidiag univ N, (n x : ℝ) * ‖ψ n‖ ^ 2
noncomputable def rho2 (N : ℕ) (ψ : Wave V) (x y : V) : ℝ := ∑ n ∈ piAntidiag univ N, (n x : ℝ) * n y * ‖ψ n‖ ^ 2
/-- `⟨a*_x a_y⟩`, `⟨a*_x a*_x' a_y a_y'⟩`. -/
noncomputable def gma (N : ℕ) (ψ : Wave V) (x y : V) : ℂ := ipr N ψ (cre x (ann y ψ))
noncomputable def gma4 (N : ℕ) (ψ : Wave V) (x x' y y' : V) : ℂ := ipr N ψ (cre x (cre x' (ann y (ann y' ψ))))

/-! ## The ladder operators -/

theorem split_at (n : V → ℕ) (x : V) (h : n x ≠ 0) : ∃ k : V → ℕ, n = k + Pi.single x 1 := by
  refine ⟨n - Pi.single x 1, funext fun v => ?_⟩
  by_cases hv : v = x
  · subst hv; simp; omega
  · simp [hv]

theorem cre_add (x : V) (ψ : Wave V) (k : V → ℕ) : cre x ψ (k + Pi.single x 1) = ((√((k x : ℝ) + 1) : ℝ) : ℂ) * ψ k := by
  have h1 : (k + Pi.single x 1 : V → ℕ) x = k x + 1 := by simp
  rw [cre, h1, if_neg (Nat.succ_ne_zero _), add_tsub_cancel_right]
  push_cast; rfl

theorem cre_zero (x : V) (ψ : Wave V) (n : V → ℕ) (h : n x = 0) : cre x ψ n = 0 := if_pos h

theorem sq_root (k : ℕ) : ((√((k : ℝ) + 1) : ℝ) : ℂ) * ((√((k : ℝ) + 1) : ℝ) : ℂ) = (k : ℂ) + 1 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl

/-- `a*_x a_x` multiplies by the occupation number. -/
theorem nop_apply (x : V) (ψ : Wave V) (n : V → ℕ) : nop x ψ n = (n x : ℂ) * ψ n := by
  by_cases h : n x = 0
  · rw [nop, cre_zero x _ n h, h]; simp
  · obtain ⟨k, rfl⟩ := split_at n x h
    rw [nop, cre_add, ann, ← mul_assoc, sq_root]; simp

/-- `[a_x, a*_x] = 1`. -/
theorem ccr_self (x : V) (ψ : Wave V) (n : V → ℕ) : ann x (cre x ψ) n - cre x (ann x ψ) n = ψ n := by
  have := nop_apply x ψ n
  rw [nop] at this
  rw [this, ann, cre_add, ← mul_assoc, sq_root]; ring

/-- `[a_x, a*_y] = 0` for `x ≠ y`. -/
theorem ccr_ne (x y : V) (hxy : x ≠ y) (ψ : Wave V) (n : V → ℕ) : ann x (cre y ψ) n - cre y (ann x ψ) n = 0 := by
  by_cases h : n y = 0
  · rw [cre_zero y _ n h, ann, cre_zero y _ _ (by simp [h, hxy.symm])]; simp
  · obtain ⟨k, rfl⟩ := split_at n y h
    rw [cre_add, ann, ann, add_right_comm, cre_add]
    simp only [Pi.add_apply, Pi.single_eq_of_ne hxy, Pi.single_eq_of_ne hxy.symm, add_zero]
    ring

/-- `a*_x a*_x a_x a_x = n_x (n_x - 1)`. -/
theorem quad_apply (x : V) (ψ : Wave V) (n : V → ℕ) : cre x (cre x (ann x (ann x ψ))) n = nop x (fun k => nop x ψ k - ψ k) n := by
  rw [nop_apply, nop_apply]
  by_cases h : n x = 0
  · rw [cre_zero x _ n h, h]; simp
  · obtain ⟨k, rfl⟩ := split_at n x h
    have h1 := nop_apply x (ann x ψ) k
    rw [nop] at h1
    rw [cre_add, h1, ann]
    simp only [Pi.add_apply, Pi.single_eq_same]
    push_cast
    linear_combination (k x : ℂ) * ψ (k + Pi.single x 1) * sq_root (k x)

/-! ## From polynomials to wave functions -/

open MvPolynomial in
/-- `ψ(n) = √(∏ n_x!)` times the coefficient of `X^n`. -/
noncomputable def wv : MvPolynomial V ℂ →ₗ[ℂ] Wave V where
  toFun f := fun n => ((√(∏ x, ((n x).factorial : ℝ)) : ℝ) : ℂ) * f.coeff (Finsupp.equivFunOnFinite.symm n)
  map_add' f g := by funext n; simp [mul_add]
  map_smul' c f := by funext n; simp; ring

theorem wv_val (f : MvPolynomial V ℂ) (n : V → ℕ) :
    wv f n = ((√(∏ x, ((n x).factorial : ℝ)) : ℝ) : ℂ) * f.coeff (Finsupp.equivFunOnFinite.symm n) := rfl

theorem wv_val' (f : MvPolynomial V ℂ) (m : V →₀ ℕ) : wv f m = ((√(∏ x, ((m x).factorial : ℝ)) : ℝ) : ℂ) * f.coeff m := by
  rw [wv_val, show (Finsupp.equivFunOnFinite.symm (m : V → ℕ) : V →₀ ℕ) = m from Finsupp.equivFunOnFinite.symm_apply_apply m]

theorem root_pos (n : V → ℕ) : 0 < √(∏ x, ((n x).factorial : ℝ)) :=
  Real.sqrt_pos.mpr (prod_pos fun x _ => by exact_mod_cast (n x).factorial_pos)

theorem root_add (k : V → ℕ) (x : V) :
    √(∏ v, (((k + Pi.single x 1 : V → ℕ) v).factorial : ℝ)) = √((k x : ℝ) + 1) * √(∏ v, ((k v).factorial : ℝ)) := by
  rw [← Real.sqrt_mul (by positivity)]
  have h1 := mul_prod_erase univ (fun v => (((k + Pi.single x 1 : V → ℕ) v).factorial : ℝ)) (mem_univ x)
  have h2 := mul_prod_erase univ (fun v => ((k v).factorial : ℝ)) (mem_univ x)
  have e1 : (((k + Pi.single x 1 : V → ℕ) x).factorial : ℝ) = ((k x : ℝ) + 1) * ((k x).factorial : ℝ) := by simp [Nat.factorial_succ]
  have e2 : ∏ v ∈ univ.erase x, (((k + Pi.single x 1 : V → ℕ) v).factorial : ℝ) = ∏ v ∈ univ.erase x, ((k v).factorial : ℝ) :=
    prod_congr rfl fun v hv => by rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase hv), add_zero]
  exact congrArg _ (h1.symm.trans ((congrArg₂ (· * ·) e1 e2).trans ((mul_assoc _ _ _).trans (congrArg _ h2))))

theorem toF_add (k : V → ℕ) (x : V) :
    (Finsupp.equivFunOnFinite.symm (k + Pi.single x 1) : V →₀ ℕ) = Finsupp.equivFunOnFinite.symm k + Finsupp.single x 1 := by
  ext v; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

theorem wv_ann (x : V) (f : MvPolynomial V ℂ) : wv (MvPolynomial.pderiv x f) = ann x (wv f) := by
  funext n
  rw [ann, wv_val, wv_val, root_add, toF_add, MvPolynomial.coeff_pderiv]
  push_cast
  have h := sq_root (n x)
  have e : ((Finsupp.equivFunOnFinite.symm n : V →₀ ℕ) x : ℂ) = n x := rfl
  rw [e]
  linear_combination -((√(∏ v, ((n v).factorial : ℝ)) : ℝ) : ℂ) * f.coeff (Finsupp.equivFunOnFinite.symm n + Finsupp.single x 1) * h

theorem wv_cre (x : V) (f : MvPolynomial V ℂ) : wv (MvPolynomial.X x * f) = cre x (wv f) := by
  funext n
  by_cases h : n x = 0
  · rw [cre_zero x _ n h]
    rw [wv_val, MvPolynomial.coeff_X_mul', if_neg (by simpa using h), mul_zero]
  · obtain ⟨k, rfl⟩ := split_at n x h
    rw [cre_add, wv_val, wv_val, root_add, toF_add, add_comm (Finsupp.equivFunOnFinite.symm k), MvPolynomial.coeff_X_mul]
    push_cast; ring

/-- The hopping without its diagonal. -/
def td (t : V → V → ℝ) : V → V → ℝ := fun x y => if x = y then 0 else t x y

/-- **The Hamiltonian of `Laws/Statement.lean` is the textbook Hamiltonian.** -/
theorem wv_ham (t : V → V → ℝ) (v U : V → ℝ) (f : MvPolynomial V ℂ) : wv (Laws.Ham (td t) v U f) = hamil t v U (wv f) := by
  have e : ∀ (a : ℝ) (g : MvPolynomial V ℂ), wv (MvPolynomial.C (a : ℂ) * g) = (a : ℂ) • wv g := fun a g => by
    rw [MvPolynomial.C_mul', map_smul]
  unfold Laws.Ham
  simp only [map_add, map_neg, map_sum, e, wv_cre, wv_ann]
  funext n
  simp only [hamil, Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, quad_apply]
  congr 3
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : x = y <;> simp [td, h]

theorem wv_inj {f g : MvPolynomial V ℂ} (h : wv f = wv g) : f = g := by
  refine MvPolynomial.ext _ _ fun m => ?_
  have h1 := congrFun h m
  rw [wv_val', wv_val'] at h1
  exact mul_left_cancel₀ (by exact_mod_cast (root_pos m).ne') h1

theorem sec_iff (N : ℕ) (f : MvPolynomial V ℂ) : InSec N (wv f) ↔ Laws.Has N f := by
  constructor
  · intro h m hm
    by_contra h1
    have h2 := h m h1
    rw [wv_val'] at h2
    exact (mul_ne_zero (by exact_mod_cast (root_pos m).ne') hm) h2
  · intro h n hn
    rw [wv_val]
    by_contra h1
    exact hn (h _ (right_ne_zero_of_mul h1))

/-- Every wave function with `N` particles belongs to a polynomial. -/
theorem wv_surj (N : ℕ) (ψ : Wave V) (h : InSec N ψ) : ∃ f : MvPolynomial V ℂ, wv f = ψ := by
  refine ⟨∑ n ∈ piAntidiag univ N, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm n) (ψ n / ((√(∏ x, ((n x).factorial : ℝ)) : ℝ) : ℂ)), ?_⟩
  funext m
  rw [wv_val, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, EmbeddingLike.apply_eq_iff_eq]
  rw [sum_ite_eq']
  have hp : ((√(∏ x, ((m x).factorial : ℝ)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (root_pos m).ne'
  split_ifs with h1
  · field_simp
  · rw [mul_zero]
    refine (h m fun h2 => h1 ?_).symm
    simp [mem_piAntidiag, h2]

/-- **The inner product.** -/
theorem ip_eq (N : ℕ) (f g : MvPolynomial V ℂ) (h : Laws.Has N f) : Laws.IP f g = ipr N (wv f) (wv g) := by
  have hs : f.support ⊆ (piAntidiag univ N).map (Finsupp.equivFunOnFinite.symm : (V → ℕ) ≃ (V →₀ ℕ)).toEmbedding := by
    intro m hm
    rw [mem_map]
    exact ⟨m, by simpa [mem_piAntidiag] using h m (MvPolynomial.mem_support_iff.mp hm), Finsupp.equivFunOnFinite.symm_apply_apply m⟩
  rw [Laws.IP, sum_subset hs fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm]; simp, sum_map, ipr]
  refine sum_congr rfl fun n _ => ?_
  have h1 : ((√(∏ x, ((n x).factorial : ℝ)) : ℝ) : ℂ) * ((√(∏ x, ((n x).factorial : ℝ)) : ℝ) : ℂ) = ((∏ x, (n x).factorial : ℕ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (prod_nonneg fun x _ => Nat.cast_nonneg _)]; push_cast; rfl
  rw [wv_val, wv_val, map_mul, Complex.conj_ofReal]
  change conj _ * _ * ((∏ x, (n x).factorial : ℕ) : ℂ) = _
  rw [← h1]
  simp only [Equiv.coe_toEmbedding]
  ring

/-- **The eigenvalues.** -/
theorem eig_eq (t : V → V → ℝ) (v U : V → ℝ) (N : ℕ) : EigSet t v U N = Laws.Eigen (td t) v U N := by
  have key : ∀ (e : ℝ) (f : MvPolynomial V ℂ), (hamil t v U (wv f) = fun n => (e : ℂ) * wv f n) ↔ Laws.Ham (td t) v U f = MvPolynomial.C (e : ℂ) * f := by
    intro e f
    have : (fun n => (e : ℂ) * wv f n) = wv (MvPolynomial.C (e : ℂ) * f) := by rw [MvPolynomial.C_mul', map_smul]; rfl
    rw [this, ← wv_ham]
    exact ⟨fun h => wv_inj h, fun h => by rw [h]⟩
  ext e
  constructor
  · rintro ⟨ψ, h0, h1, h2⟩
    obtain ⟨f, rfl⟩ := wv_surj N ψ h1
    exact ⟨f, fun h => h0 (by rw [h, map_zero]), (sec_iff N f).mp h1, (key e f).mp h2⟩
  · rintro ⟨f, h0, h1, h2⟩
    exact ⟨wv f, fun h => h0 (wv_inj (by rw [h, map_zero])), (sec_iff N f).mpr h1, (key e f).mpr h2⟩

theorem Hyp.model {t : V → V → ℝ} {U : V → ℝ} (h : Hyp t U) : Laws.Model (td t) U where
  symm x y := by unfold td; by_cases hxy : x = y <;> simp [hxy, Ne.symm, eq_comm, h.symm x y]
  nonneg x y := by unfold td; split_ifs; exacts [le_rfl, h.nonneg x y]
  connected x y := by
    have h1 := (SimpleGraph.reachable_iff_reflTransGen x y).mp (h.conn.preconnected x y)
    refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ h1
    rw [SimpleGraph.fromRel_adj] at hab
    rw [td, if_neg hab.1]
    rcases hab.2 with h2 | h2
    · exact h2
    · rw [h.symm]; exact h2
  repulsive := h.rep

/-- A ground state in the sense of this file is one in the sense of `Laws/Statement.lean`. -/
theorem IsGround.poly {t : V → V → ℝ} {v U : V → ℝ} {N : ℕ} {E : ℝ} {ψ : Wave V} (h : IsGround t v U N E ψ) :
    ∃ f, wv f = ψ ∧ IsLeast (Laws.Eigen (td t) v U N) E ∧ Laws.Has N f ∧ Laws.IP f f = 1 ∧ Laws.Ham (td t) v U f = MvPolynomial.C (E : ℂ) * f := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨f, rfl⟩ := wv_surj N ψ h2
  have h5 := (sec_iff N f).mp h2
  refine ⟨f, rfl, by rwa [← eig_eq], h5, by rw [ip_eq N f f h5, h3], wv_inj ?_⟩
  rw [wv_ham, h4, MvPolynomial.C_mul', map_smul]; rfl

theorem rho_eq (N : ℕ) (f : MvPolynomial V ℂ) (h : Laws.Has N f) (x : V) : Laws.num x f = rho N (wv f) x := by
  rw [Laws.num, ip_eq N _ _ h, wv_cre, wv_ann, ipr, Complex.re_sum]
  refine sum_congr rfl fun n _ => ?_
  have := nop_apply x (wv f) n
  rw [nop] at this
  rw [this, mul_left_comm, Complex.conj_mul', ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem rho2_eq (N : ℕ) (f : MvPolynomial V ℂ) (h : Laws.Has N f) (x y : V) : Laws.num2 x y f = rho2 N (wv f) x y := by
  rw [Laws.num2, ip_eq N _ _ h, wv_cre, wv_ann, wv_cre, wv_ann, ipr, Complex.re_sum]
  refine sum_congr rfl fun n _ => ?_
  have h1 := nop_apply x (cre y (ann y (wv f))) n
  have h2 := nop_apply y (wv f) n
  rw [nop] at h1 h2
  rw [h1, h2, mul_left_comm, mul_left_comm (conj _), Complex.conj_mul', ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

/-! ## The three laws for the textbook definitions -/

/-- **Theorem 1 of the paper** (finite `U`): `|⟨n_x n_y⟩ - ⟨n_x⟩⟨n_y⟩| ≤ ⟨a*_x a_y⟩²`, and `⟨a*_x a_y⟩` is real and `≥ 0`. -/
theorem density (t : V → V → ℝ) (v U : V → ℝ) (h : Hyp t U) (N : ℕ) (E : ℝ) (ψ : Wave V) (hψ : IsGround t v U N E ψ) (x y : V) (hxy : x ≠ y) :
    (gma N ψ x y).im = 0 ∧ 0 ≤ (gma N ψ x y).re ∧ |rho2 N ψ x y - rho N ψ x * rho N ψ y| ≤ (gma N ψ x y).re ^ 2 := by
  obtain ⟨f, rfl, h1, h2, h3, h4⟩ := hψ.poly
  have a := Laws.law1 (td t) v U h.model N E h1 f h2 h3 h4 x y hxy
  have b := (Laws.four_point (td t) v U h.model N E h1 f h2 h3 h4 x x y y).1
  have g : Laws.gam x y f = gma N (wv f) x y := by rw [Laws.gam, ip_eq N _ _ h2, wv_cre, wv_ann]; rfl
  rw [rho2_eq N f h2, rho_eq N f h2, rho_eq N f h2, g] at a
  rw [g] at b
  refine ⟨b.1, b.2.1, a.trans_eq ?_⟩
  rw [show gma N (wv f) x y = (((gma N (wv f) x y).re : ℝ) : ℂ) from Complex.ext (by simp) (by simp [b.1]), Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Complex.ofReal_re]

/-- **Theorem 5, case (i)** (finite `U`): between the determinant and the permanent. -/
theorem wick (t : V → V → ℝ) (v U : V → ℝ) (h : Hyp t U) (N : ℕ) (E : ℝ) (ψ : Wave V) (hψ : IsGround t v U N E ψ) (x x' y y' : V) :
    (gma4 N ψ x x' y y').im = 0 ∧
    |(gma N ψ x y).re * (gma N ψ x' y').re - (gma N ψ x y').re * (gma N ψ x' y).re| ≤ (gma4 N ψ x x' y y').re ∧
      (gma4 N ψ x x' y y').re ≤ (gma N ψ x y).re * (gma N ψ x' y').re + (gma N ψ x y').re * (gma N ψ x' y).re := by
  obtain ⟨f, rfl, h1, h2, h3, h4⟩ := hψ.poly
  have b := Laws.four_point (td t) v U h.model N E h1 f h2 h3 h4 x x' y y'
  have g : ∀ a b, Laws.gam a b f = gma N (wv f) a b := fun a b => by rw [Laws.gam, ip_eq N _ _ h2, wv_cre, wv_ann]; rfl
  have g4 : Laws.gam4 x x' y y' f = gma4 N (wv f) x x' y y' := by rw [Laws.gam4, ip_eq N _ _ h2, wv_cre, wv_cre, wv_ann, wv_ann]; rfl
  simp only [g, g4] at b
  exact ⟨b.1.2.2, b.2⟩

/-- `E(N)` is simple. -/
theorem simple [Nonempty V] (t : V → V → ℝ) (v U : V → ℝ) (h : Hyp t U) (N : ℕ) (E : ℝ) (hE : IsLeast (EigSet t v U N) E) (φ ψ : Wave V)
    (h1 : InSec N φ) (h2 : InSec N ψ) (h0 : ψ ≠ 0) (h3 : hamil t v U φ = fun n => (E : ℂ) * φ n) (h4 : hamil t v U ψ = fun n => (E : ℂ) * ψ n) :
    ∃ r : ℂ, φ = fun n => r * ψ n := by
  obtain ⟨f, rfl⟩ := wv_surj N φ h1
  obtain ⟨g, rfl⟩ := wv_surj N ψ h2
  have tr : ∀ f : MvPolynomial V ℂ, (hamil t v U (wv f) = fun n => (E : ℂ) * wv f n) → Laws.Ham (td t) v U f = MvPolynomial.C (E : ℂ) * f := fun f hf =>
    wv_inj (by rw [wv_ham, hf, MvPolynomial.C_mul', map_smul]; rfl)
  rw [eig_eq] at hE
  obtain ⟨r, hr⟩ := (h.model.bh v).ground_unique (N := N) ((Laws.has_iff N f).mpr ((sec_iff N f).mp h1)) ((Laws.has_iff N g).mpr ((sec_iff N g).mp h2))
    (fun h' => h0 (by rw [show g = 0 from h', map_zero]))
    (by rw [Laws.least_eq h.model hE]; exact (Laws.eig_iff h.model f E).mpr (tr f h3))
    (by rw [Laws.least_eq h.model hE]; exact (Laws.eig_iff h.model g E).mpr (tr g h4))
  refine ⟨r, ?_⟩
  rw [show f = r • g from hr, map_smul]; rfl

/-- **Theorem 2, first inequality** (finite `U`), always strict, also for `U = 0`. -/
theorem gaps [Nonempty V] (t : V → V → ℝ) (v U : V → ℝ) (h : Hyp t U) (N : ℕ) (hN : 1 ≤ N) (Em E Ep : ℝ) (hm : IsLeast (EigSet t v U (N - 1)) Em)
    (hE : IsLeast (EigSet t v U N) E) (hp : IsLeast (EigSet t v U (N + 1)) Ep) (e : ℝ) (he : e ∈ EigSet t v U N) (hne : e ≠ E) :
    Ep + Em - 2 * E < e - E := by
  rw [eig_eq] at hm hE hp he
  have a := Laws.law2 (td t) v U h.model N hN Em E Ep hm hE hp e he hne
  by_cases hu : ∃ x, 0 < U x
  · exact a.2 hu
  · push Not at hu
    obtain ⟨φ, -, hg⟩ := (h.model.bh v).free_ground fun x => le_antisymm (hu x) (h.rep x)
    obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hm
    have g0 := (hg K).1
    have g1 := (hg (K + 1)).1
    have g2 := (hg (K + 1 + 1)).1
    rw [Laws.least_eq h.model hm] at g0
    rw [Laws.least_eq h.model hE] at g1
    rw [Laws.least_eq h.model hp] at g2
    push_cast at g0 g1 g2
    have : E < e := lt_of_le_of_ne (hE.2 he) hne.symm
    linarith

end Occupation
