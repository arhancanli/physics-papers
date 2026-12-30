/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.Fock
import NoHallState.Trotter

/-!
# Positivity for two copies

`glue`: for matrices `p`, `q` and real matrices `L_k`, with `E p q = p ⊗ 1 + 1 ⊗ conj q + ∑_k L_k ⊗ L_k`,
`|Tr e^(E p q)|² ≤ Tr e^(E p p) · Tr e^(E q q)`.
Proof: the product formula writes the three exponentials as limits of `∑ X_i ⊗ conj Y_i`, `∑ X_i ⊗ conj X_i`, `∑ Y_i ⊗ conj Y_i`;
the trace of `X ⊗ conj Y` is `Tr X · conj (Tr Y)`; Schwarz's inequality.
`glue_psd` is the form for a positive semidefinite coupling `∑ G_xy n_x ⊗ n_y`.
-/

open Matrix Finset NormedSpace Filter Topology
open scoped ComplexConjugate Kronecker Matrix.Norms.Operator

namespace NoHallState

variable {m : Type} [Fintype m] [DecidableEq m]

/-- `P = ∑ X_i ⊗ conj X_i`, `Q = ∑ X_i ⊗ conj Y_i`, `R = ∑ Y_i ⊗ conj Y_i`, with the same `X_i`, `Y_i`. -/
def Tri (P Q R : Matrix (m × m) (m × m) ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (X Y : ι → Matrix m m ℂ), P = ∑ i, X i ⊗ₖ (X i).map conj ∧ Q = ∑ i, X i ⊗ₖ (Y i).map conj ∧
    R = ∑ i, Y i ⊗ₖ (Y i).map conj

omit [Fintype m] in
theorem map_conj_one : (1 : Matrix m m ℂ).map conj = 1 := Matrix.map_one _ (map_zero _) (map_one _)

omit [Fintype m] [DecidableEq m] in
theorem Tri.single (A B : Matrix m m ℂ) : Tri (A ⊗ₖ A.map conj) (A ⊗ₖ B.map conj) (B ⊗ₖ B.map conj) :=
  ⟨Unit, inferInstance, fun _ => A, fun _ => B, by simp, by simp, by simp⟩

omit [Fintype m] in
theorem Tri.one : Tri (1 : Matrix (m × m) (m × m) ℂ) 1 1 := by
  have := Tri.single (1 : Matrix m m ℂ) 1
  rwa [map_conj_one, one_kronecker_one] at this

omit [DecidableEq m] in
theorem Tri.mul {P Q R P' Q' R' : Matrix (m × m) (m × m) ℂ} (h : Tri P Q R) (h' : Tri P' Q' R') : Tri (P * P') (Q * Q') (R * R') := by
  obtain ⟨ι, _, X, Y, rfl, rfl, rfl⟩ := h
  obtain ⟨κ, _, X', Y', rfl, rfl, rfl⟩ := h'
  have e : ∀ (A B : ι → Matrix m m ℂ) (A' B' : κ → Matrix m m ℂ), (∑ i, A i ⊗ₖ (B i).map conj) * (∑ k, A' k ⊗ₖ (B' k).map conj)
      = ∑ i : ι × κ, (A i.1 * A' i.2) ⊗ₖ (B i.1 * B' i.2).map conj := by
    intro A B A' B'
    rw [Fintype.sum_prod_type, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← mul_kronecker_mul, Matrix.map_mul]
  exact ⟨ι × κ, inferInstance, fun i => X i.1 * X' i.2, fun i => Y i.1 * Y' i.2, e _ _ _ _, e _ _ _ _, e _ _ _ _⟩

theorem Tri.pow {P Q R : Matrix (m × m) (m × m) ℂ} (h : Tri P Q R) (N : ℕ) : Tri (P ^ N) (Q ^ N) (R ^ N) := by
  induction N with
  | zero => simp only [pow_zero]; exact Tri.one
  | succ N ih => simp only [pow_succ]; exact ih.mul h

theorem Tri.list {ι : Type} (l : List ι) (X : ι → Matrix (m × m) (m × m) ℂ) (h : ∀ i, Tri (X i) (X i) (X i)) :
    Tri (l.map X).prod (l.map X).prod (l.map X).prod := by
  induction l with
  | nil => simpa using Tri.one
  | cons i l ih => simpa using (h i).mul ih

omit [Fintype m] in
theorem Tri.gate (L : Matrix m m ℂ) (hL : L.map conj = L) (κ : ℝ) (hκ : 0 ≤ κ) :
    Tri (1 + κ • L ⊗ₖ L) (1 + κ • L ⊗ₖ L) (1 + κ • L ⊗ₖ L) := by
  have h : 1 + κ • L ⊗ₖ L = ∑ b : Bool, (if b then (1 : Matrix m m ℂ) else ((Real.sqrt κ : ℝ) : ℂ) • L) ⊗ₖ
      (if b then (1 : Matrix m m ℂ) else ((Real.sqrt κ : ℝ) : ℂ) • L).map conj := by
    have h1 : (((Real.sqrt κ : ℝ) : ℂ) • L).map conj = ((Real.sqrt κ : ℝ) : ℂ) • L := by
      ext i j
      have := congrFun (congrFun hL i) j
      simp only [map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal] at this ⊢
      rw [this]
    have h2 : ((Real.sqrt κ : ℝ) : ℂ) * ((Real.sqrt κ : ℝ) : ℂ) = κ := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hκ]
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
    rw [h1, map_conj_one, one_kronecker_one, smul_kronecker, kronecker_smul, smul_smul, h2]
    congr 1
  exact ⟨Bool, inferInstance, _, _, h, h, h⟩

omit [DecidableEq m] in
theorem Tri.schwarz {P Q R : Matrix (m × m) (m × m) ℂ} (h : Tri P Q R) : ‖trace Q‖ ^ 2 ≤ (trace P).re * (trace R).re := by
  obtain ⟨ι, _, X, Y, rfl, rfl, rfl⟩ := h
  have key : ∀ A B : ι → Matrix m m ℂ, trace (∑ i, A i ⊗ₖ (B i).map conj) = ∑ i, trace (A i) * conj (trace (B i)) := by
    intro A B
    rw [trace_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [trace_kronecker]; congr 1
    simp only [trace, diag_apply, map_apply, map_sum]
  have sq : ∀ A : ι → Matrix m m ℂ, (trace (∑ i, A i ⊗ₖ (A i).map conj)).re = ∑ i, ‖trace (A i)‖ ^ 2 := by
    intro A
    rw [key, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [sq, sq, key]
  calc _ ≤ (∑ i, ‖trace (X i)‖ * ‖trace (Y i)‖) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
        rw [norm_mul, RCLike.norm_conj]
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq _ _ _

/-- `X ↦ X ⊗ 1` and `X ↦ 1 ⊗ X` as homomorphisms of algebras. -/
def kl : Matrix m m ℂ →ₐ[ℂ] Matrix (m × m) (m × m) ℂ :=
  AlgHom.ofLinearMap { toFun := fun X => X ⊗ₖ 1, map_add' := fun X Y => add_kronecker X Y 1, map_smul' := fun r X => smul_kronecker r X 1 }
    one_kronecker_one (fun X Y => by simp [← mul_kronecker_mul])

def kr : Matrix m m ℂ →ₐ[ℂ] Matrix (m × m) (m × m) ℂ :=
  AlgHom.ofLinearMap { toFun := fun X => 1 ⊗ₖ X, map_add' := fun X Y => kronecker_add 1 X Y, map_smul' := fun r X => kronecker_smul r 1 X }
    one_kronecker_one (fun X Y => by simp [← mul_kronecker_mul])

theorem exp_kl (X : Matrix m m ℂ) : exp (X ⊗ₖ (1 : Matrix m m ℂ)) = exp X ⊗ₖ 1 :=
  (map_exp (kl (m := m)) (kl (m := m)).toLinearMap.continuous_of_finiteDimensional X).symm

theorem exp_kr (X : Matrix m m ℂ) : exp ((1 : Matrix m m ℂ) ⊗ₖ X) = 1 ⊗ₖ exp X :=
  (map_exp (kr (m := m)) (kr (m := m)).toLinearMap.continuous_of_finiteDimensional X).symm

theorem exp_conj' (X : Matrix m m ℂ) : exp (X.map conj) = (exp X).map conj := by
  have e : ∀ Y : Matrix m m ℂ, Y.map conj = Yᴴᵀ := fun Y => by ext; simp [conjTranspose_apply]
  rw [e, e, Matrix.exp_transpose, Matrix.exp_conjTranspose]

variable {κ : Type} [Fintype κ]

/-- The exponent for two copies. -/
def Ex (L : κ → Matrix m m ℂ) (p q : Matrix m m ℂ) : Matrix (m × m) (m × m) ℂ := p ⊗ₖ 1 + 1 ⊗ₖ q.map conj + ∑ k, L k ⊗ₖ L k

/-- One slice of the product formula. -/
noncomputable def sl (L : κ → Matrix m m ℂ) (p q : Matrix m m ℂ) (t : ℝ) : Matrix (m × m) (m × m) ℂ :=
  exp (t • (p ⊗ₖ (1 : Matrix m m ℂ))) * exp (t • ((1 : Matrix m m ℂ) ⊗ₖ q.map conj)) *
    ((univ : Finset κ).toList.map fun k => 1 + t • L k ⊗ₖ L k).prod

theorem sl_curve (L : κ → Matrix m m ℂ) (p q : Matrix m m ℂ) : Curve (sl L p q) (Ex L p q) := by
  have h : ∀ X : Matrix (m × m) (m × m) ℂ, Curve (fun t : ℝ => exp (t • X)) X := fun X => ⟨by simp, hasDerivAt_exp_smul_zero X⟩
  have h2 := Curve.list (univ : Finset κ).toList (fun k (t : ℝ) => 1 + t • L k ⊗ₖ L k) (fun k => L k ⊗ₖ L k) (fun k => Curve.linear _)
  have h3 := ((h (p ⊗ₖ (1 : Matrix m m ℂ))).mul (h ((1 : Matrix m m ℂ) ⊗ₖ q.map conj))).mul h2
  rw [Finset.sum_map_toList] at h3
  exact h3

theorem sl_limit [Nonempty m] (L : κ → Matrix m m ℂ) (p q : Matrix m m ℂ) :
    Tendsto (fun N : ℕ => sl L p q (1 / ((N : ℝ) + 1)) ^ (N + 1)) atTop (𝓝 (exp (Ex L p q))) := by
  have h := chernoff (sl_curve L p q).1 (sl_curve L p q).2 (δ := fun N : ℕ => 1 / ((N : ℝ) + 1)) (fun N => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat (a := fun N => N + 1) (s := 1) (by
      refine tendsto_const_nhds.congr fun N => ?_
      have : ((N : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp)
  rwa [one_smul] at h

theorem sl_tri (L : κ → Matrix m m ℂ) (hL : ∀ k, (L k).map conj = L k) (p q : Matrix m m ℂ) (t : ℝ) (ht : 0 ≤ t) :
    Tri (sl L p p t) (sl L p q t) (sl L q q t) := by
  refine Tri.mul ?_ (Tri.list _ _ fun k => Tri.gate _ (hL k) t ht)
  have e : ∀ a b : Matrix m m ℂ, exp (t • (a ⊗ₖ (1 : Matrix m m ℂ))) * exp (t • ((1 : Matrix m m ℂ) ⊗ₖ b.map conj))
      = exp (t • a) ⊗ₖ (exp (t • b)).map conj := by
    intro a b
    have e1 : t • (a ⊗ₖ (1 : Matrix m m ℂ)) = (t • a) ⊗ₖ 1 := by ext i j; simp [kroneckerMap_apply, mul_assoc]
    have e2 : t • ((1 : Matrix m m ℂ) ⊗ₖ b.map conj) = 1 ⊗ₖ (t • b).map conj := by
      ext i j; simp only [kroneckerMap_apply, Matrix.smul_apply, map_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]; ring
    rw [e1, e2, exp_kl, exp_kr, exp_conj', ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [e, e, e]
  exact Tri.single _ _

/-- **The gluing inequality.** -/
theorem glue [Nonempty m] (L : κ → Matrix m m ℂ) (hL : ∀ k, (L k).map conj = L k) (p q : Matrix m m ℂ) :
    ‖trace (exp (Ex L p q))‖ ^ 2 ≤ (trace (exp (Ex L p p))).re * (trace (exp (Ex L q q))).re := by
  have tr : ∀ a b : Matrix m m ℂ, Tendsto (fun N : ℕ => trace (sl L a b (1 / ((N : ℝ) + 1)) ^ (N + 1))) atTop (𝓝 (trace (exp (Ex L a b)))) :=
    fun a b => ((continuous_id.matrix_trace).tendsto _).comp (sl_limit L a b)
  refine le_of_tendsto_of_tendsto ((tr p q).norm.pow 2)
    (((Complex.continuous_re.tendsto _).comp (tr p p)).mul ((Complex.continuous_re.tendsto _).comp (tr q q))) ?_
  exact Eventually.of_forall fun N => ((sl_tri L hL p q _ (by positivity)).pow _).schwarz

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- A positive semidefinite real matrix is `Bᵀ B`. -/
theorem exists_root {G : Matrix Λ Λ ℝ} (hG : G.PosSemidef) : ∃ B : Matrix Λ Λ ℝ, G = Bᴴ * B := by
  have h := hG.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at h
  set U : Matrix Λ Λ ℝ := (hG.1.eigenvectorUnitary : Matrix Λ Λ ℝ)
  refine ⟨diagonal (fun k => Real.sqrt (hG.1.eigenvalues k)) * Uᴴ, ?_⟩
  have e : diagonal (fun k => Real.sqrt (hG.1.eigenvalues k)) * diagonal (fun k => Real.sqrt (hG.1.eigenvalues k))
      = diagonal (RCLike.ofReal ∘ hG.1.eigenvalues) := by
    rw [diagonal_mul_diagonal]; congr 1; funext k
    exact Real.mul_self_sqrt (hG.eigenvalues_nonneg k)
  rw [conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, star_trivial, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), e,
    ← Matrix.mul_assoc]
  exact h

/-- **The gluing inequality for a positive semidefinite coupling.** -/
theorem glue_psd [Nonempty m] {G : Matrix Λ Λ ℝ} (hG : G.PosSemidef) (n : Λ → Matrix m m ℂ) (hn : ∀ x, (n x).map conj = n x) (p q : Matrix m m ℂ)
    (E : Matrix m m ℂ → Matrix m m ℂ → Matrix (m × m) (m × m) ℂ)
    (hE : ∀ a b, E a b = a ⊗ₖ 1 + 1 ⊗ₖ b.map conj + ∑ x, ∑ y, (G x y : ℂ) • (n x ⊗ₖ n y)) :
    Zp (E p q) ^ 2 ≤ Zp (E p p) * Zp (E q q) := by
  obtain ⟨B, hB⟩ := exists_root hG
  set L : Λ → Matrix m m ℂ := fun k => ∑ x, (B k x : ℂ) • n x with hLdef
  have hL : ∀ k, (L k).map conj = L k := by
    intro k; ext i j
    simp only [hLdef, map_apply, Matrix.sum_apply, Matrix.smul_apply, map_sum, smul_eq_mul, map_mul, Complex.conj_ofReal]
    exact sum_congr rfl fun x _ => by rw [show conj (n x i j) = n x i j from congrFun (congrFun (hn x) i) j]
  have e : ∀ a b, E a b = Ex L a b := by
    intro a b
    rw [hE, Ex]; congr 1
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, hLdef, smul_eq_mul, sum_mul_sum]
    have h1 : ∀ x y, (G x y : ℂ) = ∑ k, (B k x : ℂ) * (B k y : ℂ) := by
      intro x y; rw [hB, Matrix.mul_apply]; push_cast; exact sum_congr rfl fun k _ => by simp
    calc _ = ∑ x, ∑ y, ∑ k, (B k x : ℂ) * (B k y : ℂ) * (n x i i' * n y j j') :=
          sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [h1, sum_mul]
      _ = ∑ x, ∑ k, ∑ y, (B k x : ℂ) * (B k y : ℂ) * (n x i i' * n y j j') := sum_congr rfl fun x _ => sum_comm
      _ = ∑ k, ∑ x, ∑ y, (B k x : ℂ) * (B k y : ℂ) * (n x i i' * n y j j') := sum_comm
      _ = _ := sum_congr rfl fun k _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have h := glue L hL p q
  rw [e, e, e, Zp, Zp, Zp]
  refine le_trans ?_ h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

end NoHallState
