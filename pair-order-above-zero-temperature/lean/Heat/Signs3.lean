import Heat.Signs2

/-!
# The thermal traces as sums over the signs: the two formulas

`trace_signs`: `Tr exp(τ ∑ (T_l + T_l⁺)) = ∑_c ∏_b 4 π(c_b) · (Tr exp(2 τ ∑ c_l X_l))²` in the sector `g`. `trace_signs_pair`: the same with `q_x⁺ q_y`.
-/

open Finset Matrix
open scoped symmDiff Kronecker

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

namespace Heat
open Slot

/-- The exponential of a sum over two factors of a tensor product. -/
theorem exp_kron {m : Type} [Fintype m] [DecidableEq m] (A B : Matrix m m ℂ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix m m ℂ) + (1 : Matrix m m ℂ) ⊗ₖ B) = NormedSpace.exp A ⊗ₖ NormedSpace.exp B := by
  have hc : Commute (A ⊗ₖ (1 : Matrix m m ℂ)) ((1 : Matrix m m ℂ) ⊗ₖ B) := by
    change _ * _ = _ * _; rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  let F₁ : Matrix m m ℂ →ₗ[ℂ] Matrix (m × m) (m × m) ℂ := { toFun := fun X => X ⊗ₖ 1, map_add' := fun X Y => add_kronecker _ _ _, map_smul' := fun r X => smul_kronecker _ _ _ }
  let F₂ : Matrix m m ℂ →ₗ[ℂ] Matrix (m × m) (m × m) ℂ := { toFun := fun X => 1 ⊗ₖ X, map_add' := fun X Y => kronecker_add _ _ _, map_smul' := fun r X => kronecker_smul _ _ _ }
  have h1 := exp_intertwine F₁ (A ⊗ₖ 1) A fun X => by change _ * (X ⊗ₖ 1) = (A * X) ⊗ₖ 1; rw [← mul_kronecker_mul, Matrix.one_mul]
  have h2 := exp_intertwine F₂ (1 ⊗ₖ B) B fun X => by change _ * (1 ⊗ₖ X) = 1 ⊗ₖ (B * X); rw [← mul_kronecker_mul, Matrix.one_mul]
  have o1 : F₁ 1 = 1 := one_kronecker_one
  have o2 : F₂ 1 = 1 := one_kronecker_one
  rw [o1, mul_one] at h1; rw [o2, mul_one] at h2
  refine (Matrix.exp_add_of_commute _ _ hc).trans ((congrArg₂ (· * ·) h1 h2).trans ?_)
  change (_ ⊗ₖ 1) * (1 ⊗ₖ _) = _; rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]; rfl

section Main
variable {M L : ℕ} [NeZero L]

/-- The projection onto the signs `c` of all bonds. -/
noncomputable def QQ (c : Bond 3 L → SignType) : Matrix (Bond 3 L → Bool × Bool) (Bond 3 L → Bool × Bool) ℂ := ten fun b => qs (c b)

theorem QQ_u2 (c : Bond 3 L → SignType) (b : Bond 3 L) : site b u2 * QQ c = ((c b : ℝ) : ℂ) • QQ c := by
  unfold QQ; rw [site_ten, ten_mul]
  ext η ζ; rw [Matrix.smul_apply, smul_eq_mul]; unfold ten
  rw [← mul_prod_erase univ _ (mem_univ b), ← mul_prod_erase univ (fun x => qs (c x) (η x) (ζ x)) (mem_univ b), ← mul_assoc]
  congr 1
  · rw [Pi.mul_apply, if_pos rfl, u2_qs]; rfl
  · refine prod_congr rfl fun y hy => ?_
    rw [Pi.mul_apply, if_neg (ne_of_mem_erase hy), Matrix.one_mul]
theorem QQ_sum : ∑ c : Bond 3 L → SignType, QQ c = 1 := by
  rw [← ten_one]; ext η ζ; rw [Matrix.sum_apply]; unfold QQ ten
  have := Finset.prod_univ_sum (fun _ : Bond 3 L => (univ : Finset SignType)) fun b a => qs a (η b) (ζ b)
  rw [Fintype.piFinset_univ] at this
  rw [← this]; refine prod_congr rfl fun b _ => ?_
  have h := congrFun (congrFun qs_sum (η b)) (ζ b)
  rw [Matrix.sum_apply] at h; rw [h]; rfl
theorem QQ_trace (c : Bond 3 L → SignType) : (QQ c).trace = ((∏ b, 4 * signProb (c b) : ℝ) : ℂ) := by
  unfold QQ; rw [ten_trace]; push_cast; exact prod_congr rfl fun b _ => by rw [qs_trace]; push_cast; rfl

/-- The matrix `m` on the spins of both groups with the signs `c`. -/
noncomputable def Ξ (c : Bond 3 L → SignType) : Matrix ((Vertex L → Sp M) × (Vertex L → Sp M)) ((Vertex L → Sp M) × (Vertex L → Sp M)) ℂ →ₗ[ℂ]
    Matrix (Vertex L → Cf M) (Vertex L → Cf M) ℂ where
  toFun m := (m ⊗ₖ QQ c).submatrix XG XG
  map_add' m m' := by rw [add_kronecker]; rfl
  map_smul' r m := by rw [smul_kronecker]; rfl

theorem Ξ_trace (c : Bond 3 L → SignType) (m : Matrix ((Vertex L → Sp M) × (Vertex L → Sp M)) ((Vertex L → Sp M) × (Vertex L → Sp M)) ℂ) :
    (Ξ c m).trace = ((∏ b, 4 * signProb (c b) : ℝ) : ℂ) * m.trace := by
  change ((m ⊗ₖ QQ c).submatrix XG XG).trace = _
  have : ((m ⊗ₖ QQ c).submatrix (XG (M := M) (L := L)) XG).trace = (m ⊗ₖ QQ c).trace := by
    unfold Matrix.trace; exact Equiv.sum_comp XG fun i => (m ⊗ₖ QQ c) i i
  rw [this, trace_kronecker, QQ_trace, mul_comm]
theorem Ξ_sum : ∑ c : Bond 3 L → SignType, Ξ (M := M) c 1 = 1 := by
  have : ∑ c : Bond 3 L → SignType, Ξ (M := M) c 1 = ((1 : Matrix ((Vertex L → Sp M) × (Vertex L → Sp M)) ((Vertex L → Sp M) × (Vertex L → Sp M)) ℂ) ⊗ₖ ∑ c : Bond 3 L → SignType, QQ c).submatrix XG XG := by
    ext a b
    rw [Matrix.sum_apply, submatrix_apply, kroneckerMap_apply, Matrix.sum_apply, mul_sum]; rfl
  rw [this, QQ_sum]; ext a b
  rw [submatrix_apply, kroneckerMap_apply, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply, ind_mul]
  exact if_congr (Prod.ext_iff.symm.trans XG.injective.eq_iff) rfl rfl

/-- Matrices that act on the spins only. -/
theorem act_spin (c : Bond 3 L → SignType) (A m : Matrix ((Vertex L → Sp M) × (Vertex L → Sp M)) ((Vertex L → Sp M) × (Vertex L → Sp M)) ℂ) :
    (A ⊗ₖ (1 : Matrix (Bond 3 L → Bool × Bool) (Bond 3 L → Bool × Bool) ℂ)).submatrix XG XG * Ξ c m = Ξ c (A * m) := by
  change _ * (m ⊗ₖ QQ c).submatrix XG XG = ((A * m) ⊗ₖ QQ c).submatrix XG XG
  rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

variable (hL : ∀ (v : Vertex L) (j : Fin 3), v ≠ v + unit j)
include hL

theorem act_hops (g : Vertex L → Bool) (c : Bond 3 L → SignType) (m : Matrix ((Vertex L → Sp M) × (Vertex L → Sp M)) ((Vertex L → Sp M) × (Vertex L → Sp M)) ℂ) :
    (∑ v, ∑ j, hopC (M := M) g v j) * Ξ c m = Ξ c ((∑ f : Bool, pf f ((2 : ℂ) • hop (spin₁ M) (spin₂ M) g c)) * m) := by
  have one : ∀ v j, hopC (M := M) g v j * Ξ c m = Ξ c ((((c (v, j) : ℝ) * on g v * on g (v + unit j) : ℝ) : ℂ) • ((∑ f : Bool, pf f ((2 : ℂ) • xx (M := M) (v, j))) * m)) := by
    intro v j
    rw [hopC_eq g v j (hL v j)]
    change _ * (m ⊗ₖ QQ c).submatrix XG XG = (_ ⊗ₖ QQ c).submatrix XG XG
    rw [submatrix_mul_equiv, ← mul_kronecker_mul, QQ_u2, kronecker_smul, ← smul_kronecker, Matrix.smul_mul, smul_smul]
    congr 3; push_cast; ring
  rw [sum_mul]; simp only [sum_mul, one, ← map_sum]
  congr 1
  simp only [← Matrix.smul_mul, ← Matrix.sum_mul]; congr 1
  have e : hop (spin₁ M) (spin₂ M) g c = ∑ v : Vertex L, ∑ j, (((c (v, j) : ℝ) * on g v * on g (v + unit j) : ℝ) : ℂ) • xx (M := M) (v, j) := by
    unfold hop; rw [Fintype.sum_prod_type]; rfl
  rw [e]
  simp only [smul_sum, pf_sum, smul_sum]
  rw [sum_congr rfl fun v _ => sum_comm, sum_comm]
  refine sum_congr rfl fun f _ => sum_congr rfl fun v _ => sum_congr rfl fun j _ => ?_
  rw [smul_comm (2 : ℂ), pf_smul, pf_smul, pf_smul]

theorem exp_hops (g : Vertex L → Bool) (c : Bond 3 L → SignType) (τ : ℝ) : NormedSpace.exp (((τ : ℝ) : ℂ) • ∑ v, ∑ j, hopC (M := M) g v j) * Ξ c 1
    = Ξ c (NormedSpace.exp (((2 * τ : ℝ) : ℂ) • hop (spin₁ M) (spin₂ M) g c) ⊗ₖ NormedSpace.exp (((2 * τ : ℝ) : ℂ) • hop (spin₁ M) (spin₂ M) g c)) := by
  set A := ((2 * τ : ℝ) : ℂ) • hop (spin₁ M) (spin₂ M) g c with hA
  have e : A ⊗ₖ (1 : Matrix (Vertex L → Sp M) (Vertex L → Sp M) ℂ) + (1 : Matrix (Vertex L → Sp M) (Vertex L → Sp M) ℂ) ⊗ₖ A
      = ((τ : ℝ) : ℂ) • ∑ f : Bool, pf f ((2 : ℂ) • hop (spin₁ M) (spin₂ M) g c) := by
    have h2 : ((τ : ℝ) : ℂ) * 2 = ((2 * τ : ℝ) : ℂ) := by push_cast; ring
    rw [Fintype.sum_bool, smul_add, ← pf_smul, ← pf_smul, smul_smul, h2, add_comm]; rfl
  have h := exp_intertwine (Ξ c) (((τ : ℝ) : ℂ) • ∑ v, ∑ j, hopC (M := M) g v j)
    (A ⊗ₖ (1 : Matrix (Vertex L → Sp M) (Vertex L → Sp M) ℂ) + (1 : Matrix (Vertex L → Sp M) (Vertex L → Sp M) ℂ) ⊗ₖ A) fun m => by
      rw [e, Matrix.smul_mul, act_hops hL, Matrix.smul_mul, map_smul]
  exact h.trans (congrArg (Ξ c) (exp_kron A A))

/-- **The partition function of a sector.** -/
theorem trace_signs (g : Vertex L → Bool) (τ : ℝ) : (NormedSpace.exp (((τ : ℝ) : ℂ) • ∑ v, ∑ j, hopC (M := M) g v j)).trace
    = ∑ c : Bond 3 L → SignType, ((∏ b, 4 * signProb (c b) : ℝ) : ℂ) * (NormedSpace.exp (((2 * τ : ℝ) : ℂ) • hop (spin₁ M) (spin₂ M) g c)).trace ^ 2 := by
  rw [← Matrix.mul_one (NormedSpace.exp _), ← Ξ_sum, mul_sum, trace_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [exp_hops hL, Ξ_trace, trace_kronecker, sq]

omit hL in
/-- The removal of a pair in the new coordinates. -/
theorem qq_eq [NeZero M] : (qq : Matrix (Cf M) (Cf M) ℂ) = ((site false (site 0 (flm true)) * site true (site 0 (flm true))) ⊗ₖ (1 : Matrix (Dir 3 → Bool) (Dir 3 → Bool) ℂ)).submatrix E0 E0 := by
  have one : ∀ f : Bool, ∑ ε : Bool, tg (fun A => decide (orb f 0 ∈ A) = true ∧ decide (fwd 0 ∈ A) = ε) (orb f 0) (fwd 0)
      = (site f (site (0 : Fin M) (flm true)) ⊗ₖ site ((0, true) : Dir 3) (flm true + flm false)).submatrix E0 E0 := by
    intro f
    rw [Fintype.sum_bool, tg_eq f 0 (0, true) (fwd 0) (by simp) true true, tg_eq f 0 (0, true) (fwd 0) (by simp) true false, site_add, kronecker_add]; rfl
  have sq1 : (flm true + flm false) * (flm true + flm false) = 1 := by
    ext a b; rw [Matrix.mul_apply, Fintype.sum_bool]; cases a <;> cases b <;> simp [flm]
  have prod : (∑ ε : Bool, tg (fun A => decide (orb false 0 ∈ A) = true ∧ decide (fwd 0 ∈ A) = ε) (orb false 0) (fwd 0))
      * (∑ ε : Bool, tg (fun A => decide (orb true 0 ∈ A) = true ∧ decide (fwd 0 ∈ A) = ε) (orb true 0) (fwd 0)) = (qq : Matrix (Cf M) (Cf M) ℂ) := by
    have e : ∀ f : Bool, (∑ ε : Bool, tg (fun A => decide (orb f 0 ∈ A) = true ∧ decide (fwd 0 ∈ A) = ε) (orb f 0) (fwd 0) : Matrix (Cf M) (Cf M) ℂ)
        = Matrix.of fun a' a : Cf M => if orb f 0 ∈ a.1 ∧ a'.1 = a.1 ∆ {orb f 0, fwd 0} then (1 : ℂ) else 0 := by
      intro f; ext a' a; rw [Fintype.sum_bool, Matrix.add_apply, Matrix.of_apply]; unfold tg
      by_cases h1 : orb f 0 ∈ a.1 <;> by_cases h2 : fwd 0 ∈ a.1 <;> simp [h1, h2]
    rw [e, e]; ext a' a; rw [Matrix.mul_apply]; simp only [Matrix.of_apply]
    have hoe : (orb true 0 : Slot M) ≠ fwd 0 := by simp
    rw [sum_eq_single (⟨a.1 ∆ {orb true 0, fwd 0}, toggle_even a.1 a.2 _ _ hoe⟩ : Cf M) (fun b _ hb => by
      rw [if_neg (c := orb true 0 ∈ a.1 ∧ b.1 = _) fun h => hb (Subtype.ext h.2), mul_zero]) (by simp)]
    unfold qq tg; rw [ind_mul]; refine if_congr ?_ rfl rfl
    have h1 : orb false 0 ∈ a.1 ∆ {orb true 0, fwd 0} ↔ orb false 0 ∈ a.1 := by rw [toggle_mem]; simp
    have h2 : (a.1 ∆ {orb true 0, fwd 0}) ∆ {orb false 0, fwd 0} = a.1 ∆ ({orb false 0, orb true 0} : Finset (Slot M)) := by
      ext s; rw [toggle_mem, toggle_mem, toggle_mem]
      by_cases s1 : s = orb true 0
      · subst s1; simp
      by_cases s2 : s = orb false 0
      · subst s2; simp
      by_cases s3 : s = fwd 0
      · subst s3; simp
      simp [s1, s2, s3]
    simp only [h1, h2, and_true]; tauto
  rw [← prod, one, one, submatrix_mul_equiv, ← mul_kronecker_mul, site_mulA, sq1, site_one]

omit hL in
theorem site_qq [NeZero M] (y : Vertex L) : site y (qq : Matrix (Cf M) (Cf M) ℂ)
    = ((site y (site 0 (flm true)) ⊗ₖ site y (site 0 (flm true))) ⊗ₖ (1 : Matrix (Bond 3 L → Bool × Bool) (Bond 3 L → Bool × Bool) ℂ)).submatrix XG XG := by
  rw [qq_eq, site_kron, site_one, ← site_mulA, grp, grp, submatrix_mul_equiv]
  unfold pf; rw [if_neg (by simp), if_pos rfl, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have o : (1 : Matrix (Vertex L → Dir 3 → Bool) (Vertex L → Dir 3 → Bool) ℂ) = (1 : Matrix (Bond 3 L → Bool × Bool) (Bond 3 L → Bool × Bool) ℂ).submatrix (halves (d := 3) (L := L) Bool) (halves (d := 3) (L := L) Bool) :=
    (submatrix_one_equiv _).symm
  rw [o]; rfl

/-- **The correlation of the pairs in a sector.** -/
theorem trace_signs_pair [NeZero M] (g : Vertex L → Bool) (τ : ℝ) (x y : Vertex L) :
    (site x (gm qq.conjTranspose (g x)) * (site y (gm qq (g y)) * NormedSpace.exp (((τ : ℝ) : ℂ) • ∑ v, ∑ j, hopC (M := M) g v j))).trace
    = ∑ c : Bond 3 L → SignType, ((∏ b, 4 * signProb (c b) : ℝ) : ℂ) * (((on g x * on g y : ℝ) : ℂ) *
      (site x (site 0 (flm false)) * (site y (site 0 (flm true)) * NormedSpace.exp (((2 * τ : ℝ) : ℂ) • hop (spin₁ M) (spin₂ M) g c))).trace ^ 2) := by
  have cx : site x (qq : Matrix (Cf M) (Cf M) ℂ).conjTranspose
      = ((site x (site 0 (flm false)) ⊗ₖ site x (site 0 (flm false))) ⊗ₖ (1 : Matrix (Bond 3 L → Bool × Bool) (Bond 3 L → Bool × Bool) ℂ)).submatrix XG XG := by
    rw [← site_conj, site_qq, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one]
    simp only [site_conj, flm_conj, Bool.not_true]
  rw [← Matrix.mul_one (NormedSpace.exp _), ← Ξ_sum, mul_sum, mul_sum, mul_sum, trace_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [exp_hops hL, gm_smul, gm_smul, site_smul, site_smul, cx, site_qq, Matrix.smul_mul, Matrix.smul_mul, act_spin, Matrix.mul_smul, act_spin, ← mul_kronecker_mul, ← mul_kronecker_mul,
    smul_smul, trace_smul, Ξ_trace, trace_kronecker, smul_eq_mul]
  push_cast; ring

end Main
end Heat
