/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoChargedOrder.Ground
import NoChargedOrder.Examples

/-!
# The ground state with `m` up and `m` down electrons

`PairState.lim`, `PairState.smul`: the properties pass to limits and multiples.  `ground_state`: for `T → ∞` the normalised vectors `e^{-TH} (B*)^m |0⟩` converge to a
vector `Ω` with `m` up and `m` down electrons, `H Ω = E Ω`, and no eigenvector with these numbers of electrons has a lower energy (Lemma 4.1 (iii) of the
paper; the last statement uses that `e^{-TH}` keeps positive semidefinite matrices).
-/

open Matrix Finset NormedSpace Filter Topology
open scoped ComplexConjugate Kronecker ComplexOrder

namespace NoChargedOrder

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-! ### Limits of states -/

theorem MP.lim' {m : Type} [Fintype m] {ι : Type} {l : Filter ι} [l.NeBot] {X : ι → Matrix (m × m) (m × m) ℂ} {E : Matrix (m × m) (m × m) ℂ}
    (h : ∀ᶠ N in l, MP (X N)) (hlim : Tendsto X l (𝓝 E)) : MP E := by
  have tr : ∀ w, Tendsto (fun N => trace (X N * w)) l (𝓝 (trace (E * w))) := fun w =>
    ((continuous_id.matrix_mul continuous_const).matrix_trace.tendsto E).comp hlim
  intro u v hu hv
  refine ⟨ge_of_tendsto (tr _) (h.mono fun N hN => (hN u v hu hv).1), ?_⟩
  exact le_of_tendsto_of_tendsto ((tr _).norm.pow 2)
    (((Complex.continuous_re.tendsto _).comp (tr _)).mul ((Complex.continuous_re.tendsto _).comp (tr _)))
    (h.mono fun N hN => (hN u v hu hv).2)

theorem PairState.smul {ρ : Matrix (Conf Λ) (Conf Λ) ℂ} (h : PairState ρ) {a : ℝ} (ha : 0 < a) : PairState ((a : ℂ) • ρ) where
  psd := h.psd.smul (Complex.zero_le_real.2 ha.le)
  ne := by rw [trace_smul, smul_eq_mul]; exact mul_ne_zero (by exact_mod_cast ha.ne') h.ne
  mp u v hu hv := by
    obtain ⟨h1, h2⟩ := h.mp u v hu hv
    simp only [smul_mul_assoc, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, mul_pow]
    refine ⟨mul_nonneg (Complex.zero_le_real.2 ha.le) h1, ?_⟩
    calc _ ≤ a ^ 2 * ((trace (ρ * u ⊗ₖ u)).re * (trace (ρ * v ⊗ₖ v)).re) := by gcongr
      _ = _ := by ring
  cons := h.cons.smul_right _
  zeros f g f' g' hf hg hf' hg' z z₁ w hz hw := by
    have := h.zeros f g f' g' hf hg hf' hg' z z₁ w hz hw
    simp only [smul_mul_assoc, trace_smul, smul_eq_mul, norm_mul]
    calc _ ≤ ‖(a : ℂ)‖ * ((1 + ‖z₁ - z‖ / z.re) ^ (2 * Fintype.card Λ + 2) * ‖trace (ρ * src f g f' g' z w)‖) := by gcongr
      _ = _ := by ring

theorem PairState.lim {ι : Type} {l : Filter ι} [l.NeBot] {X : ι → Matrix (Conf Λ) (Conf Λ) ℂ} {ρ : Matrix (Conf Λ) (Conf Λ) ℂ}
    (h : ∀ᶠ i in l, PairState (X i)) (hl : Tendsto X l (𝓝 ρ)) (hne : trace ρ ≠ 0) : PairState ρ where
  psd := posSemidef_is_closed.mem_of_tendsto hl (h.mono fun _ hi => hi.psd)
  ne := hne
  mp := MP.lim' (h.mono fun _ hi => hi.mp) hl
  cons := by
    have h1 : Tendsto (fun i => Gn * X i) l (𝓝 (Gn * ρ)) := tendsto_const_nhds.mul hl
    have h2 : Tendsto (fun i => X i * Gn) l (𝓝 (ρ * Gn)) := hl.mul tendsto_const_nhds
    exact tendsto_nhds_unique (h1.congr' (h.mono fun _ hi => hi.cons)) h2
  zeros f g f' g' hf hg hf' hg' := Ineq.lim f g f' g' (h.mono fun _ hi => hi.zeros f g f' g' hf hg hf' hg') hl

/-! ### The limit of the heat flow of a Hermitian matrix -/

section Heat
variable {n : Type} [Fintype n] [DecidableEq n]

theorem herm_diag (H : Matrix n n ℂ) (hH : H.IsHermitian) : ∃ (V : Matrix n n ℂ) (d : n → ℝ), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
    H = V * diagonal (fun i => (d i : ℂ)) * Vᴴ ∧ ∀ s : ℝ, exp (-((s : ℂ) • H)) = V * diagonal (fun i => ((Real.exp (-(s * d i)) : ℝ) : ℂ)) * Vᴴ := by
  set V : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hV
  have h1 : Vᴴ * V = 1 := mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
  have h2 : V * Vᴴ = 1 := mem_unitaryGroup_iff.1 hH.eigenvectorUnitary.2
  have h3 : H = V * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Vᴴ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  refine ⟨V, hH.eigenvalues, h1, h2, h3, fun s => ?_⟩
  have hinv : V⁻¹ = Vᴴ := inv_eq_right_inv h2
  have hu : IsUnit V := IsUnit.of_mul_eq_one _ h2
  have e : -((s : ℂ) • H) = V * diagonal (fun i => ((-(s * hH.eigenvalues i) : ℝ) : ℂ)) * V⁻¹ := by
    rw [hinv]
    nth_rewrite 1 [h3]
    rw [← smul_mul_assoc, ← mul_smul_comm, ← neg_mul, ← mul_neg, ← diagonal_smul, diagonal_neg]
    congr 3; ext i; simp
  rw [e, Matrix.exp_conj _ _ hu, Matrix.exp_diagonal, hinv]
  congr 3; ext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

/-- `e^{sE} e^{-sH} ph` converges to an eigenvector with the eigenvalue `E`. -/
theorem heat_limit (H : Matrix n n ℂ) (hH : H.IsHermitian) (ph : n → ℂ) (hp : ph ≠ 0) : ∃ (E : ℝ) (χ : n → ℂ), χ ≠ 0 ∧ H *ᵥ χ = (E : ℂ) • χ ∧
    Tendsto (fun s : ℝ => ((Real.exp (s * E) : ℝ) : ℂ) • (exp (-((s : ℂ) • H)) *ᵥ ph)) atTop (𝓝 χ) := by
  obtain ⟨V, d, h1, h2, h3, h4⟩ := herm_diag H hH
  set k := Vᴴ *ᵥ ph with hk
  have hk0 : ∃ i, k i ≠ 0 := by
    by_contra hc
    push Not at hc
    have h5 : k = 0 := funext hc
    apply hp
    calc ph = V *ᵥ k := by rw [hk, mulVec_mulVec, h2, one_mulVec]
      _ = 0 := by rw [h5, mulVec_zero]
  obtain ⟨i0, hi0, hmin⟩ := (univ.filter fun i => k i ≠ 0).exists_min_image d (by obtain ⟨i, hi⟩ := hk0; exact ⟨i, by simpa using hi⟩)
  have hi0 : k i0 ≠ 0 := by simpa using hi0
  have hmin : ∀ i, k i ≠ 0 → d i0 ≤ d i := fun i hi => hmin i (by simpa using hi)
  set w : n → ℂ := fun i => if d i = d i0 then k i else 0 with hw
  have hV : Vᴴ *ᵥ (V *ᵥ w) = w := by rw [mulVec_mulVec, h1, one_mulVec]
  refine ⟨d i0, V *ᵥ w, fun h0 => ?_, ?_, ?_⟩
  · rw [h0, mulVec_zero] at hV
    have := congrFun hV i0
    simp [hw] at this
    exact hi0 this.symm
  · rw [h3, ← mulVec_mulVec, hV, ← mulVec_mulVec, ← mulVec_smul]
    congr 1; ext i
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hw]
    simp only
    split_ifs with hi
    · rw [hi]
    · simp
  · have e : ∀ s : ℝ, ((Real.exp (s * d i0) : ℝ) : ℂ) • (exp (-((s : ℂ) • H)) *ᵥ ph) = V *ᵥ fun i => ((Real.exp (-(s * (d i - d i0))) : ℝ) : ℂ) * k i := by
      intro s
      rw [h4, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_smul]
      congr 1; ext i
      rw [Pi.smul_apply, mulVec_diagonal, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 3; ring
    simp only [e]
    have hc : Continuous fun x : n → ℂ => V *ᵥ x := V.mulVecLin.continuous_of_finiteDimensional
    refine (hc.tendsto w).comp (tendsto_pi_nhds.2 fun i => ?_)
    simp only [hw]
    by_cases hki : k i = 0
    · simp [hki]
    · split_ifs with hi
      · simp [hi]
      · have h5 : 0 < d i - d i0 := sub_pos.2 (lt_of_le_of_ne (hmin i hki) (Ne.symm hi))
        have h6 : Tendsto (fun s : ℝ => Real.exp (-(s * (d i - d i0)))) atTop (𝓝 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const h5)
        have h7 : Tendsto (fun s : ℝ => ((Real.exp (-(s * (d i - d i0))) : ℝ) : ℂ)) atTop (𝓝 0) := by
          exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp h6
        simpa using h7.mul_const (k i)

open scoped Matrix.Norms.Operator in
theorem exp_eigen (H : Matrix n n ℂ) (ψ : n → ℂ) (E : ℝ) (h : H *ᵥ ψ = (E : ℂ) • ψ) (s : ℝ) :
    exp (-((s : ℂ) • H)) *ᵥ ψ = ((Real.exp (-(s * E)) : ℝ) : ℂ) • ψ := by
  let L : Matrix n n ℂ →ₗ[ℂ] (n → ℂ) :=
    { toFun := fun X => X *ᵥ ψ
      map_add' := fun X Y => add_mulVec X Y ψ
      map_smul' := fun r X => smul_mulVec r X ψ }
  set g : ℂ → (n → ℂ) := fun s => Complex.exp (s * E) • (exp (s • (-H)) *ᵥ ψ) with hg
  have hd : ∀ s, HasDerivAt g 0 s := by
    intro s
    have h1 := (L.toContinuousLinearMap.hasFDerivAt (x := exp (s • (-H)))).comp_hasDerivAt s (hasDerivAt_exp_smul_const (𝕂 := ℂ) (-H) s)
    have h2 : HasDerivAt (fun s : ℂ => exp (s • (-H)) *ᵥ ψ) ((exp (s • (-H)) * -H) *ᵥ ψ) s := h1
    have h3 : HasDerivAt (fun s : ℂ => Complex.exp (s * E)) (Complex.exp (s * E) * E) s := by
      simpa using ((hasDerivAt_id s).mul_const (E : ℂ)).cexp
    refine (h3.smul h2).congr_deriv ?_
    rw [← mulVec_mulVec, neg_mulVec, h, mulVec_neg, mulVec_smul, smul_neg, smul_smul]
    exact neg_add_cancel _
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) (s : ℂ) 0
  simp only [hg, zero_mul, Complex.exp_zero, zero_smul, exp_zero, one_mulVec, one_smul] at hc
  have e1 : (s : ℂ) • (-H) = -((s : ℂ) • H) := smul_neg _ _
  rw [e1] at hc
  calc _ = Complex.exp (-(s * E)) • (Complex.exp (s * E) • (exp (-((s : ℂ) • H)) *ᵥ ψ)) := by
        rw [smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]
    _ = _ := by rw [hc]; congr 1; push_cast; rfl

end Heat

/-! ### Particle numbers -/

theorem HasType.star {X : Matrix (Conf Λ) (Conf Λ) ℂ} {p q : ℤ} (hX : HasType X p q) : HasType Xᴴ (-p) (-q) := by
  have hN : ∀ s : Spin, (Nop s : Matrix (Conf Λ) (Conf Λ) ℂ)ᴴ = Nop s := fun s => by
    rw [Nop, conjTranspose_sum]; exact sum_congr rfl fun x _ => by rw [num, conjTranspose_mul, conjTranspose_conjTranspose]
  have k : ∀ (s : Spin) (a : ℤ), Nop s * X - X * Nop s = -(a : ℂ) • X → Nop s * Xᴴ - Xᴴ * Nop s = -((-a : ℤ) : ℂ) • Xᴴ := by
    intro s a h1
    have h2 := congrArg conjTranspose h1
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hN, conjTranspose_smul] at h2
    rw [← neg_sub, h2, ← neg_smul]
    congr 1; simp
  exact ⟨k _ _ hX.1, k _ _ hX.2⟩

theorem HasType.comm {X : Matrix (Conf Λ) (Conf Λ) ℂ} (hX : HasType X 0 0) (s : Spin) : Commute (Nop s) X := by
  cases s
  · have := hX.1; simp only [Int.cast_zero, neg_zero, zero_smul] at this; exact sub_eq_zero.1 this
  · have := hX.2; simp only [Int.cast_zero, neg_zero, zero_smul] at this; exact sub_eq_zero.1 this

theorem Nop_Ham (s : Spin) (A : Matrix Λ Λ ℂ) (U : Λ → ℝ) (J : Λ → Λ → ℝ) : Commute (Nop s) (Ham A U J) := by
  have h1 : ∀ x y : Λ, Commute (Nop s) (dE x .up * cE y .up) := fun x y => by
    have := (type_c x).1.star.mul (type_c y).1
    simp only [neg_add_cancel, neg_zero, add_zero] at this
    exact this.comm s
  have h2 : ∀ x y : Λ, Commute (Nop s) (dE x .dn * cE y .dn) := fun x y => by
    have := (type_c x).2.star.mul (type_c y).2
    simp only [neg_add_cancel, neg_zero, add_zero] at this
    exact this.comm s
  have h3 : ∀ x y : Λ, Commute (Nop s) (pc dE x * pa cE y) := fun x y => by
    have := (type_b x).star.mul (type_b y)
    simp only [neg_add_cancel] at this
    rw [pc_dE, pa_cE]; exact this.comm s
  rw [Ham_eq, kin]
  exact (Commute.sum_right _ _ _ fun x _ => Commute.sum_right _ _ _ fun y _ => ((h1 x y).smul_right _).add_right ((h2 x y).smul_right _)).sub_right
    (Commute.sum_right _ _ _ fun p _ => (h3 p.1 p.2).smul_right _)

/-- The state without electrons. -/
def vac : Conf Λ → ℂ := Pi.single (∅, ∅) 1

/-- `(B*)^m |0⟩`. -/
noncomputable def ph (m : ℕ) : Conf Λ → ℂ := (∑ x, b x)ᴴ ^ m *ᵥ vac

theorem ph_eq (m : ℕ) : (ph m : Conf Λ → ℂ) = Cr 1 ^ m *ᵥ vac := by rw [ph, sum_b, An_star]

theorem Nop_ph (s : Spin) (m : ℕ) : Nop s *ᵥ (ph m : Conf Λ → ℂ) = (m : ℂ) • ph m := by
  have h1 : Nop s * (Cr 1 : Matrix (Conf Λ) (Conf Λ) ℂ) = Cr 1 * Nop s + Cr 1 := by
    have h2 : HasType (Cr 1 : Matrix (Conf Λ) (Conf Λ) ℂ) (-1) (-1) := by
      rw [Cr_eq]; exact HasType.sum _ _ fun x => (type_b x).star.smul _
    cases s
    · have := h2.1; rw [sub_eq_iff_eq_add] at this; rw [this]; simp [add_comm]
    · have := h2.2; rw [sub_eq_iff_eq_add] at this; rw [this]; simp [add_comm]
  have h2 : Nop s * (Cr 1 : Matrix (Conf Λ) (Conf Λ) ℂ) ^ m = Cr 1 ^ m * Nop s + (m : ℂ) • Cr 1 ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc, h1, smul_mul_assoc, mul_add, ← mul_assoc]
      push_cast
      rw [add_smul, one_smul]; abel
  have h3 : Nop s *ᵥ (vac : Conf Λ → ℂ) = 0 := by
    ext S
    rw [Nop_eq, mulVec_diagonal, vac, Pi.single_apply]
    split_ifs with h
    · subst h; cases s <;> simp
    · simp
  rw [ph_eq, mulVec_mulVec, h2, add_mulVec, ← mulVec_mulVec, h3, mulVec_zero, zero_add, smul_mulVec]

/-! ### Vectors as matrices -/

/-- The vector `ψ` as a matrix, `ψ(S↑, S↓)`. -/
def mat (ψ : Conf Λ → ℂ) : Matrix (Finset Λ) (Finset Λ) ℂ := of fun S T => ψ (S, T)

omit [LinearOrder Λ] in
theorem mat_kron (X Y : Matrix (Finset Λ) (Finset Λ) ℂ) (ψ : Conf Λ → ℂ) : mat ((X ⊗ₖ Y) *ᵥ ψ) = X * mat ψ * Yᵀ := by
  ext S T
  simp only [mat, of_apply, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, mul_apply, transpose_apply, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [LinearOrder Λ] [Fintype Λ] in
theorem mat_inj {ψ : Conf Λ → ℂ} (h : mat ψ = 0) : ψ = 0 := by
  ext ⟨S, T⟩; exact congrFun (congrFun h S) T

omit [LinearOrder Λ] [Fintype Λ] in
theorem mat_smul (a : ℂ) (ψ : Conf Λ → ℂ) : mat (a • ψ) = a • mat ψ := by ext S T; rfl
omit [LinearOrder Λ] [Fintype Λ] in
theorem mat_add (ψ ψ' : Conf Λ → ℂ) : mat (ψ + ψ') = mat ψ + mat ψ' := by ext S T; rfl

/-- The adjoint of the matrix. -/
def dag (ψ : Conf Λ → ℂ) : Conf Λ → ℂ := fun S => conj (ψ (S.2, S.1))

omit [LinearOrder Λ] [Fintype Λ] in
theorem mat_dag (ψ : Conf Λ → ℂ) : mat (dag ψ) = (mat ψ)ᴴ := by ext S T; rfl

omit [LinearOrder Λ] in
theorem conjT (B : Matrix (Finset Λ) (Finset Λ) ℂ) : (B.map conj)ᵀ = Bᴴ := by ext S T; rfl

/-- `X = ∑ B_i ⊗ conj B_i` maps the matrix `R` to `∑ B_i R B_i*`: it keeps positive matrices and commutes with the adjoint. -/
theorem Mir.keeps {X : Matrix (Conf Λ) (Conf Λ) ℂ} (hX : Mir X) (ψ : Conf Λ → ℂ) :
    ((mat ψ).PosSemidef → (mat (X *ᵥ ψ)).PosSemidef) ∧ X *ᵥ dag ψ = dag (X *ᵥ ψ) := by
  obtain ⟨ι, _, B, rfl⟩ := hX
  have e : ∀ ψ : Conf Λ → ℂ, mat ((∑ i, B i ⊗ₖ (B i).map conj) *ᵥ ψ) = ∑ i, B i * mat ψ * (B i)ᴴ := fun ψ => by
    have h1 : (∑ i, B i ⊗ₖ (B i).map conj) *ᵥ ψ = ∑ i, (B i ⊗ₖ (B i).map conj) *ᵥ ψ := by
      ext S; simp only [mulVec, dotProduct, Matrix.sum_apply, sum_mul, Finset.sum_apply]; exact sum_comm
    have h2 : ∀ (s : Finset ι) (F : ι → Conf Λ → ℂ), mat (∑ i ∈ s, F i) = ∑ i ∈ s, mat (F i) := fun s F => by
      ext S T; simp [mat, Matrix.sum_apply]
    rw [h1, h2]
    exact sum_congr rfl fun i _ => by rw [mat_kron, conjT]
  constructor
  · intro h
    rw [e]
    exact posSemidef_sum _ fun i _ => h.mul_mul_conjTranspose_same (B i)
  · have h1 : mat ((∑ i, B i ⊗ₖ (B i).map conj) *ᵥ dag ψ) = mat (dag ((∑ i, B i ⊗ₖ (B i).map conj) *ᵥ ψ)) := by
      rw [e, mat_dag, mat_dag, e, conjTranspose_sum]
      exact sum_congr rfl fun i _ => by simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
    ext ⟨S, T⟩
    exact congrFun (congrFun h1 S) T

section Lowest
variable {A : Matrix Λ Λ ℂ} {U : Λ → ℝ} {J : Λ → Λ → ℝ} (h : Attractive A U J)
include h

theorem rho_keeps {T : ℝ} (hT : 0 < T) (ψ : Conf Λ → ℂ) :
    ((mat ψ).PosSemidef → (mat (rho T A U J *ᵥ ψ)).PosSemidef) ∧ rho T A U J *ᵥ dag ψ = dag (rho T A U J *ᵥ ψ) := by
  have hl := rho_limit T hT A U J
  have hX : ∀ N : ℕ, Mir (slice A U J 0 (T / ((N : ℝ) + 1)) ^ (N + 1)) := fun N => (slice_mir h _ (by positivity)).pow _
  have l1 : ∀ ψ : Conf Λ → ℂ, Tendsto (fun N : ℕ => (slice A U J 0 (T / ((N : ℝ) + 1)) ^ (N + 1)) *ᵥ ψ) atTop (𝓝 (rho T A U J *ᵥ ψ)) := fun ψ =>
    ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp hl
  have cm : Continuous (mat : (Conf Λ → ℂ) → _) := continuous_pi fun S => continuous_pi fun T => continuous_apply (S, T)
  have cd : Continuous (dag : (Conf Λ → ℂ) → _) := continuous_pi fun S => Complex.continuous_conj.comp (continuous_apply (S.2, S.1))
  constructor
  · intro hψ
    exact posSemidef_is_closed.mem_of_tendsto ((cm.tendsto _).comp (l1 ψ)) (Eventually.of_forall fun N => ((hX N).keeps ψ).1 hψ)
  · refine tendsto_nhds_unique (l1 (dag ψ)) (((cd.tendsto _).comp (l1 ψ)).congr fun N => ?_)
    exact (((hX N).keeps ψ).2).symm

omit h in
/-- The unit matrix on `m` particles. -/
def Im (m : ℕ) : Matrix (Finset Λ) (Finset Λ) ℂ := diagonal fun S => if S.card = m then 1 else 0

omit h in
/-- `(B*)^m |0⟩` is a multiple of the unit matrix on `m` particles. -/
theorem mat_ph (m : ℕ) : ∃ a : ℂ, a ≠ 0 ∧ mat (ph m : Conf Λ → ℂ) = a • Im m := by
  induction m with
  | zero =>
    refine ⟨1, one_ne_zero, ?_⟩
    ext S T
    simp only [ph_eq, pow_zero, one_mulVec, mat, of_apply, vac, Pi.single_apply, one_smul, Im, diagonal_apply, card_eq_zero, Prod.mk.injEq]
    by_cases h1 : S = ∅ <;> by_cases h2 : T = ∅ <;> simp [h1, h2, eq_comm]
  | succ m ih =>
    obtain ⟨a, ha, ih⟩ := ih
    refine ⟨-(a * (-1) ^ (m + 1) * (m + 1)), by
      have : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      simp [ha, this], ?_⟩
    have h1 : (ph (m + 1) : Conf Λ → ℂ) = Cr 1 *ᵥ ph m := by rw [ph_eq, ph_eq, mulVec_mulVec, pow_succ']
    have h2 : ∀ x : Λ, mat (pc dE x *ᵥ ph m) = -(a • (par * (fc x * fa x) * Im (m + 1))) := by
      intro x
      have h3 : (fc x)ᵀ = fa x := by
        have := fc_real x
        rw [← fc_star x]; conv_rhs => rw [← this]
        ext S T; simp [conjTranspose_apply]
      have h4 : Im m * fa x = fa x * Im (m + 1) := by
        ext S T
        rw [Im, Im, diagonal_mul, mul_diagonal, fa, of_apply]
        by_cases hx : x ∈ T ∧ S = T.erase x
        · obtain ⟨h5, rfl⟩ := hx
          have h6 := card_erase_add_one h5
          rw [if_pos (show x ∈ T ∧ T.erase x = T.erase x from ⟨h5, rfl⟩)]
          by_cases h7 : T.card = m + 1
          · rw [if_pos h7, if_pos (show (T.erase x).card = m by omega)]; ring
          · rw [if_neg h7, if_neg (show ¬(T.erase x).card = m by omega)]; ring
        · rw [if_neg hx]; ring
      rw [pc_eq, neg_mulVec]
      have h5 : mat (-(((par * fc x) ⊗ₖ fc x) *ᵥ ph m)) = -mat (((par * fc x) ⊗ₖ fc x) *ᵥ ph m) := rfl
      rw [h5, mat_kron, ih, h3, mul_smul_comm, smul_mul_assoc, mul_assoc, h4]
      simp only [mul_assoc]
    have h3 : mat (Cr 1 *ᵥ ph m) = ∑ x : Λ, mat (pc dE x *ᵥ ph m) := by
      have h4 : (Cr 1 : Matrix (Conf Λ) (Conf Λ) ℂ) = ∑ x, pc dE x := by rw [Cr_eq]; exact sum_congr rfl fun x _ => by simp [pc_dE]
      rw [h4]
      ext S T
      simp only [mat, of_apply, Matrix.sum_apply, mulVec, dotProduct, sum_mul]
      exact sum_comm
    rw [h1, h3]
    simp only [h2, sum_neg_distrib, ← smul_sum]
    have h4 : ∑ x : Λ, par * (fc x * fa x) * Im (m + 1) = ((-1) ^ (m + 1) * (m + 1) : ℂ) • Im (m + 1) := by
      rw [← sum_mul, ← mul_sum]
      have h5 : ∑ x : Λ, fc x * fa x = diagonal fun S : Finset Λ => (S.card : ℂ) := by
        simp only [fc_fa_diag]
        ext S T
        rw [Matrix.sum_apply, diagonal_apply]
        split_ifs with h6
        · subst h6; simp
        · simp [diagonal_apply_ne _ h6]
      rw [h5, par, Im, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_smul]
      congr 1; ext S
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases h7 : S.card = m + 1
      · simp [h7]
      · simp [h7]
    rw [h4, smul_smul, neg_smul]
    congr 2; ring

omit h [LinearOrder Λ] [Fintype Λ] in
open scoped Matrix.Norms.L2Operator in
theorem form_le {n : Type} [Fintype n] [DecidableEq n] (R : Matrix n n ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : n → ℂ, ‖star x ⬝ᵥ (R *ᵥ x)‖ ≤ C * (star x ⬝ᵥ x).re := by
  refine ⟨‖R‖, norm_nonneg _, fun x => (form_bound R x x).trans (le_of_eq ?_)⟩
  have : (star x ⬝ᵥ x).re = ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp
  rw [this]; ring

omit h in
/-- A self-adjoint matrix on `m` particles is at most a multiple of the unit matrix there. -/
theorem dominated (m : ℕ) (R : Matrix (Finset Λ) (Finset Λ) ℂ) (hR : R.IsHermitian) (h1 : ∀ S T, R S T ≠ 0 → S.card = m ∧ T.card = m) :
    ∃ C : ℝ, 0 ≤ C ∧ ((C : ℂ) • Im m + R).PosSemidef ∧ ((C : ℂ) • Im m - R).PosSemidef := by
  obtain ⟨C, hC, hb⟩ := form_le R
  refine ⟨C, hC, ?_⟩
  have hI : (Im m : Matrix (Finset Λ) (Finset Λ) ℂ).IsHermitian := by
    rw [IsHermitian, Im, diagonal_conjTranspose]; congr 1; ext S; simp only [Pi.star_apply]; split_ifs <;> simp
  have hCI : ((C : ℂ) • (Im m : Matrix (Finset Λ) (Finset Λ) ℂ)).IsHermitian := by rw [IsHermitian, conjTranspose_smul, hI]; simp
  have key : ∀ x : Finset Λ → ℂ, ‖star x ⬝ᵥ (R *ᵥ x)‖ ≤ C * (star x ⬝ᵥ (Im m *ᵥ x)).re := by
    intro x
    set y : Finset Λ → ℂ := Im m *ᵥ x with hy
    have y1 : ∀ S, y S = if S.card = m then x S else 0 := fun S => by rw [hy, Im, mulVec_diagonal]; split_ifs <;> simp
    have e1 : star x ⬝ᵥ (R *ᵥ x) = star y ⬝ᵥ (R *ᵥ y) := by
      simp only [dotProduct, mulVec, mul_sum]
      refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
      by_cases h0 : R S T = 0
      · simp [h0]
      · obtain ⟨h2, h3⟩ := h1 S T h0
        simp only [Pi.star_apply, y1, if_pos h2, if_pos h3]
    have e2 : star x ⬝ᵥ y = star y ⬝ᵥ y := by
      simp only [dotProduct]
      refine sum_congr rfl fun S _ => ?_
      simp only [Pi.star_apply, y1]; split_ifs <;> simp
    rw [e1, e2]; exact hb y
  have real : ∀ (X : Matrix (Finset Λ) (Finset Λ) ℂ), X.IsHermitian → ∀ x, (star x ⬝ᵥ (X *ᵥ x)).im = 0 := fun X hX x => by
    simpa using hX.im_star_dotProduct_mulVec_self x
  constructor
  · refine PosSemidef.of_dotProduct_mulVec_nonneg (hCI.add hR) fun x => ?_
    rw [Complex.le_def]
    refine ⟨?_, (real _ (hCI.add hR) x).symm⟩
    have := key x
    have h3 := (abs_le.1 (Complex.abs_re_le_norm (star x ⬝ᵥ (R *ᵥ x)))).1
    rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
    simp only [Complex.zero_re]; linarith
  · refine PosSemidef.of_dotProduct_mulVec_nonneg (hCI.sub hR) fun x => ?_
    rw [Complex.le_def]
    refine ⟨?_, (real _ (hCI.sub hR) x).symm⟩
    have := key x
    have h3 := (abs_le.1 (Complex.abs_re_le_norm (star x ⬝ᵥ (R *ᵥ x)))).2
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul]
    simp only [Complex.zero_re]; linarith

/-- No self-adjoint eigenvector lies below the energy that is reached from `(B*)^m |0⟩`. -/
theorem no_lower (m : ℕ) (E E' : ℝ) (hE : E' < E) (χ : Conf Λ → ℂ)
    (hχ : Tendsto (fun T : ℝ => ((Real.exp (T * E) : ℝ) : ℂ) • (rho T A U J *ᵥ ph m)) atTop (𝓝 χ)) (ψ : Conf Λ → ℂ) (hs : dag ψ = ψ)
    (hm : ∀ S, ψ S ≠ 0 → S.1.card = m ∧ S.2.card = m) (hψ : ∀ T : ℝ, 0 < T → rho T A U J *ᵥ ψ = ((Real.exp (-(T * E')) : ℝ) : ℂ) • ψ) : ψ = 0 := by
  have hR : (mat ψ).IsHermitian := by rw [IsHermitian, ← mat_dag, hs]
  obtain ⟨C, hC, p1, p2⟩ := dominated m (mat ψ) hR (fun S T h0 => hm (S, T) h0)
  obtain ⟨a, ha, hph⟩ := mat_ph (Λ := Λ) m
  -- the unit matrix decays
  have l0 : Tendsto (fun T : ℝ => ((Real.exp (T * E') : ℝ) : ℂ) • mat (rho T A U J *ᵥ (((C : ℂ) * a⁻¹) • ph m))) atTop (𝓝 0) := by
    have l1 : Tendsto (fun T : ℝ => Real.exp (-(T * (E - E')))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (sub_pos.2 hE))
    have l2 : Tendsto (fun T : ℝ => ((Real.exp (-(T * (E - E'))) : ℝ) : ℂ)) atTop (𝓝 0) := by
      exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp l1
    have cm : Continuous (mat : (Conf Λ → ℂ) → _) := continuous_pi fun S => continuous_pi fun T => continuous_apply (S, T)
    have l3 := (cm.tendsto _).comp ((l2.smul hχ).const_smul ((C : ℂ) * a⁻¹))
    have z : mat (((C : ℂ) * a⁻¹) • ((0 : ℂ) • χ)) = 0 := by rw [zero_smul, smul_zero]; rfl
    rw [z] at l3
    refine l3.congr fun T => ?_
    simp only [Function.comp]
    rw [mulVec_smul, ← mat_smul, smul_smul, smul_smul, smul_smul]
    congr 2
    rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, mul_comm]
    congr 3; ring
  have pos : ∀ σ : ℂ, ((C : ℂ) • Im m + σ • mat ψ).PosSemidef → (σ • mat ψ).PosSemidef := by
    intro σ hσ
    have l4 := l0.add_const (σ • mat ψ)
    rw [zero_add] at l4
    refine posSemidef_is_closed.mem_of_tendsto l4 (eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
    have hT : 0 < T := by linarith
    have e1 : (C : ℂ) • Im m + σ • mat ψ = mat (((C : ℂ) * a⁻¹) • ph m + σ • ψ) := by
      rw [mat_add, mat_smul, mat_smul, hph, smul_smul, mul_assoc, inv_mul_cancel₀ ha, mul_one]
    rw [e1] at hσ
    have h1 := ((rho_keeps h hT _).1 hσ).smul (Complex.zero_le_real.2 (Real.exp_pos (T * E')).le)
    have e2 : ((Real.exp (T * E') : ℝ) : ℂ) • mat (rho T A U J *ᵥ (((C : ℂ) * a⁻¹) • ph m + σ • ψ))
        = ((Real.exp (T * E') : ℝ) : ℂ) • mat (rho T A U J *ᵥ (((C : ℂ) * a⁻¹) • ph m)) + σ • mat ψ := by
      rw [mulVec_add, mulVec_smul _ σ, hψ T hT, mat_add, smul_add]
      congr 1
      rw [← mat_smul, ← mat_smul, smul_comm σ, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_smul]
    rw [e2] at h1
    exact h1
  have q1 := pos 1 (by simpa using p1)
  have q2 := pos (-1) (by simpa [sub_eq_add_neg] using p2)
  rw [one_smul] at q1
  have t1 := q1.trace_nonneg
  have t2 := q2.trace_nonneg
  rw [neg_one_smul, trace_neg] at t2
  have t3 : trace (mat ψ) = 0 := le_antisymm (neg_nonneg.1 t2) t1
  exact mat_inj (q1.trace_eq_zero_iff.1 t3)

/-- `e^{-TH} (B*)^m |0⟩⟨0| B^m e^{-TH}`, divided by its trace. -/
noncomputable def gsN (T : ℝ) (m : ℕ) (A : Matrix Λ Λ ℂ) (U : Λ → ℝ) (J : Λ → Λ → ℝ) : Matrix (Conf Λ) (Conf Λ) ℂ :=
  (trace (gs T m A U J))⁻¹ • gs T m A U J

omit h in
theorem gs_vec (hA : Attractive A U J) (T : ℝ) (m : ℕ) : gs T m A U J = vecMulVec (rho T A U J *ᵥ ph m) (star (rho T A U J *ᵥ ph m)) := by
  have h1 : (P0 : Matrix (Conf Λ) (Conf Λ) ℂ) = vecMulVec vac (star vac) := by
    ext S S'
    rw [P0, diagonal_apply, vecMulVec_apply, Pi.star_apply, vac, Pi.single_apply, Pi.single_apply]
    by_cases h1 : S = (∅, ∅) <;> by_cases h2 : S' = (∅, ∅) <;> simp [h1, h2, eq_comm]
  have h2 : star (rho T A U J *ᵥ ph m) = (star vac ᵥ* An 1 ^ m) ᵥ* rho T A U J := by
    rw [star_mulVec, rho_star hA, ph_eq, star_mulVec, conjTranspose_pow, Cr_star]
  rw [gs_eq, h1, mul_vecMulVec, vecMulVec_mul, mul_vecMulVec, vecMulVec_mul, h2, ph_eq]

/-- **The ground state with `m` up and `m` down electrons.**  For `T → ∞` the normalised state `e^{-TH} (B*)^m |0⟩` converges.  The limit is given by a normalised vector `Ω`
with `m` up and `m` down electrons, `H Ω = E Ω`, and `E` is the lowest eigenvalue of `H` for these numbers of electrons. -/
theorem ground_state (m : ℕ) (hm : m ≤ Fintype.card Λ) : ∃ (Ω : Conf Λ → ℂ) (E : ℝ), star Ω ⬝ᵥ Ω = 1 ∧ Ham A U J *ᵥ Ω = (E : ℂ) • Ω ∧
    Nop .up *ᵥ Ω = (m : ℂ) • Ω ∧ Nop .dn *ᵥ Ω = (m : ℂ) • Ω ∧ Tendsto (fun T => gsN T m A U J) atTop (𝓝 (vecMulVec Ω (star Ω))) ∧
    ∀ (ψ : Conf Λ → ℂ) (E' : ℝ), ψ ≠ 0 → Nop .up *ᵥ ψ = (m : ℂ) • ψ → Nop .dn *ᵥ ψ = (m : ℂ) • ψ → Ham A U J *ᵥ ψ = (E' : ℂ) • ψ → E ≤ E' := by
  have hph : (ph m : Conf Λ → ℂ) ≠ 0 := by
    intro h0
    refine pairs_ne (Λ := Λ) m hm ?_
    ext S S'
    have h1 : ((Cr 1 : Matrix (Conf Λ) (Conf Λ) ℂ) ^ m * (P0 : Matrix (Conf Λ) (Conf Λ) ℂ)) S S' = if S' = (∅, ∅) then ph m S else 0 := by
      rw [P0, mul_diagonal, ph_eq, vac, mulVec_single_one]
      split_ifs with h2
      · rw [h2]; simp
      · simp
    rw [h1, h0]; simp
  obtain ⟨E, χ, hχ0, hHχ, hlim⟩ := heat_limit (Ham A U J) (Ham_herm h) (ph m) hph
  have hlim : Tendsto (fun T : ℝ => ((Real.exp (T * E) : ℝ) : ℂ) • (rho T A U J *ᵥ ph m)) atTop (𝓝 χ) := hlim
  have hcm : ∀ s : Spin, ∀ T : ℝ, Commute (Nop s) (rho T A U J) := fun s T => (((Nop_Ham s A U J).smul_right _).neg_right).exp_right
  have hN : ∀ s : Spin, Nop s *ᵥ χ = (m : ℂ) • χ := by
    intro s
    have c1 : Continuous fun x : Conf Λ → ℂ => Nop s *ᵥ x := (Nop s).mulVecLin.continuous_of_finiteDimensional
    refine tendsto_nhds_unique ((c1.tendsto _).comp hlim) ((hlim.const_smul (m : ℂ)).congr fun T => ?_)
    simp only [Function.comp]
    rw [mulVec_smul, mulVec_mulVec, (hcm s T).eq, ← mulVec_mulVec, Nop_ph, mulVec_smul, smul_comm]
  -- the norm
  set z : ℝ := (star χ ⬝ᵥ χ).re with hz
  have hz1 : star χ ⬝ᵥ χ = (z : ℂ) ∧ 0 < z := by
    have h1 : 0 ≤ star χ ⬝ᵥ χ := dotProduct_star_self_nonneg χ
    have h2 : star χ ⬝ᵥ χ ≠ 0 := fun h0 => hχ0 (dotProduct_star_self_eq_zero.1 h0)
    rw [Complex.le_def] at h1
    simp only [Complex.zero_re, Complex.zero_im] at h1
    have h3 : star χ ⬝ᵥ χ = (z : ℂ) := by apply Complex.ext <;> simp [hz, ← h1.2]
    exact ⟨h3, lt_of_le_of_ne h1.1 fun h0 => h2 (by rw [h3]; simpa using h0.symm)⟩
  obtain ⟨hz1, hz2⟩ := hz1
  set a : ℝ := (Real.sqrt z)⁻¹ with ha
  have ha2 : a * a * z = 1 := by
    rw [ha, ← mul_inv, Real.mul_self_sqrt hz2.le, inv_mul_cancel₀ hz2.ne']
  refine ⟨(a : ℂ) • χ, E, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [star_smul, smul_dotProduct, dotProduct_smul, hz1]
    simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_assoc, ha2, Complex.ofReal_one]
  · rw [mulVec_smul, hHχ, smul_comm]
  · rw [mulVec_smul, hN, smul_comm]
  · rw [mulVec_smul, hN, smul_comm]
  · -- convergence
    set v : ℝ → Conf Λ → ℂ := fun T => ((Real.exp (T * E) : ℝ) : ℂ) • (rho T A U J *ᵥ ph m) with hv
    have e1 : ∀ T, gsN T m A U J = (v T ⬝ᵥ star (v T))⁻¹ • vecMulVec (v T) (star (v T)) := by
      intro T
      have hr : ((Real.exp (T * E) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
      rw [gsN, gs_vec h, trace_vecMulVec, hv]
      simp only [star_smul, smul_vecMulVec, vecMulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_smul, Complex.star_def, Complex.conj_ofReal]
      congr 1
      field_simp
    have l1 : Tendsto (fun T => (v T ⬝ᵥ star (v T))⁻¹) atTop (𝓝 ((χ ⬝ᵥ star χ)⁻¹)) := by
      have c1 : Continuous fun x : Conf Λ → ℂ => x ⬝ᵥ star x := by
        unfold dotProduct; exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_star.comp (continuous_apply i))
      refine ((c1.tendsto χ).comp hlim).inv₀ ?_
      rw [dotProduct_comm, hz1]; exact_mod_cast hz2.ne'
    have l2 : Tendsto (fun T => vecMulVec (v T) (star (v T))) atTop (𝓝 (vecMulVec χ (star χ))) := by
      have c2 : Continuous fun x : Conf Λ → ℂ => vecMulVec x (star x) :=
        continuous_pi fun i => continuous_pi fun j => (continuous_apply i).mul (continuous_star.comp (continuous_apply j))
      exact (c2.tendsto χ).comp hlim
    have l3 := l1.smul l2
    have e2 : (χ ⬝ᵥ star χ)⁻¹ • vecMulVec χ (star χ) = vecMulVec ((a : ℂ) • χ) (star ((a : ℂ) • χ)) := by
      rw [dotProduct_comm, hz1, star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul]
      congr 1
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_inv]
      congr 1
      field_simp; linarith
    rw [e2] at l3
    exact l3.congr fun T => (e1 T).symm
  · -- lowest
    intro ψ E' hψ0 hu hd hH
    by_contra hc
    have hE : E' < E := not_le.1 hc
    have hsec : ∀ S, ψ S ≠ 0 → S.1.card = m ∧ S.2.card = m := by
      intro S hS
      have h1 := congrFun hu S
      have h2 := congrFun hd S
      rw [Nop_eq, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h1 h2
      have h3 : (S.1.card : ℂ) = m := mul_right_cancel₀ hS h1
      have h4 : (S.2.card : ℂ) = m := mul_right_cancel₀ hS h2
      exact ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
    have hsec' : ∀ S, dag ψ S ≠ 0 → S.1.card = m ∧ S.2.card = m := fun S hS => by
      have := hsec (S.2, S.1) fun h0 => hS (by simp [dag, h0])
      exact ⟨this.2, this.1⟩
    have hev : ∀ T : ℝ, 0 < T → rho T A U J *ᵥ ψ = ((Real.exp (-(T * E')) : ℝ) : ℂ) • ψ := fun T _ => exp_eigen _ ψ E' hH T
    have hev' : ∀ T : ℝ, 0 < T → rho T A U J *ᵥ dag ψ = ((Real.exp (-(T * E')) : ℝ) : ℂ) • dag ψ := fun T hT => by
      rw [(rho_keeps h hT ψ).2, hev T hT]; ext S
      simp only [dag, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
    have dd : dag (dag ψ) = ψ := by ext S; simp [dag]
    have z1 := no_lower h m E E' hE χ hlim (ψ + dag ψ) (by
      have : dag (ψ + dag ψ) = dag ψ + dag (dag ψ) := by ext S; simp [dag]
      rw [this, dd, add_comm]) (fun S hS => by
      by_cases h1 : ψ S = 0
      · exact hsec' S fun h2 => hS (by rw [Pi.add_apply, h1, h2, add_zero])
      · exact hsec S h1) (fun T hT => by rw [mulVec_add, hev T hT, hev' T hT, smul_add])
    have z2 := no_lower h m E E' hE χ hlim (Complex.I • (ψ - dag ψ)) (by
      ext S; simp [dag]; ring) (fun S hS => by
      by_cases h1 : ψ S = 0
      · exact hsec' S fun h2 => hS (by simp [h1, h2])
      · exact hsec S h1) (fun T hT => by rw [mulVec_smul, mulVec_sub, hev T hT, hev' T hT, ← smul_sub, smul_comm])
    have z3 : ψ - dag ψ = 0 := (smul_eq_zero.1 z2).resolve_left Complex.I_ne_zero
    apply hψ0
    have z4 : (2 : ℂ) • ψ = 0 := by
      rw [two_smul]; calc ψ + ψ = (ψ + dag ψ) + (ψ - dag ψ) := by abel
        _ = 0 := by rw [z1, z3, add_zero]
    exact (smul_eq_zero.1 z4).resolve_left two_ne_zero

/-- **The ground state has all the properties that are used.** -/
theorem ground_pairState (m : ℕ) (hm : m ≤ Fintype.card Λ) (ρ : Matrix (Conf Λ) (Conf Λ) ℂ) (hρ : Tendsto (fun T => gsN T m A U J) atTop (𝓝 ρ)) : PairState ρ := by
  have tr1 : ∀ T, trace (gsN T m A U J) = 1 := fun T => by
    rw [gsN, trace_smul, smul_eq_mul, inv_mul_cancel₀ (gs_trace h m hm).ne']
  have tr2 : trace ρ = 1 := by
    have := ((continuous_id.matrix_trace).tendsto ρ).comp hρ
    exact tendsto_nhds_unique this (tendsto_const_nhds.congr fun T => (tr1 T).symm)
  refine PairState.lim (eventually_atTop.2 ⟨1, fun T hT => ?_⟩) hρ (by rw [tr2]; exact one_ne_zero)
  have hT : 0 < T := by linarith
  have h1 := gs_trace_real h (T := T) m
  have h2 : 0 < (trace (gs T m A U J)).re := by
    have := gs_trace h (T := T) m hm
    rw [Complex.lt_def] at this; simpa using this.1
  have := (gs_pairState h hT m hm).smul (inv_pos.2 h2)
  rwa [Complex.ofReal_inv, ← h1.1] at this

end Lowest

end NoChargedOrder
