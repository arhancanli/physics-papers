import PGSanity
import PGLowest

/-!
# Two-electron words for a family of matrices, change of the basis, and the ground state

`XXm`, `TKm`, `wnm` are the definitions of `𝒯[X_B X_{B'}]`, `𝒯[K_h²]`, `|w|²` for any matrices `H`, `ψ_B(i)` and any functional `tr`.
`ground_GD`: an inequality for `Tr Q e^{-βH}` at every `β` gives the inequality for the average over the lowest vectors of `H` in the range of `Q`.
-/

open GD Matrix Finset Filter Topology MeasureTheory

noncomputable section

namespace PG

section Defs
variable {m Bl I : Type} [Fintype m] [DecidableEq m] [Fintype I]

/-- `𝒯[X_B X_{B'}]`, `X_B = E_B (1/2) ∑_{ij} ∬ g_i g_j w((t,i),(t',j)) T[ψ_B(t,i) ψ_B(t',j)] dt dt'`, inserted into `e^{-βH}` under `tr`. -/
def XXm (E : Bl → ℝ) (g : I → ℝ) (ψ : Bl → I → Matrix m m ℝ) (tr : Matrix m m ℝ → ℝ) (H : Matrix m m ℝ) (β : ℝ)
    (w : I → I → ℝ → ℝ → ℝ) (B B' : Bl) : ℝ :=
  E B * E B' * ((1 / 4 : ℝ) * ∑ i : Fin 4 → I, ∫ t in cube β 4,
    g (i 0) * g (i 1) * w (i 0) (i 1) (t 0) (t 1) * (g (i 2) * g (i 3) * w (i 2) (i 3) (t 2) (t 3))
      * TO tr H β t ![ψ B (i 0), ψ B (i 1), ψ B' (i 2), ψ B' (i 3)])

/-- `|w|²`. -/
def wnm (g : I → ℝ) (β : ℝ) (w : I → I → ℝ → ℝ → ℝ) : ℝ := ∑ i, ∑ j, g i * g j * ∫ t in cube β 2, w i j (t 0) (t 1) ^ 2

/-- `𝒯[K_h²]`, `K_h = ∑_b h_b (X_B - X_{B'})` over the bonds `b = (B, μ)`, `B' = B + e_μ`. -/
def TKm {d : ℕ} {n : Fin d → ℕ} [∀ μ, NeZero (n μ)] (E : Blk n → ℝ) (g : I → ℝ) (ψ : Blk n → I → Matrix m m ℝ)
    (tr : Matrix m m ℝ → ℝ) (H : Matrix m m ℝ) (β : ℝ) (w : I → I → ℝ → ℝ → ℝ) (h : Bnd n → ℝ) : ℝ :=
  ∑ b : Bnd n, ∑ b' : Bnd n, h b * h b' * (XXm E g ψ tr H β w b.1 b'.1 - XXm E g ψ tr H β w b.1 (shift b'.1 b'.2)
    - XXm E g ψ tr H β w (shift b.1 b.2) b'.1 + XXm E g ψ tr H β w (shift b.1 b.2) (shift b'.1 b'.2))

/-- The weights allowed in the theorems: antisymmetric, bounded, continuous at almost every point of the square. -/
structure Weight (β : ℝ) (w : I → I → ℝ → ℝ → ℝ) : Prop where
  anti : ∀ i j t t', w i j t t' = - w j i t' t
  bdd : ∃ c : ℝ, ∀ i j t t', |w i j t t'| ≤ c
  cont : ∀ i j, ∀ᵐ p : ℝ × ℝ, p ∈ Set.Ioc 0 β ×ˢ Set.Ioc 0 β → ContinuousAt (fun p : ℝ × ℝ => w i j p.1 p.2) p

end Defs

section Exp
variable {m : Type} [Fintype m] [DecidableEq m]

theorem exp_conj' {U : Matrix m m ℝ} (h : U * Uᵀ = 1) (x : ℝ) (H : Matrix m m ℝ) :
    NormedSpace.exp (x • (U * H * Uᵀ)) = U * NormedSpace.exp (x • H) * Uᵀ := by
  have hinv : U⁻¹ = Uᵀ := Matrix.inv_eq_right_inv h
  have hu : IsUnit U := (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse h)
  rw [← hinv, ← Matrix.exp_conj _ _ hu, mul_smul_comm, smul_mul_assoc]

theorem exp_add' (x y : ℝ) (H : Matrix m m ℝ) :
    NormedSpace.exp ((x + y) • H) = NormedSpace.exp (x • H) * NormedSpace.exp (y • H) := by
  rw [add_smul]; exact Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left x).smul_right y)

theorem exp_shift (x E0 : ℝ) (H : Matrix m m ℝ) :
    NormedSpace.exp (-x • (H - E0 • 1)) = Real.exp (x * E0) • NormedSpace.exp (-x • H) := by
  have e1 : -x • (H - E0 • (1 : Matrix m m ℝ)) = (x * E0) • (1 : Matrix m m ℝ) + -x • H := by
    rw [smul_sub, smul_smul, sub_eq_add_neg, add_comm, neg_mul, neg_smul (x * E0), neg_neg]
  have e2 : NormedSpace.exp ((x * E0) • (1 : Matrix m m ℝ)) = Real.exp (x * E0) • 1 := by
    have : (x * E0) • (1 : Matrix m m ℝ) = diagonal fun _ => x * E0 := by rw [← diagonal_one, ← diagonal_smul]; congr 1; funext i; simp
    rw [this, Matrix.exp_diagonal, ← diagonal_one, ← diagonal_smul]
    congr 1; funext i
    rw [Pi.exp_def, Real.exp_eq_exp_ℝ]; simp
  rw [e1, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _), e2, smul_mul_assoc, one_mul]

theorem tprod4_conj {U : Matrix m m ℝ} (h : U * Uᵀ = 1) (h' : Uᵀ * U = 1) (H : Matrix m m ℝ) (β : ℝ) (s : Fin 4 → ℝ)
    (O : Fin 4 → Matrix m m ℝ) :
    tprod4 (U * H * Uᵀ) β s (fun j => U * O j * Uᵀ) = U * tprod4 H β s O * Uᵀ := by
  have k : ∀ X, Uᵀ * (U * X) = X := fun X => by rw [← mul_assoc, h', one_mul]
  unfold tprod4
  simp only [exp_conj' h]
  simp only [mul_assoc, k]

theorem TO_conj {U : Matrix m m ℝ} (h : U * Uᵀ = 1) (h' : Uᵀ * U = 1) (Q H : Matrix m m ℝ) (β : ℝ) (t : Fin 4 → ℝ)
    (O : Fin 4 → Matrix m m ℝ) :
    TO (fun X => trace (U * Q * Uᵀ * X)) (U * H * Uᵀ) β t (fun j => U * O j * Uᵀ) = TO (fun X => trace (Q * X)) H β t O := by
  have k : ∀ X, Uᵀ * (U * X) = X := fun X => by rw [← mul_assoc, h', one_mul]
  unfold TO
  refine sum_congr rfl fun σ _ => ?_
  split_ifs
  · congr 1
    have e : (fun j => U * O j * Uᵀ) ∘ σ = fun j => U * (O ∘ σ) j * Uᵀ := rfl
    rw [e, tprod4_conj h h']
    beta_reduce
    have e2 : U * Q * Uᵀ * (U * tprod4 H β (t ∘ σ) (O ∘ σ) * Uᵀ) = U * (Q * tprod4 H β (t ∘ σ) (O ∘ σ) * Uᵀ) := by
      simp only [mul_assoc, k]
    rw [e2, trace_mul_comm, mul_assoc, h', mul_one]
  · rfl

theorem tprod4_shift (H : Matrix m m ℝ) (E0 β : ℝ) (s : Fin 4 → ℝ) (O : Fin 4 → Matrix m m ℝ) :
    tprod4 (H - E0 • 1) β s O = Real.exp (β * E0) • tprod4 H β s O := by
  unfold tprod4
  simp only [exp_shift, smul_mul_assoc, mul_smul_comm, smul_smul, ← Real.exp_add]
  congr 2; ring

theorem tprod4_split (H : Matrix m m ℝ) (β τ : ℝ) (s : Fin 4 → ℝ) (O : Fin 4 → Matrix m m ℝ) :
    tprod4 H β s O = NormedSpace.exp (-(β - τ) • H) * tprod4 H τ s O := by
  unfold tprod4
  have : -(β - s 0) = -(β - τ) + -(τ - s 0) := by ring
  rw [this, exp_add']; simp only [mul_assoc]

theorem TO_smul (c : ℝ) (tr : Matrix m m ℝ → ℝ) (H : Matrix m m ℝ) (β : ℝ) (t : Fin 4 → ℝ) (O : Fin 4 → Matrix m m ℝ) :
    TO (fun X => c * tr X) H β t O = c * TO tr H β t O := by
  unfold TO; rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  split_ifs
  · ring
  · rw [mul_zero]

theorem TO_add (tr tr' : Matrix m m ℝ → ℝ) (H : Matrix m m ℝ) (β : ℝ) (t : Fin 4 → ℝ) (O : Fin 4 → Matrix m m ℝ) :
    TO (fun X => tr X + tr' X) H β t O = TO tr H β t O + TO tr' H β t O := by
  unfold TO; rw [← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  split_ifs
  · ring
  · rw [add_zero]

theorem TO_shift (Q H : Matrix m m ℝ) (E0 β : ℝ) (t : Fin 4 → ℝ) (O : Fin 4 → Matrix m m ℝ) :
    TO (fun X => trace (Q * X)) (H - E0 • 1) β t O = Real.exp (β * E0) * TO (fun X => trace (Q * X)) H β t O := by
  unfold TO; rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  split_ifs
  · rw [tprod4_shift]
    beta_reduce
    rw [mul_smul_comm, trace_smul, smul_eq_mul]; ring
  · rw [mul_zero]

theorem TO_split (Q H : Matrix m m ℝ) (β τ : ℝ) (t : Fin 4 → ℝ) (O : Fin 4 → Matrix m m ℝ) :
    TO (fun X => trace (Q * X)) H β t O = TO (fun X => trace (Q * NormedSpace.exp (-(β - τ) • H) * X)) H τ t O := by
  unfold TO
  refine sum_congr rfl fun σ _ => ?_
  split_ifs
  · rw [tprod4_split H β τ]
    beta_reduce
    rw [mul_assoc]
  · rfl

section Cont
open scoped Matrix.Norms.Operator

theorem continuous_exp_smul (H : Matrix m m ℝ) : Continuous fun x : ℝ => NormedSpace.exp (x • H) :=
  NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

end Cont

theorem continuous_trace_tprod4 (M H : Matrix m m ℝ) (β : ℝ) (σ : Equiv.Perm (Fin 4)) (O : Fin 4 → Matrix m m ℝ) :
    Continuous fun t : Fin 4 → ℝ => trace (M * tprod4 H β (t ∘ σ) O) := by
  have he := continuous_exp_smul H
  have hx : ∀ f : (Fin 4 → ℝ) → ℝ, Continuous f → Continuous fun t => NormedSpace.exp (f t • H) := fun f hf => he.comp hf
  refine Continuous.matrix_trace (continuous_const.matrix_mul ?_)
  unfold tprod4
  simp only [Function.comp_apply]
  refine Continuous.matrix_mul (Continuous.matrix_mul (Continuous.matrix_mul (Continuous.matrix_mul (Continuous.matrix_mul ?_ continuous_const)
    (Continuous.matrix_mul ?_ continuous_const)) (Continuous.matrix_mul ?_ continuous_const)) (Continuous.matrix_mul ?_ continuous_const)) ?_
  all_goals exact hx _ (by fun_prop)

end Exp

section Integrable
variable {m : Type} [Fintype m] [DecidableEq m]

theorem isFiniteMeasure_cube (β : ℝ) (k : ℕ) : IsFiniteMeasure ((volume : Measure (Fin k → ℝ)).restrict (cube β k)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  refine (measure_mono (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self)).trans_lt ?_
  exact (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top

/-- A function that is continuous at almost every point is measurable. -/
theorem aesm_of_ae_continuousAt {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {μ : Measure X}
    {f : X → ℝ} (h : ∀ᵐ x ∂μ, ContinuousAt f x) : AEStronglyMeasurable f μ := by
  have hs : MeasurableSet {x | ContinuousAt f x} := measurableSet_of_continuousAt f
  have h1 : ContinuousOn f {x | ContinuousAt f x} := fun x hx => ContinuousAt.continuousWithinAt hx
  have h2 := h1.aestronglyMeasurable (μ := μ) hs
  have h3 : μ.restrict {x | ContinuousAt f x} = μ := Measure.restrict_eq_self_of_ae_mem (s := {x | ContinuousAt f x}) h
  rwa [h3] at h2

/-- The integrand is integrable. -/
theorem integrable_TO (M H : Matrix m m ℝ) {τ : ℝ} (O : Fin 4 → Matrix m m ℝ) {W : (Fin 4 → ℝ) → ℝ} {c : ℝ} (hW : ∀ t, |W t| ≤ c)
    (hWc : ∀ᵐ t ∂(volume.restrict (cube τ 4)), ContinuousAt W t) :
    Integrable (fun t => W t * TO (fun X => trace (M * X)) H τ t O) (volume.restrict (cube τ 4)) := by
  haveI := isFiniteMeasure_cube τ 4
  have hWm := aesm_of_ae_continuousAt hWc
  have e : (fun t => W t * TO (fun X => trace (M * X)) H τ t O) = fun t => ∑ σ : Equiv.Perm (Fin 4),
      {t : Fin 4 → ℝ | StrictAnti (t ∘ σ)}.indicator (fun t => W t * (((Equiv.Perm.sign σ : ℤ) : ℝ) * trace (M * tprod4 H τ (t ∘ σ) (O ∘ σ)))) t := by
    funext t
    unfold TO; rw [mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    by_cases h : StrictAnti (t ∘ σ)
    · rw [ite_eq_left h, Set.indicator_of_mem (show t ∈ {t : Fin 4 → ℝ | StrictAnti (t ∘ σ)} from h)]
    · rw [ite_eq_right h, mul_zero, Set.indicator_of_notMem (show t ∉ {t : Fin 4 → ℝ | StrictAnti (t ∘ σ)} from h)]
  rw [e]
  refine integrable_finset_sum _ fun σ _ => ?_
  have hms : MeasurableSet {t : Fin 4 → ℝ | StrictAnti (t ∘ σ)} := by
    have : {t : Fin 4 → ℝ | StrictAnti (t ∘ σ)} = ⋂ i, ⋂ j, {t | i < j → t (σ j) < t (σ i)} := by
      ext t; simp only [Set.mem_setOf_eq, Set.mem_iInter]; rfl
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases hij : i < j
    · simp only [hij, true_implies]
      exact measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
    · simp [hij]
  refine Integrable.indicator ?_ hms
  have hcont : Continuous fun t : Fin 4 → ℝ => ((Equiv.Perm.sign σ : ℤ) : ℝ) * trace (M * tprod4 H τ (t ∘ σ) (O ∘ σ)) :=
    continuous_const.mul (continuous_trace_tprod4 M H τ σ _)
  obtain ⟨C, hC⟩ := (isCompact_univ_pi fun _ : Fin 4 => isCompact_Icc (a := (0 : ℝ)) (b := τ)).exists_bound_of_continuousOn hcont.continuousOn
  refine Integrable.of_bound (hWm.mul hcont.aestronglyMeasurable) (c * C) ?_
  filter_upwards [ae_restrict_mem (measurableSet_cube 4)] with t ht
  have h1 := hC t (Set.pi_mono (fun _ _ => Set.Ioc_subset_Icc_self) ht)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul (hW t) h1 (norm_nonneg _) ((abs_nonneg _).trans (hW t))

end Integrable

section Ground
variable {m Bl I : Type} [Fintype m] [DecidableEq m] [Fintype I]

/-- The weight of four letters. -/
def W4m (g : I → ℝ) (w : I → I → ℝ → ℝ → ℝ) (i : Fin 4 → I) (t : Fin 4 → ℝ) : ℝ :=
  g (i 0) * g (i 1) * w (i 0) (i 1) (t 0) (t 1) * (g (i 2) * g (i 3) * w (i 2) (i 3) (t 2) (t 3))

theorem W4m_bdd (g : I → ℝ) {w : I → I → ℝ → ℝ → ℝ} {c : ℝ} (hc : ∀ i j t t', |w i j t t'| ≤ c) (i : Fin 4 → I) (t : Fin 4 → ℝ) :
    |W4m g w i t| ≤ |g (i 0) * g (i 1)| * c * (|g (i 2) * g (i 3)| * c) := by
  unfold W4m
  rw [abs_mul, abs_mul (g (i 0) * g (i 1)), abs_mul (g (i 2) * g (i 3))]
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc (i 0) (i 0) 0 0)
  gcongr
  · exact hc _ _ _ _
  · exact hc _ _ _ _

theorem W4m_cont (g : I → ℝ) {w : I → I → ℝ → ℝ → ℝ} {τ : ℝ} (hw : Weight τ w) (i : Fin 4 → I) :
    ∀ᵐ t ∂(volume.restrict (cube τ 4)), ContinuousAt (W4m g w i) t := by
  filter_upwards [ae_continuousAt_pair (hw.cont (i 0) (i 1)) (show (0 : Fin 4) ≠ 1 by decide),
    ae_continuousAt_pair (hw.cont (i 2) (i 3)) (show (2 : Fin 4) ≠ 3 by decide)] with t h1 h2
  exact (continuousAt_const.mul h1).mul (continuousAt_const.mul h2)

/-- `𝒯[X_B X_{B'}]` is linear in the matrix under the trace. -/
def XXlin (E : Bl → ℝ) (g : I → ℝ) (ψ : Bl → I → Matrix m m ℝ) (H : Matrix m m ℝ) (τ : ℝ) (w : I → I → ℝ → ℝ → ℝ) (hw : Weight τ w)
    (B B' : Bl) : Matrix m m ℝ →ₗ[ℝ] ℝ where
  toFun M := XXm E g ψ (fun X => trace (M * X)) H τ w B B'
  map_add' M N := by
    obtain ⟨c, hc⟩ := hw.bdd
    unfold XXm
    rw [← mul_add, ← mul_add, ← sum_add_distrib]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    have h1 := integrable_TO M H (τ := τ) ![ψ B (i 0), ψ B (i 1), ψ B' (i 2), ψ B' (i 3)] (W4m_bdd g hc i) (W4m_cont g hw i)
    have h2 := integrable_TO N H (τ := τ) ![ψ B (i 0), ψ B (i 1), ψ B' (i 2), ψ B' (i 3)] (W4m_bdd g hc i) (W4m_cont g hw i)
    refine Eq.trans ?_ (integral_add h1 h2)
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show W4m g w i t * TO (fun X => trace ((M + N) * X)) H τ t _ = W4m g w i t * _ + W4m g w i t * _
    rw [← mul_add, ← TO_add]
    simp only [add_mul, trace_add]
  map_smul' a M := by
    unfold XXm
    have e : ∀ t (O : Fin 4 → Matrix m m ℝ), TO (fun X => trace (a • M * X)) H τ t O = a * TO (fun X => trace (M * X)) H τ t O := fun t O => by
      rw [← TO_smul]; simp only [smul_mul_assoc, trace_smul, smul_eq_mul]
    simp only [e, RingHom.id_apply, smul_eq_mul]
    have e2 : ∀ (i : Fin 4 → I), (∫ t in cube τ 4, g (i 0) * g (i 1) * w (i 0) (i 1) (t 0) (t 1) * (g (i 2) * g (i 3) * w (i 2) (i 3) (t 2) (t 3))
        * (a * TO (fun X => trace (M * X)) H τ t ![ψ B (i 0), ψ B (i 1), ψ B' (i 2), ψ B' (i 3)]))
        = a * ∫ t in cube τ 4, g (i 0) * g (i 1) * w (i 0) (i 1) (t 0) (t 1) * (g (i 2) * g (i 3) * w (i 2) (i 3) (t 2) (t 3))
        * TO (fun X => trace (M * X)) H τ t ![ψ B (i 0), ψ B (i 1), ψ B' (i 2), ψ B' (i 3)] := fun i => by
      rw [← integral_const_mul]; congr 1; funext t; ring
    simp only [e2, ← mul_sum]; ring

/-- A weight on `(0,τ]²` continued by zero. -/
def ext0 (τ : ℝ) (w : I → I → ℝ → ℝ → ℝ) (i j : I) (t t' : ℝ) : ℝ := if t ≤ τ ∧ t' ≤ τ then w i j t t' else 0

theorem ext0_weight {τ β : ℝ} {w : I → I → ℝ → ℝ → ℝ} (hw : Weight τ w) : Weight β (ext0 τ w) where
  anti i j t t' := by
    unfold ext0
    by_cases h : t ≤ τ ∧ t' ≤ τ
    · rw [ite_eq_left h, ite_eq_left h.symm, hw.anti]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm), neg_zero]
  bdd := by
    obtain ⟨c, hc⟩ := hw.bdd
    refine ⟨c, fun i j t t' => ?_⟩
    unfold ext0; split_ifs
    · exact hc _ _ _ _
    · rw [abs_zero]; exact (abs_nonneg _).trans (hc i j t t')
  cont i j := by
    have h0 : ∀ᵐ x : ℝ, x ≠ τ := (Set.countable_singleton τ).ae_notMem volume
    have h1 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ τ := Measure.quasiMeasurePreserving_fst.ae h0
    have h2 : ∀ᵐ p : ℝ × ℝ, p.2 ≠ τ := Measure.quasiMeasurePreserving_snd.ae h0
    filter_upwards [hw.cont i j, h1, h2] with p h3 h4 h5 hp
    by_cases h : p.1 < τ ∧ p.2 < τ
    · have hc := h3 ⟨⟨hp.1.1, h.1.le⟩, ⟨hp.2.1, h.2.le⟩⟩
      refine hc.congr ?_
      have o : IsOpen {q : ℝ × ℝ | q.1 < τ ∧ q.2 < τ} := (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_snd continuous_const)
      filter_upwards [o.mem_nhds h] with q hq
      exact (ite_eq_left (show q.1 ≤ τ ∧ q.2 ≤ τ from ⟨hq.1.le, hq.2.le⟩)).symm
    · have o : IsOpen {q : ℝ × ℝ | τ < q.1 ∨ τ < q.2} := (isOpen_lt continuous_const continuous_fst).union (isOpen_lt continuous_const continuous_snd)
      have hm : p ∈ {q : ℝ × ℝ | τ < q.1 ∨ τ < q.2} := by
        rcases not_and_or.1 h with h | h
        · exact Or.inl (lt_of_le_of_ne (not_lt.1 h) (Ne.symm h4))
        · exact Or.inr (lt_of_le_of_ne (not_lt.1 h) (Ne.symm h5))
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [o.mem_nhds hm] with q hq
      refine (ite_eq_right fun h' => ?_).symm
      rcases hq with hq | hq
      · exact absurd h'.1 (not_le.2 hq)
      · exact absurd h'.2 (not_le.2 hq)

theorem cube_mono {τ β : ℝ} (h : τ ≤ β) (k : ℕ) : cube τ k ⊆ cube β k := Set.pi_mono fun _ _ => Set.Ioc_subset_Ioc_right h

theorem wnm_ext0 (g : I → ℝ) {τ β : ℝ} (h : τ ≤ β) (w : I → I → ℝ → ℝ → ℝ) : wnm g β (ext0 τ w) = wnm g τ w := by
  unfold wnm
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 1
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero (measurableSet_cube 2) (cube_mono h 2)]
  · refine setIntegral_congr_fun (measurableSet_cube 2) fun t ht => ?_
    have h0 := ht 0 (Set.mem_univ _); have h1 := ht 1 (Set.mem_univ _)
    show ext0 τ w i j (t 0) (t 1) ^ 2 = _
    unfold ext0; rw [ite_eq_left ⟨h0.2, h1.2⟩]
  · intro t ht
    show ext0 τ w i j (t 0) (t 1) ^ 2 = 0
    unfold ext0; rw [ite_eq_right]
    · norm_num
    · intro h'
      refine ht.2 fun k _ => ⟨(ht.1 k (Set.mem_univ _)).1, ?_⟩
      fin_cases k
      · exact h'.1
      · exact h'.2

theorem XXm_ext0 (E : Bl → ℝ) (g : I → ℝ) (ψ : Bl → I → Matrix m m ℝ) (Q H : Matrix m m ℝ) {τ β : ℝ} (h : τ ≤ β) (w : I → I → ℝ → ℝ → ℝ)
    (B B' : Bl) : XXm E g ψ (fun X => trace (Q * X)) H β (ext0 τ w) B B'
      = XXm E g ψ (fun X => trace (Q * NormedSpace.exp (-(β - τ) • H) * X)) H τ w B B' := by
  unfold XXm
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero (measurableSet_cube 4) (cube_mono h 4)]
  · refine setIntegral_congr_fun (measurableSet_cube 4) fun t ht => ?_
    have hk := fun k => (ht k (Set.mem_univ _)).2
    simp only [ext0]
    rw [ite_eq_left ⟨hk 0, hk 1⟩, ite_eq_left ⟨hk 2, hk 3⟩, TO_split Q H β τ]
  · intro t ht
    simp only [ext0]
    by_cases h1 : t 0 ≤ τ ∧ t 1 ≤ τ
    · by_cases h2 : t 2 ≤ τ ∧ t 3 ≤ τ
      · refine absurd (fun k _ => ⟨(ht.1 k (Set.mem_univ _)).1, ?_⟩) ht.2
        fin_cases k
        · exact h1.1
        · exact h1.2
        · exact h2.1
        · exact h2.2
      · rw [ite_eq_right h2]; ring
    · rw [ite_eq_right h1]; ring

variable {d : ℕ} {n : Fin d → ℕ} [hn : ∀ μ, NeZero (n μ)]

/-- **Gaussian domination in the ground state.**  If the inequality holds in `Tr Q e^{-βH}` for every `β > 0` and every weight, it holds for
the average over the lowest vectors of `H` in the range of `Q` (`P0` is the projection onto them), for every length `τ`. -/
theorem ground_GD (E : Blk n → ℝ) (g : I → ℝ) (ψ : Blk n → I → Matrix m m ℝ) {H Q P0 : Matrix m m ℝ} (E0 : ℝ)
    (hGD : ∀ β : ℝ, 0 < β → ∀ w, Weight β w → ∀ h : Bnd n → ℝ, TKm E g ψ (fun X => trace (Q * X)) H β w h
      ≤ (1 / 2 : ℝ) * wnm g β w * (∑ b, h b ^ 2) * trace (Q * NormedSpace.exp (-β • H)))
    (hlim : Tendsto (fun s : ℝ => Q * NormedSpace.exp (-s • (H - E0 • 1))) atTop (𝓝 P0))
    {τ : ℝ} (hτ : 0 < τ) {w : I → I → ℝ → ℝ → ℝ} (hw : Weight τ w) (h : Bnd n → ℝ) :
    TKm E g ψ (fun X => trace (P0 * X)) (H - E0 • 1) τ w h ≤ (1 / 2 : ℝ) * wnm g τ w * (∑ b, h b ^ 2) * trace P0 := by
  set H' := H - E0 • (1 : Matrix m m ℝ) with hH'
  have h1 : ∀ β : ℝ, τ < β → TKm E g ψ (fun X => trace (Q * NormedSpace.exp (-(β - τ) • H') * X)) H' τ w h
      ≤ (1 / 2 : ℝ) * wnm g τ w * (∑ b, h b ^ 2) * trace (Q * NormedSpace.exp (-β • H')) := by
    intro β hβ
    have h2 := hGD β (hτ.trans hβ) (ext0 τ w) (ext0_weight hw) h
    rw [wnm_ext0 g hβ.le] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (β * E0)).le
    have e1 : Real.exp (β * E0) * TKm E g ψ (fun X => trace (Q * X)) H β (ext0 τ w) h
        = TKm E g ψ (fun X => trace (Q * NormedSpace.exp (-(β - τ) • H') * X)) H' τ w h := by
      have e2 : ∀ B B', Real.exp (β * E0) * XXm E g ψ (fun X => trace (Q * X)) H β (ext0 τ w) B B'
          = XXm E g ψ (fun X => trace (Q * NormedSpace.exp (-(β - τ) • H') * X)) H' τ w B B' := by
        intro B B'
        rw [← XXm_ext0 E g ψ Q H' hβ.le]
        unfold XXm
        simp only [hH', TO_shift]
        have e3 : ∀ (i : Fin 4 → I), (∫ t in cube β 4, g (i 0) * g (i 1) * ext0 τ w (i 0) (i 1) (t 0) (t 1)
            * (g (i 2) * g (i 3) * ext0 τ w (i 2) (i 3) (t 2) (t 3))
            * (Real.exp (β * E0) * TO (fun X => trace (Q * X)) H β t ![ψ B (i 0), ψ B (i 1), ψ B' (i 2), ψ B' (i 3)]))
            = Real.exp (β * E0) * ∫ t in cube β 4, g (i 0) * g (i 1) * ext0 τ w (i 0) (i 1) (t 0) (t 1)
            * (g (i 2) * g (i 3) * ext0 τ w (i 2) (i 3) (t 2) (t 3))
            * TO (fun X => trace (Q * X)) H β t ![ψ B (i 0), ψ B (i 1), ψ B' (i 2), ψ B' (i 3)] := fun i => by
          rw [← integral_const_mul]; congr 1; funext t; ring
        simp only [e3, ← mul_sum]; ring
      unfold TKm
      rw [mul_sum]; refine sum_congr rfl fun b _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun b' _ => ?_
      rw [← e2, ← e2, ← e2, ← e2]; ring
    rw [e1] at h3
    refine h3.trans (le_of_eq ?_)
    rw [hH', exp_shift, mul_smul_comm, trace_smul, smul_eq_mul]; ring
  have l1 : Tendsto (fun β : ℝ => TKm E g ψ (fun X => trace (Q * NormedSpace.exp (-(β - τ) • H') * X)) H' τ w h) atTop
      (𝓝 (TKm E g ψ (fun X => trace (P0 * X)) H' τ w h)) := by
    have hs : Tendsto (fun β : ℝ => Q * NormedSpace.exp (-(β - τ) • H')) atTop (𝓝 P0) :=
      hlim.comp (tendsto_atTop_add_const_right atTop (-τ) tendsto_id)
    have hx : ∀ B B', Tendsto (fun β : ℝ => XXm E g ψ (fun X => trace (Q * NormedSpace.exp (-(β - τ) • H') * X)) H' τ w B B') atTop
        (𝓝 (XXm E g ψ (fun X => trace (P0 * X)) H' τ w B B')) := fun B B' =>
      (((XXlin E g ψ H' τ w hw B B').continuous_of_finiteDimensional).tendsto P0).comp hs
    unfold TKm
    exact tendsto_finset_sum _ fun b _ => tendsto_finset_sum _ fun b' _ =>
      ((((hx b.1 b'.1).sub (hx b.1 (shift b'.1 b'.2))).sub (hx (shift b.1 b.2) b'.1)).add
        (hx (shift b.1 b.2) (shift b'.1 b'.2))).const_mul _
  have l2 : Tendsto (fun β : ℝ => (1 / 2 : ℝ) * wnm g τ w * (∑ b, h b ^ 2) * trace (Q * NormedSpace.exp (-β • H'))) atTop
      (𝓝 ((1 / 2 : ℝ) * wnm g τ w * (∑ b, h b ^ 2) * trace P0)) :=
    (((continuous_id.matrix_trace).tendsto P0).comp hlim).const_mul _
  exact le_of_tendsto_of_tendsto l1 l2 ((eventually_gt_atTop τ).mono fun β hβ => h1 β hβ)

/-- `Tr P > 0` for a symmetric projection `P ≠ 0`. -/
theorem trace_proj_pos {P : Matrix m m ℝ} (hP : P.IsSymm) (hP2 : P * P = P) (h0 : P ≠ 0) : 0 < trace P := by
  have h := trace_proj_exp_pos hP hP2 h0 (H := 0) (by simp [Matrix.IsSymm])
  rwa [NormedSpace.exp_zero, mul_one] at h

end Ground

end PG
