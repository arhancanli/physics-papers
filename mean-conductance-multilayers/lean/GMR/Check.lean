import GMR.ThreeDim

/-!
# Checks of the statements

Smallest cases of the definitions, one instance of the hypotheses, and wrong variants of the
theorems that are false.
-/

open MeasureTheory Filter Topology ComplexConjugate

noncomputable section

namespace GMR

/-- A layer with the reflection probability `9/25` and the transmission probability `16/25`. -/
def demo : Scatterer := ⟨3 / 5, 4 / 5 * Complex.I, 3 / 5, 4 / 5 * Complex.I⟩

theorem demo_unitary : demo.Unitary := by
  unfold Scatterer.Unitary demo
  rw [Matrix.mem_unitaryGroup_iff]
  have c3 : (starRingEnd ℂ) 3 = 3 := Complex.conj_eq_iff_real.2 ⟨3, by norm_num⟩
  have c4 : (starRingEnd ℂ) 4 = 4 := Complex.conj_eq_iff_real.2 ⟨4, by norm_num⟩
  have c5 : (starRingEnd ℂ) 5 = 5 := Complex.conj_eq_iff_real.2 ⟨5, by norm_num⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, c3, c4, c5] <;>
    (try ring_nf) <;> (try simp) <;> (try norm_num)

theorem demo_mirror : demo.Mirror := ⟨rfl, rfl⟩

theorem demo_transmission : demo.transmission = 16 / 25 := by
  unfold Scatterer.transmission demo; norm_num [div_pow]

theorem nothing_transmission : nothing.transmission = 1 := by
  unfold Scatterer.transmission nothing; norm_num

theorem demo_t_ne : demo.t ≠ 0 := by unfold demo; simp

theorem nothing_t_ne : nothing.t ≠ 0 := by unfold nothing; simp

/-- **One layer:** the conductance is `T_A + T_B` for every direction of the magnetisation, so
`2 ≤ N` cannot be dropped in the strict inequality. -/
theorem one_layer (A B : Scatterer) :
    conductanceEqual A B parallel 1 = A.transmission + B.transmission ∧
      conductanceEqual A B alternating 1 = A.transmission + B.transmission := by
  constructor <;>
    simp [conductanceEqual, meanTEqual, stackT, stack, seen, parallel, alternating]

/-- **Two layers, first way:** the mean over the phase is the resistor model with the contact
resistance, `1 / (1 + r_A + r_B)` with `r = 1/T - 1`. -/
theorem two_layers {A B : Scatterer} (hA : A.Unitary) (hB : B.Unitary) (tA : A.t ≠ 0) (tB : B.t ≠ 0) :
    meanTEqual (alt A B) 2 = 1 / (1 + res A + res B) := by
  have h1 : meanTIndep (fun j => if Even j then A else B) 2 = meanTEqual (alt A B) 2 := by
    have := torMean_indep (alt A B) (N := 2) (σ := fun _ => (0 : Fin 1)) (fun j hj => by
      have : j = 0 := by omega
      simp [this])
    rw [← torMean_one]; exact this.symm
  rw [← h1, meanTIndep_word hA hB tA tB (fun j => Even j) (by norm_num)]
  have c1 : Nat.count (fun j => Even j) 2 = 1 := by decide
  have c2 : Nat.count (fun j => ¬ Even j) 2 = 1 := by decide
  rw [c1, c2]
  have h2 : wordT (fixedT (res A) (hA.good tA).res_nonneg) (fixedT (res B) (hB.good tB).res_nonneg) 1 1 =
      formT (two (fixedT (res A) (hA.good tA).res_nonneg) (fixedT (res B) (hB.good tB).res_nonneg) 1 0)
        (two (fixedT (res A) (hA.good tA).res_nonneg) (fixedT (res B) (hB.good tB).res_nonneg) 0 1) :=
    (formT_two _ _ 1 0 0 1).symm
  rw [h2]
  have single : ∀ {c : ℝ}, 0 ≤ c → push (Measure.dirac c) (Measure.dirac 0) = Measure.dirac c := by
    intro c hc
    have i1 := (law_push (law_dirac hc) (law_dirac le_rfl)).prob
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
    rw [integral_push (law_dirac hc) (law_dirac le_rfl) F.continuous (C := ‖F‖)
      fun x => by simpa using F.norm_coe_le_norm x]
    simp [mean1, step]
  have a0 := (hA.good tA).res_nonneg
  have b0 := (hB.good tB).res_nonneg
  show form (push (Measure.dirac (res A)) (Measure.dirac 0)) (push (Measure.dirac (res B)) (Measure.dirac 0)) = _
  rw [single a0, single b0]
  simp only [form, integral_dirac, ker]
  rw [abs_of_nonneg a0, abs_of_nonneg b0]

/-- **Two layers, second way:** the closed form of Theorem 1 gives the same number.  The two
formulas were proved on different ways. -/
theorem two_layers_agree {A B : Scatterer} (hA : A.Unitary) (hB : B.Unitary) (mA : A.Mirror)
    (mB : B.Mirror) (tA : A.t ≠ 0) (tB : B.t ≠ 0) :
    1 - ((‖A.r‖ + ‖B.r‖) * Real.tanh (Real.artanh ‖A.r‖ + Real.artanh ‖B.r‖) +
      (‖A.r‖ - ‖B.r‖) * Real.tanh (Real.artanh ‖A.r‖ - Real.artanh ‖B.r‖)) / 2 =
        1 / (1 + res A + res B) := by
  rw [← two_layers hA hB tA tB, meanTEqual_alt hA hB mA mB tA tB (by norm_num)]
  norm_num

/-- **A wrong variant fails:** for one fixed phase, without a mean, the order can be reversed. Two
layers with the transmissions `1` and `16/25`: `1 + 64/289 < 2 · 16/25`. -/
theorem fixed_phase_fails :
    (∑ s : Bool, stackT (seen nothing demo parallel s) (fun _ => Complex.I) 2) <
      ∑ s : Bool, stackT (seen nothing demo alternating s) (fun _ => Complex.I) 2 := by
  have e1 : stackT (seen nothing demo parallel true) (fun _ => Complex.I) 2 = 1 := by
    simp [stackT, stack, seen, parallel, comp, Scatterer.transmission, nothing]
  have e2 : stackT (seen nothing demo parallel false) (fun _ => Complex.I) 2 = 64 / 289 := by
    have : (comp demo Complex.I demo).t = -(8 / 17) * Complex.I := by
      simp only [comp, demo, Complex.I_sq]
      have h : (1 - -1 * (3 / 5) * (3 / 5) : ℂ) ≠ 0 := by norm_num
      rw [div_eq_iff h]
      linear_combination (16 / 25 * Complex.I) * Complex.I_sq
    simp only [stackT, stack, seen, parallel, Scatterer.transmission, Nat.add_one_sub_one]
    norm_num
    rw [this]; norm_num [div_pow]
  have e3 : stackT (seen nothing demo alternating true) (fun _ => Complex.I) 2 = 16 / 25 := by
    simp [stackT, stack, seen, alternating, comp, Scatterer.transmission, nothing, demo]
    norm_num
  have e4 : stackT (seen nothing demo alternating false) (fun _ => Complex.I) 2 = 16 / 25 := by
    simp [stackT, stack, seen, alternating, comp, Scatterer.transmission, nothing, demo]
    norm_num
  rw [Fintype.sum_bool, Fintype.sum_bool, e1, e2, e3, e4]
  norm_num

/-- **The hypotheses of Theorem 3 can be satisfied:** the layers `nothing` and `demo`, with
amplitudes that do not depend on the wave vector, Fermi wave number one, five layers. -/
theorem example_three_dimensions :
    ∃ D₀, ∀ D > D₀, conductance3D 1 (fun _ => nothing) (fun _ => demo) alternating (fun _ => D) 5 <
      conductance3D 1 (fun _ => nothing) (fun _ => demo) parallel (fun _ => D) 5 := by
  refine giant_magnetoresistance_equal ⟨measurable_const, measurable_const, measurable_const, measurable_const⟩
    ⟨measurable_const, measurable_const, measurable_const, measurable_const⟩
    (fun _ _ => nothing_unitary) (fun _ _ => demo_unitary) (fun _ _ => nothing_mirror)
    (fun _ _ => demo_mirror) ?_ (by norm_num)
  have h : {k ∈ fermiDisc 1 | nothing.transmission ≠ demo.transmission} = fermiDisc 1 := by
    ext k; simp [nothing_transmission, demo_transmission]; intro _; norm_num
  rw [h]
  have ho : IsOpen (fermiDisc 1) := isOpen_lt (by fun_prop) continuous_const
  exact (ho.measure_pos volume ⟨(0, 0), by simp [fermiDisc]⟩).ne'

/-- **Equal layers:** without a difference between the two types there is no effect, so the
hypothesis on the transmissions cannot be dropped. -/
theorem no_difference (A : Scatterer) (N : ℕ) :
    conductanceEqual A A alternating N = conductanceEqual A A parallel N := by
  have h : ∀ (m : ℕ → Bool) (s : Bool), seen A A m s = fun _ => A := by
    intro m s; funext j; simp [seen]
  simp only [conductanceEqual, h]

end GMR
