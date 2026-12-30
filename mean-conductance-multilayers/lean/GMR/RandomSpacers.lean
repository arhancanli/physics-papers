import GMR.Stack
import GMR.Words

/-!
# Theorem 2 for one channel, and three layers: independent spacer phases
-/

open MeasureTheory ComplexConjugate Filter Topology

noncomputable section

namespace GMR

/-- What the induction over the layers needs to know of a part of the stack. -/
structure Good (S : Scatterer) : Prop where
  t_ne : S.t ≠ 0
  sum : ‖S.t‖ ^ 2 + ‖S.r'‖ ^ 2 = 1

theorem Scatterer.Unitary.good {S : Scatterer} (h : S.Unitary) (ht : S.t ≠ 0) : Good S :=
  ⟨ht, h.normSq_right⟩

/-- The resistance `1/T - 1` without the contact resistance. -/
def res (S : Scatterer) : ℝ := 1 / S.transmission - 1

theorem Good.pos {S : Scatterer} (h : Good S) : 0 < S.transmission := by
  have := h.t_ne; unfold Scatterer.transmission; positivity

theorem Good.le_one {S : Scatterer} (h : Good S) : S.transmission ≤ 1 := by
  have := h.sum; unfold Scatterer.transmission; nlinarith [sq_nonneg ‖S.r'‖]

theorem Good.res_nonneg {S : Scatterer} (h : Good S) : 0 ≤ res S := by
  unfold res; rw [sub_nonneg, le_div_iff₀ h.pos, one_mul]; exact h.le_one

theorem Good.transmission_eq {S : Scatterer} (h : Good S) : S.transmission = ker (res S) 0 := by
  unfold ker
  rw [abs_of_nonneg h.res_nonneg, res, abs_zero]
  have := h.pos.ne'
  field_simp; ring

theorem normSq_sub_id (z r : ℂ) :
    ‖1 - z * r‖ ^ 2 - ‖conj r - z‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖r‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
  ring

section comp
variable {S₁ S₂ : Scatterer} {u : ℂ}

theorem comp_denominator (h₁ : Good S₁) (h₂ : S₂.Unitary) (ht : S₂.t ≠ 0) (hu : ‖u‖ = 1) :
    1 - u ^ 2 * S₁.r' * S₂.r ≠ 0 := by
  intro e
  have h3 : ‖u ^ 2 * S₁.r' * S₂.r‖ = 1 := by
    rw [show u ^ 2 * S₁.r' * S₂.r = 1 by linear_combination -e]; simp
  rw [norm_mul, norm_mul, norm_pow, hu, one_pow, one_mul] at h3
  have h4 := h₂.norm_r_lt ht
  have h5 : ‖S₁.r'‖ ≤ 1 := by
    have := h₁.sum; nlinarith [norm_nonneg S₁.r', sq_nonneg ‖S₁.t‖]
  nlinarith [norm_nonneg S₁.r', norm_nonneg S₂.r]

/-- Conservation of the current for the composition, right side. -/
theorem comp_good (h₁ : Good S₁) (h₂ : S₂.Unitary) (ht : S₂.t ≠ 0) (hu : ‖u‖ = 1) :
    Good (comp S₁ u S₂) := by
  have hD := comp_denominator h₁ h₂ ht hu
  have hu0 : u ≠ 0 := by intro e; rw [e] at hu; simp at hu
  refine ⟨div_ne_zero (mul_ne_zero (mul_ne_zero ht hu0) h₁.t_ne) hD, ?_⟩
  obtain ⟨r1, r2, r3, -⟩ := h₂.rel
  set Δ := S₂.r * S₂.r' - S₂.t * S₂.t' with hΔ
  have d1 : Δ * conj S₂.r = S₂.r' := by
    rw [hΔ]; linear_combination S₂.r' * r1 - S₂.t * r3
  have d2 : Δ * conj S₂.t = -S₂.t' := by
    rw [hΔ]; linear_combination S₂.r * r3 - S₂.t' * r1
  have hΔ1 : ‖Δ‖ ^ 2 = 1 := by
    have e1 := congrArg (fun z : ℂ => ‖z‖ ^ 2) d1
    have e2 := congrArg (fun z : ℂ => ‖z‖ ^ 2) d2
    simp only [norm_mul, Complex.norm_conj, norm_neg, mul_pow] at e1 e2
    have e3 : ‖S₂.t'‖ ^ 2 + ‖S₂.r'‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self] at r2
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      exact_mod_cast r2
    have e4 := h₂.normSq_left
    calc ‖Δ‖ ^ 2 = ‖Δ‖ ^ 2 * (‖S₂.r‖ ^ 2 + ‖S₂.t‖ ^ 2) := by rw [e4, mul_one]
      _ = 1 := by linarith
  have hr : (comp S₁ u S₂).r' = Δ * (conj S₂.r - u ^ 2 * S₁.r') / (1 - u ^ 2 * S₁.r' * S₂.r) := by
    rw [eq_div_iff hD]
    simp only [comp]
    rw [add_mul, div_mul_cancel₀ _ hD]
    linear_combination (-1 : ℂ) * d1 + (u ^ 2 * S₁.r') * hΔ
  have hid := normSq_sub_id (u ^ 2 * S₁.r') S₂.r
  have hz : ‖u ^ 2 * S₁.r'‖ ^ 2 = ‖S₁.r'‖ ^ 2 := by rw [norm_mul, norm_pow, hu]; ring
  rw [hz] at hid
  rw [hr]
  simp only [comp]
  rw [norm_div, norm_div, div_pow, div_pow, norm_mul, norm_mul, norm_mul, hu, mul_pow, mul_pow,
    mul_pow, hΔ1, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 (norm_ne_zero_iff.2 hD))]
  have e1 := h₁.sum
  have e4 := h₂.normSq_left
  have e5 : ‖S₁.r'‖ ^ 2 = 1 - ‖S₁.t‖ ^ 2 := by linarith
  have e6 : ‖S₂.r‖ ^ 2 = 1 - ‖S₂.t‖ ^ 2 := by linarith
  rw [e5, e6] at hid
  linarith

/-- The resistance of the composition as a function of the phase factor. -/
theorem res_comp (h₁ : Good S₁) (h₂ : S₂.Unitary) (ht : S₂.t ≠ 0) (hu : ‖u‖ = 1) :
    res (comp S₁ u S₂) = (res S₂ + res S₁ + 2 * res S₂ * res S₁) +
      2 * ((-(S₁.r' * S₂.r) / ((S₁.transmission * S₂.transmission : ℝ) : ℂ)) * u ^ 2).re := by
  have hD := comp_denominator h₁ h₂ ht hu
  have p1 := h₁.pos
  have p2 := (h₂.good ht).pos
  have e1 : ‖S₁.r'‖ ^ 2 = 1 - S₁.transmission := by
    have := h₁.sum; unfold Scatterer.transmission; linarith
  have e2 : ‖S₂.r‖ ^ 2 = 1 - S₂.transmission := by
    have := h₂.normSq_left; unfold Scatterer.transmission; linarith
  have hT : (comp S₁ u S₂).transmission =
      S₁.transmission * S₂.transmission / ‖1 - u ^ 2 * S₁.r' * S₂.r‖ ^ 2 := by
    unfold Scatterer.transmission
    simp only [comp]
    rw [norm_div, div_pow, norm_mul, norm_mul, hu]; ring
  have hDn : ‖1 - u ^ 2 * S₁.r' * S₂.r‖ ^ 2 = 1 + (1 - S₁.transmission) * (1 - S₂.transmission) -
      2 * (S₁.r' * S₂.r * u ^ 2).re := by
    have e3 : ∀ z : ℂ, ‖1 - z‖ ^ 2 = 1 + ‖z‖ ^ 2 - 2 * z.re := by
      intro z
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im]
      ring
    rw [e3, norm_mul, norm_mul, norm_pow, hu, one_pow, one_mul, mul_pow, e1, e2]
    congr 3; ring
  have hre : ((-(S₁.r' * S₂.r) / ((S₁.transmission * S₂.transmission : ℝ) : ℂ)) * u ^ 2).re =
      -(S₁.r' * S₂.r * u ^ 2).re / (S₁.transmission * S₂.transmission) := by
    rw [show (-(S₁.r' * S₂.r) / ((S₁.transmission * S₂.transmission : ℝ) : ℂ)) * u ^ 2 =
      (-(S₁.r' * S₂.r * u ^ 2)) / ((S₁.transmission * S₂.transmission : ℝ) : ℂ) by ring,
      Complex.div_ofReal_re, Complex.neg_re]
  rw [hre, res, hT, hDn, res, res]
  have hne : 1 + (1 - S₁.transmission) * (1 - S₂.transmission) - 2 * (S₁.r' * S₂.r * u ^ 2).re ≠ 0 := by
    rw [← hDn]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hD)
  have q1 := p1.ne'
  have q2 := p2.ne'
  field_simp
  ring

/-- **One spacer averaged**: any function of the resistance. -/
theorem mean_comp (h₁ : Good S₁) (h₂ : S₂.Unitary) (ht : S₂.t ≠ 0) {F : ℝ → ℝ} (hF : Continuous F) :
    ∫ θ, F (res (comp S₁ (factor θ) S₂)) ∂phase = mean1 F (res S₂) (res S₁) := by
  set c : ℂ := -(S₁.r' * S₂.r) / ((S₁.transmission * S₂.transmission : ℝ) : ℂ) with hc
  set k := res S₂ + res S₁ + 2 * res S₂ * res S₁ with hk
  have p1 := h₁.pos
  have p2 := (h₂.good ht).pos
  have hcont : Continuous fun θ : UnitAddCircle => F (k + 2 * (c * factor θ).re) :=
    hF.comp (continuous_const.add (continuous_const.mul
      (Complex.continuous_re.comp (continuous_const.mul continuous_factor))))
  have h3 := integral_phase_affine hcont.aestronglyMeasurable (n := 2) two_ne_zero 0
  have h4 : ∀ θ, F (res (comp S₁ (factor θ) S₂)) = F (k + 2 * (c * factor ((2 : ℤ) • θ + 0)).re) := by
    intro θ
    rw [res_comp h₁ h₂ ht (norm_factor θ), add_zero, two_zsmul, factor_add, ← pow_two]
  simp only [h4]
  rw [h3, integral_rot hF]
  have hcn : ‖c‖ = Real.sqrt (res S₂ * (1 + res S₂) * (res S₁ * (1 + res S₁))) := by
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq (by
      have := h₁.res_nonneg; have := (h₂.good ht).res_nonneg; positivity) (norm_nonneg _), ← pow_two, hc,
      norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos p1 p2),
      div_pow, mul_pow]
    have e1 : ‖S₁.r'‖ ^ 2 = 1 - S₁.transmission := by
      have := h₁.sum; unfold Scatterer.transmission; linarith
    have e2 : ‖S₂.r‖ ^ 2 = 1 - S₂.transmission := by
      have := h₂.normSq_left; unfold Scatterer.transmission; linarith
    rw [e1, e2, res, res]
    have q1 := p1.ne'
    have q2 := p2.ne'
    field_simp
    ring
  rw [hcn]
  rfl

end comp

section stack
variable {S : ℕ → Scatterer}

theorem stack_good (hU : ∀ j, (S j).Unitary) (ht : ∀ j, (S j).t ≠ 0) {u : ℕ → ℂ}
    (hu : ∀ j, ‖u j‖ = 1) (n : ℕ) : Good (stack S u n) := by
  induction n with
  | zero => exact (hU 0).good (ht 0)
  | succ n ih => exact comp_good ih (hU _) (ht _) (hu n)

/-- The amplitudes depend continuously on the phases. -/
theorem continuous_stack (hU : ∀ j, (S j).Unitary) (ht : ∀ j, (S j).t ≠ 0) {X : Type*}
    [TopologicalSpace X] {u : X → ℕ → ℂ} (hc : ∀ j, Continuous fun x => u x j)
    (hu : ∀ x j, ‖u x j‖ = 1) (n : ℕ) :
    Continuous (fun x => (stack S (u x) n).t) ∧ Continuous (fun x => (stack S (u x) n).r') := by
  induction n with
  | zero => simp only [stack]; exact ⟨continuous_const, continuous_const⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have hD : ∀ x, 1 - u x n ^ 2 * (stack S (u x) n).r' * (S (n + 1)).r ≠ 0 := fun x =>
      comp_denominator (stack_good hU ht (hu x) n) (hU _) (ht _) (hu x n)
    have h3 := hc n
    constructor
    · simp only [stack, comp]
      exact Continuous.div (by fun_prop) (by fun_prop) hD
    · simp only [stack, comp]
      exact continuous_const.add (Continuous.div (by fun_prop) (by fun_prop) hD)

theorem continuous_res_stack (hU : ∀ j, (S j).Unitary) (ht : ∀ j, (S j).t ≠ 0) {X : Type*}
    [TopologicalSpace X] {u : X → ℕ → ℂ} (hc : ∀ j, Continuous fun x => u x j)
    (hu : ∀ x j, ‖u x j‖ = 1) (n : ℕ) : Continuous fun x => res (stack S (u x) n) := by
  unfold res
  refine (continuous_const.div ?_ fun x => (stack_good hU ht (hu x) n).pos.ne').sub continuous_const
  exact ((continuous_stack hU ht hc hu n).1.norm).pow 2

/-- Only the first `n` spacers matter. -/
theorem stack_congr {u v : ℕ → ℂ} {n : ℕ} (h : ∀ j < n, u j = v j) : stack S u n = stack S v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [stack]
    rw [ih fun j hj => h j (by omega), h n (by omega)]

theorem norm_factors {n : ℕ} (x : Fin n → UnitAddCircle) (j : ℕ) : ‖factors x j‖ = 1 := by
  unfold factors; split_ifs
  · exact norm_factor _
  · simp

theorem continuous_factors {n : ℕ} (j : ℕ) : Continuous fun x : Fin n → UnitAddCircle => factors x j := by
  unfold factors
  by_cases h : j < n
  · simp only [h, dite_true]; exact continuous_factor.comp (continuous_apply _)
  · simp only [h, dite_false]; exact continuous_const

/-- Law of the resistance of the stack `S 0, …, S n`. -/
def lawOf (S : ℕ → Scatterer) (hU : ∀ j, (S j).Unitary) (ht : ∀ j, (S j).t ≠ 0) : ℕ → LawT
  | 0 => pushT (fixedT (res (S 0)) ((hU 0).good (ht 0)).res_nonneg) zeroT
  | n + 1 => pushT (fixedT (res (S (n + 1))) ((hU (n + 1)).good (ht (n + 1))).res_nonneg)
      (lawOf S hU ht n)

/-- **The mean over all phases as an integral over the law of the resistance.** -/
theorem integral_stack (hU : ∀ j, (S j).Unitary) (ht : ∀ j, (S j).t ≠ 0) (n : ℕ) {F : ℝ → ℝ}
    (hF : Continuous F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    ∫ x : Fin n → UnitAddCircle, F (res (stack S (factors x) n)) ∂(Measure.pi fun _ => phase) =
      ∫ y, F y ∂(lawOf S hU ht n).1 := by
  induction n generalizing F C with
  | zero =>
    have e : ∀ x : Fin 0 → UnitAddCircle, F (res (stack S (factors x) 0)) = F (res (S 0)) :=
      fun x => rfl
    simp only [e, integral_const]
    have h1 := ((hU 0).good (ht 0)).res_nonneg
    show _ = ∫ y, F y ∂(push (Measure.dirac (res (S 0))) (Measure.dirac 0))
    rw [integral_push (law_dirac h1) (law_dirac le_rfl) hF hC]
    simp [mean1, step]
  | succ n ih =>
    have h1 := ((hU (n + 1)).good (ht (n + 1))).res_nonneg
    set b := res (S (n + 1)) with hb
    have hm := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => phase) (Fin.last n)
    have e : ∀ x : Fin (n + 1) → UnitAddCircle, F (res (stack S (factors x) (n + 1))) =
        (fun p : UnitAddCircle × (Fin n → UnitAddCircle) =>
          F (res (comp (stack S (factors p.2) n) (factor p.1) (S (n + 1)))))
          (MeasurableEquiv.piFinSuccAbove (fun _ => UnitAddCircle) (Fin.last n) x) := by
      intro x
      have hx : MeasurableEquiv.piFinSuccAbove (fun _ => UnitAddCircle) (Fin.last n) x =
          (x (Fin.last n), fun j => x ((Fin.last n).succAbove j)) := rfl
      have e1 : stack S (factors x) n = stack S (factors fun j => x ((Fin.last n).succAbove j)) n := by
        refine stack_congr fun j hj => ?_
        have hj' : j < n + 1 := by omega
        simp only [factors, hj, hj', dite_true, Fin.succAbove_last]
        rfl
      have e2 : factors x n = factor (x (Fin.last n)) := by
        have hn : n < n + 1 := by omega
        simp only [factors, hn, dite_true]
        rfl
      rw [hx]
      simp only [stack]
      rw [e1, e2]
    have hcont : Continuous fun p : UnitAddCircle × (Fin n → UnitAddCircle) =>
        F (res (comp (stack S (factors p.2) n) (factor p.1) (S (n + 1)))) := by
      refine hF.comp ?_
      have hu : ∀ p : UnitAddCircle × (Fin n → UnitAddCircle), ∀ j,
          ‖(if j = n then factor p.1 else factors p.2 j)‖ = 1 := by
        intro p j; split_ifs
        · exact norm_factor _
        · exact norm_factors _ _
      have hc : ∀ j, Continuous fun p : UnitAddCircle × (Fin n → UnitAddCircle) =>
          (if j = n then factor p.1 else factors p.2 j) := by
        intro j; split_ifs
        · exact continuous_factor.comp continuous_fst
        · exact (continuous_factors j).comp continuous_snd
      have h := continuous_res_stack hU ht hc hu (n + 1)
      refine h.congr fun p => ?_
      simp only [stack, if_true]
      congr 2
      exact stack_congr fun j hj => by rw [if_neg (by omega)]
    simp only [e]
    rw [hm.integral_comp' (fun p : UnitAddCircle × (Fin n → UnitAddCircle) =>
          F (res (comp (stack S (factors p.2) n) (factor p.1) (S (n + 1)))))]
    rw [integral_prod_symm _ (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have h2 : ∀ y : Fin n → UnitAddCircle,
        ∫ θ, F (res (comp (stack S (factors y) n) (factor θ) (S (n + 1)))) ∂phase =
          mean1 F b (res (stack S (factors y) n)) := fun y =>
      mean_comp (stack_good hU ht (norm_factors y) n) (hU _) (ht _) hF
    simp only [h2]
    have c1 : Continuous fun x => mean1 F b x :=
      (continuous_mean1 hF).comp (Continuous.prodMk_right b)
    rw [ih c1 (abs_mean1_le hC b)]
    show _ = ∫ y, F y ∂(push (Measure.dirac b) (lawOf S hU ht n).1)
    rw [integral_push (law_dirac h1) (lawOf S hU ht n).2 hF hC]
    simp only [integral_dirac]

theorem meanTIndep_eq (hU : ∀ j, (S j).Unitary) (ht : ∀ j, (S j).t ≠ 0) (n : ℕ) :
    meanTIndep S (n + 1) = formT (lawOf S hU ht n) zeroT := by
  have h1 : ∀ x : Fin n → UnitAddCircle, stackT S (factors x) (n + 1) =
      ker (res (stack S (factors x) n)) 0 := fun x =>
    (stack_good hU ht (norm_factors x) n).transmission_eq
  have h2 := integral_stack hU ht n (F := fun y => ker y 0)
    (continuous_ker.comp (Continuous.prodMk_left 0)) (C := 1) fun y => abs_ker_le y 0
  have h3 : formT (lawOf S hU ht n) zeroT = ∫ y, ker y 0 ∂(lawOf S hU ht n).1 := by
    simp only [formT, form, zeroT, integral_dirac]
  rw [h3, ← h2]
  show ∫ x : Fin n → UnitAddCircle, stackT S (factors x) (n + 1) ∂(Measure.pi fun _ => phase) = _
  simp only [h1]

end stack

section types
variable {A B : Scatterer}

/-- The type of the layer `j` for the spin `s`. -/
theorem lawOf_seen (hA : A.Unitary) (hB : B.Unitary) (tA : A.t ≠ 0) (tB : B.t ≠ 0)
    (P : ℕ → Prop) [DecidablePred P] (hU : ∀ j, (if P j then A else B).Unitary)
    (ht : ∀ j, (if P j then A else B).t ≠ 0) (n : ℕ) :
    lawOf (fun j => if P j then A else B) hU ht n =
      two (fixedT (res A) (hA.good tA).res_nonneg) (fixedT (res B) (hB.good tB).res_nonneg)
        (Nat.count P (n + 1)) (Nat.count (fun j => ¬ P j) (n + 1)) := by
  have key : ∀ j X, pushT (fixedT (res (if P j then A else B)) ((hU j).good (ht j)).res_nonneg) X =
      if P j then pushT (fixedT (res A) (hA.good tA).res_nonneg) X
        else pushT (fixedT (res B) (hB.good tB).res_nonneg) X := by
    intro j X
    by_cases h : P j
    · simp only [h, if_true]
    · simp only [h, if_false]
  induction n with
  | zero =>
    rw [lawOf, key]
    by_cases h : P 0
    · simp [h, Nat.count_succ, two]
    · simp [h, Nat.count_succ, two]
  | succ n ih =>
    rw [lawOf, key, ih, Nat.count_succ (p := P) (n := n + 1),
      Nat.count_succ (p := fun j => ¬ P j) (n := n + 1)]
    by_cases h : P (n + 1)
    · simp only [h, if_true, not_true, if_false, add_zero]; exact two_push_left _ _ _ _
    · simp only [h, if_false, not_false_iff, if_true, add_zero]; exact two_push_right _ _ _ _

theorem count_add (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    Nat.count P N + Nat.count (fun j => ¬ P j) N = N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.count_succ, Nat.count_succ]
    by_cases h : P N
    · simp only [h, if_true, not_true, if_false]; omega
    · simp only [h, if_false, not_false_iff, if_true]; omega

/-- Mean transmission of a sequence of layers of two types: only the numbers of layers count. -/
theorem meanTIndep_word (hA : A.Unitary) (hB : B.Unitary) (tA : A.t ≠ 0) (tB : B.t ≠ 0)
    (P : ℕ → Prop) [DecidablePred P] {N : ℕ} (hN : 1 ≤ N) :
    meanTIndep (fun j => if P j then A else B) N =
      wordT (fixedT (res A) (hA.good tA).res_nonneg) (fixedT (res B) (hB.good tB).res_nonneg)
        (Nat.count P N) (Nat.count (fun j => ¬ P j) N) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hU : ∀ j, (if P j then A else B).Unitary := fun j => by split_ifs <;> assumption
  have ht : ∀ j, (if P j then A else B).t ≠ 0 := fun j => by split_ifs <;> assumption
  rw [meanTIndep_eq hU ht n, lawOf_seen hA hB tA tB P hU ht n]
  rfl

/-- Number of flipped layers among the first `N`. -/
def flipped (m : ℕ → Bool) (N : ℕ) : ℕ := Nat.count (fun j => m j = false) N

theorem flipped_le (m : ℕ → Bool) (N : ℕ) : flipped m N ≤ N := Nat.count_le _

theorem count_true (m : ℕ → Bool) (N : ℕ) :
    Nat.count (fun j => true = m j) N = N - flipped m N := by
  have h := count_add (fun j => m j = false) N
  have e : (Nat.count (fun j => true = m j) N) = Nat.count (fun j => ¬ m j = false) N := by
    congr 1; funext j; cases m j <;> simp
  rw [e]; unfold flipped; omega

theorem count_false (m : ℕ → Bool) (N : ℕ) :
    Nat.count (fun j => false = m j) N = flipped m N := by
  unfold flipped; congr 1; funext j; exact propext eq_comm

theorem count_not (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    Nat.count (fun j => ¬ P j) N = N - Nat.count P N := by
  have := count_add P N; omega

theorem two_swap (μ ν : LawT) (p q : ℕ) : two μ ν p q = two ν μ q p :=
  ((pushT_commute μ ν).iterate_iterate p q).eq zeroT

theorem wordT_swap (μ ν : LawT) (p q : ℕ) : wordT μ ν p q = wordT ν μ q p := by
  unfold wordT; rw [two_swap]

/-- The conductance with `ℓ` flipped layers. -/
theorem conductanceIndep_eq (hA : A.Unitary) (hB : B.Unitary) (tA : A.t ≠ 0) (tB : B.t ≠ 0)
    (m : ℕ → Bool) {N : ℕ} (hN : 1 ≤ N) :
    conductanceIndep A B m N =
      wordT (fixedT (res A) (hA.good tA).res_nonneg) (fixedT (res B) (hB.good tB).res_nonneg)
          (N - flipped m N) (flipped m N) +
        wordT (fixedT (res A) (hA.good tA).res_nonneg) (fixedT (res B) (hB.good tB).res_nonneg)
          (flipped m N) (N - flipped m N) := by
  have h1 := meanTIndep_word hA hB tA tB (fun j => true = m j) hN
  have h2 := meanTIndep_word hA hB tA tB (fun j => false = m j) hN
  rw [count_not, count_true] at h1
  rw [count_not, count_false] at h2
  have hf := flipped_le m N
  rw [show N - (N - flipped m N) = flipped m N by omega] at h1
  rw [conductanceIndep, Fintype.sum_bool]
  exact congrArg₂ (· + ·) h1 h2

theorem flipped_parallel (N : ℕ) : flipped parallel N = 0 := by
  unfold flipped; rw [Nat.count_eq_card_filter_range]; simp [parallel]

theorem meanTIndep_like {A B : Scatterer} (hA : A.Unitary) (hB : B.Unitary) (tA : A.t ≠ 0)
    (tB : B.t ≠ 0) {N : ℕ} (hN : 1 ≤ N) : meanTIndep (fun _ => A) N =
      wordT (fixedT (res A) (hA.good tA).res_nonneg) (fixedT (res B) (hB.good tB).res_nonneg) N 0 := by
  have h := meanTIndep_word hA hB tA tB (fun _ => True) hN
  rw [count_not] at h
  have : Nat.count (fun _ => True) N = N := by rw [Nat.count_eq_card_filter_range]; simp
  rw [this] at h
  simpa using h

theorem conductanceIndep_parallel (hA : A.Unitary) (hB : B.Unitary) (tA : A.t ≠ 0) (tB : B.t ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) : conductanceIndep A B parallel N =
      meanTIndep (fun _ => A) N + meanTIndep (fun _ => B) N := by
  rw [conductanceIndep_eq hA hB tA tB parallel hN, flipped_parallel, meanTIndep_like hA hB tA tB hN,
    meanTIndep_like hB hA tB tA hN, wordT_swap (fixedT (res B) _)]
  rfl

/-- **Theorem 2 for one channel and fixed layers.**  Independent, uniformly distributed spacer
phases, an even number `N` of layers of which `ℓ` are flipped, in any order.  With the mean
transmissions `a = E T(A, …, A)` and `b = E T(B, …, B)` of the two spins in the parallel state and
`ϑ = ℓ/N`, the mean conductance is at most `a^(1-ϑ) b^ϑ + a^ϑ b^(1-ϑ)`, and this is at most the mean
conductance `a + b` of the parallel state. -/
theorem independent_spacers (hA : A.Unitary) (hB : B.Unitary) (tA : A.t ≠ 0) (tB : B.t ≠ 0)
    (m : ℕ → Bool) {N : ℕ} (hN : 1 ≤ N) (hev : Even N) :
    let a := meanTIndep (fun _ => A) N
    let b := meanTIndep (fun _ => B) N
    let ϑ := (flipped m N : ℝ) / N
    conductanceIndep A B m N ≤ a ^ (1 - ϑ) * b ^ ϑ + a ^ ϑ * b ^ (1 - ϑ) ∧
      a ^ (1 - ϑ) * b ^ ϑ + a ^ ϑ * b ^ (1 - ϑ) ≤ a + b ∧
      conductanceIndep A B parallel N = a + b := by
  intro a b ϑ
  have ea : a = _ := meanTIndep_like hA hB tA tB hN
  have eb : b = _ := (meanTIndep_like hB hA tB tA hN).trans (wordT_swap _ _ _ _)
  have hpar := conductanceIndep_parallel hA hB tA tB hN
  set μ := fixedT (res A) (hA.good tA).res_nonneg
  set ν := fixedT (res B) (hB.good tB).res_nonneg
  have hf := flipped_le m N
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have a0 : 0 < a := by rw [ea]; exact wordT_pos _ _ _ _
  have b0 : 0 < b := by rw [eb]; exact wordT_pos _ _ _ _
  have t0 : 0 ≤ ϑ := by positivity
  have t1 : 0 ≤ 1 - ϑ := by
    have : ϑ ≤ 1 := by
      simp only [ϑ]; rw [div_le_one hNpos]; exact_mod_cast hf
    linarith
  have esub : ((N - flipped m N : ℕ) : ℝ) / N = 1 - ϑ := by
    rw [Nat.cast_sub hf, sub_div, div_self hNpos.ne']
  have s1 : N - flipped m N + flipped m N = N := by omega
  have s2 : flipped m N + (N - flipped m N) = N := by omega
  refine ⟨?_, two_means a0 b0 t1 t0 (by ring), hpar⟩
  rw [conductanceIndep_eq hA hB tA tB m hN]
  have h1 := rpow_of_log (wordT_pos μ ν (N - flipped m N) (flipped m N)) (wordT_pos μ ν _ 0)
    (wordT_pos μ ν 0 _) (by omega) (log_word μ ν (by rwa [s1]))
  have h2 := rpow_of_log (wordT_pos μ ν (flipped m N) (N - flipped m N)) (wordT_pos μ ν _ 0)
    (wordT_pos μ ν 0 _) (by omega) (log_word μ ν (by rwa [s2]))
  rw [s1, ← ea, ← eb, esub] at h1
  rw [s2, ← ea, ← eb, esub] at h2
  exact add_le_add h1 h2

theorem res_inj (hA : A.Unitary) (hB : B.Unitary) (tA : A.t ≠ 0) (tB : B.t ≠ 0)
    (h : A.transmission ≠ B.transmission) : res A ≠ res B := by
  intro e
  apply h
  rw [(hA.good tA).transmission_eq, (hB.good tB).transmission_eq, e]

/-- **Theorem 2, strict inequality:** if some, but not all layers are flipped and the two types have
different transmissions, the parallel state conducts strictly better. -/
theorem independent_spacers_strict (hA : A.Unitary) (hB : B.Unitary) (tA : A.t ≠ 0) (tB : B.t ≠ 0)
    (hAB : A.transmission ≠ B.transmission) (m : ℕ → Bool) {N : ℕ} (hev : Even N)
    (h0 : 0 < flipped m N) (h1 : flipped m N < N) :
    conductanceIndep A B m N < conductanceIndep A B parallel N := by
  have hN : 1 ≤ N := by omega
  have hf := flipped_le m N
  rw [conductanceIndep_eq hA hB tA tB m hN, conductanceIndep_eq hA hB tA tB parallel hN,
    flipped_parallel]
  have h := word_strict (hA.good tA).res_nonneg (hB.good tB).res_nonneg (res_inj hA hB tA tB hAB)
    (p := N - flipped m N) (q := flipped m N) (by omega) h0
    (by rwa [show N - flipped m N + flipped m N = N by omega])
  rw [show N - flipped m N + flipped m N = N by omega] at h
  exact h

/-- `G ≤ 2√(ab)` if half of the layers are flipped, in particular for the alternating state. -/
theorem flipped_alternating (n : ℕ) : flipped alternating (2 * n) = n := by
  unfold flipped alternating
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.count_succ, Nat.count_succ, ih]
    simp [Nat.even_add_one]

theorem alternating_bound (hA : A.Unitary) (hB : B.Unitary) (tA : A.t ≠ 0) (tB : B.t ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    conductanceIndep A B alternating (2 * n) ≤
      2 * Real.sqrt (meanTIndep (fun _ => A) (2 * n) * meanTIndep (fun _ => B) (2 * n)) := by
  have h := (independent_spacers hA hB tA tB alternating (N := 2 * n) (by omega) ⟨n, by ring⟩).1
  simp only [flipped_alternating] at h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have e : (n : ℝ) / ((2 * n : ℕ) : ℝ) = 1 / 2 := by push_cast; field_simp
  rw [e] at h
  have a0 : 0 ≤ meanTIndep (fun _ => A) (2 * n) :=
    integral_nonneg fun x => by unfold stackT Scatterer.transmission; positivity
  have b0 : 0 ≤ meanTIndep (fun _ => B) (2 * n) :=
    integral_nonneg fun x => by unfold stackT Scatterer.transmission; positivity
  rw [Real.sqrt_eq_rpow, Real.mul_rpow a0 b0]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  linarith

/-! ### Three layers -/

theorem three_poly {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y) :
    ((1 + x) ^ 2 * (1 + 4 * x)) ^ 2 * ((1 + y) ^ 2 * (1 + 4 * y)) <
      ((1 + y) * (y + (1 + 2 * x) ^ 2)) ^ 3 := by
  have h1 : (1 + y) * (y + (1 + 2 * x) ^ 2) ^ 3 - (1 + x) ^ 4 * (1 + 4 * x) ^ 2 * (1 + 4 * y) =
      (y - x) ^ 2 * (y ^ 2 + (12 * x ^ 2 + 14 * x + 4) * y +
        (3 * ((1 + x) * (1 + 4 * x)) + 3 * ((1 + x) * (1 + 4 * x)) ^ 2 - x)) := by ring
  have h2 : 0 < (y - x) ^ 2 := by
    have : y - x ≠ 0 := fun e => hxy (by linarith)
    positivity
  have h3 : 0 < y ^ 2 + (12 * x ^ 2 + 14 * x + 4) * y +
        (3 * ((1 + x) * (1 + 4 * x)) + 3 * ((1 + x) * (1 + 4 * x)) ^ 2 - x) := by
    have : 0 ≤ (12 * x ^ 2 + 14 * x + 4) * y := by positivity
    have : 0 ≤ 3 * ((1 + x) * (1 + 4 * x)) ^ 2 := by positivity
    nlinarith [sq_nonneg x, sq_nonneg y]
  have h4 := mul_pos h2 h3
  have h5 : 0 < (1 + y) ^ 2 := by positivity
  nlinarith [mul_pos h5 h4]

theorem word_three_log {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) :
    3 * Real.log (wordT (fixedT a ha) (fixedT b hb) 2 1) <
      2 * Real.log (wordT (fixedT a ha) (fixedT b hb) 3 0) +
        Real.log (wordT (fixedT a ha) (fixedT b hb) 0 3) := by
  have e1 : wordT (fixedT a ha) (fixedT b hb) 3 0 = wordT (fixedT a ha) (fixedT a ha) 2 1 := by
    unfold wordT two; rfl
  have e2 : wordT (fixedT a ha) (fixedT b hb) 0 3 = wordT (fixedT b hb) (fixedT b hb) 2 1 := by
    unfold wordT two; rfl
  rw [e1, e2, word_all, word_all, word_three]
  have l : ∀ {z : ℝ}, 0 < z → Real.log (1 / Real.sqrt z) = -(Real.log z / 2) := by
    intro z hz; rw [one_div, Real.log_inv, Real.log_sqrt hz.le]
  have p1 : 0 < (1 + b) * (b + (1 + 2 * a) ^ 2) := by positivity
  have p2 : 0 < (1 + a) ^ 2 * (1 + 4 * a) := by positivity
  have p3 : 0 < (1 + b) ^ 2 * (1 + 4 * b) := by positivity
  rw [l p1, l p2, l p3]
  have h := Real.log_lt_log (by positivity) (three_poly ha hb hab)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

/-- **Three layers** (Proposition 5): the parallel state conducts strictly better than each state
with one or two flipped layers. -/
theorem word_three_strict {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) :
    wordT (fixedT a ha) (fixedT b hb) 2 1 + wordT (fixedT a ha) (fixedT b hb) 1 2 <
      wordT (fixedT a ha) (fixedT b hb) 3 0 + wordT (fixedT a ha) (fixedT b hb) 0 3 := by
  set μ := fixedT a ha
  set ν := fixedT b hb
  have hA := wordT_pos μ ν 3 0
  have hB := wordT_pos μ ν 0 3
  have l1 := word_three_log ha hb hab
  have l2 := word_three_log hb ha hab.symm
  rw [wordT_swap (fixedT b hb) (fixedT a ha), wordT_swap (fixedT b hb) (fixedT a ha),
    wordT_swap (fixedT b hb) (fixedT a ha)] at l2
  have h1 : wordT μ ν 2 1 ≤ wordT μ ν 3 0 ^ ((2 : ℝ) / 3) * wordT μ ν 0 3 ^ ((1 : ℝ) / 3) := by
    have := rpow_of_log (wordT_pos μ ν 2 1) hA hB (p := 2) (q := 1) (by norm_num)
      (by push_cast; norm_num; linarith)
    simpa using this
  have h2 : wordT μ ν 1 2 < wordT μ ν 3 0 ^ ((1 : ℝ) / 3) * wordT μ ν 0 3 ^ ((2 : ℝ) / 3) := by
    rw [Real.rpow_def_of_pos hA, Real.rpow_def_of_pos hB, ← Real.exp_add,
      ← Real.log_lt_iff_lt_exp (wordT_pos μ ν 1 2)]
    linarith
  have h3 := two_means hA hB (w := (2 : ℝ) / 3) (v := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem three_layers (hA : A.Unitary) (hB : B.Unitary) (tA : A.t ≠ 0) (tB : B.t ≠ 0)
    (hAB : A.transmission ≠ B.transmission) (m : ℕ → Bool) (h0 : 0 < flipped m 3)
    (h1 : flipped m 3 < 3) : conductanceIndep A B m 3 < conductanceIndep A B parallel 3 := by
  rw [conductanceIndep_eq hA hB tA tB m (by norm_num),
    conductanceIndep_eq hA hB tA tB parallel (by norm_num), flipped_parallel]
  have h := word_three_strict (hA.good tA).res_nonneg (hB.good tB).res_nonneg
    (res_inj hA hB tA tB hAB)
  have : flipped m 3 = 1 ∨ flipped m 3 = 2 := by omega
  rcases this with e | e <;> rw [e]
  · exact h
  · rw [add_comm]; exact h

/-- **The alternating state is strictly worse** for three layers and for every even number. -/
theorem alternating_strict (hA : A.Unitary) (hB : B.Unitary) (tA : A.t ≠ 0) (tB : B.t ≠ 0)
    (hAB : A.transmission ≠ B.transmission) {N : ℕ} (hN : 2 ≤ N) (h : Even N ∨ N = 3) :
    conductanceIndep A B alternating N < conductanceIndep A B parallel N := by
  rcases h with h | rfl
  · obtain ⟨n, hn⟩ := h
    have e : N = 2 * n := by omega
    subst e
    refine independent_spacers_strict hA hB tA tB hAB _ ⟨n, by ring⟩ ?_ ?_ <;>
      rw [flipped_alternating] <;> omega
  · have e : flipped alternating 3 = 1 := by decide
    exact three_layers hA hB tA tB hAB _ (by rw [e]; norm_num) (by rw [e]; norm_num)

end types

end GMR
