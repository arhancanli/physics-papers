import GMR.Resistor

/-!
# Words of two types of layers: Cauchy-Schwarz and the geometric mean
-/

open MeasureTheory Filter Topology

noncomputable section

namespace GMR

/-- Laws of resistances as a type. -/
abbrev LawT := {μ : Measure ℝ // Law μ}

def pushT (μ lam : LawT) : LawT := ⟨push μ.1 lam.1, law_push μ.2 lam.2⟩

theorem pushT_commute (μ ν : LawT) : Function.Commute (pushT μ) (pushT ν) := fun lam =>
  Subtype.ext (push_comm μ.2 ν.2 lam.2)

/-- No layer at all: resistance zero. -/
def zeroT : LawT := ⟨Measure.dirac 0, law_dirac le_rfl⟩

/-- A layer with the fixed resistance `b`. -/
def fixedT (b : ℝ) (hb : 0 ≤ b) : LawT := ⟨Measure.dirac b, law_dirac hb⟩

/-- `p` layers of the first and `q` layers of the second type. -/
def two (μ ν : LawT) (p q : ℕ) : LawT := (pushT μ)^[p] ((pushT ν)^[q] zeroT)

def formT (X Y : LawT) : ℝ := form X.1 Y.1

theorem hasSum_formT (X Y : LawT) :
    HasSum (fun m => moment X.1 m * moment Y.1 m) (formT X Y) := by
  have := X.2.prob
  have := Y.2.prob
  exact hasSum_form X.1 Y.1

theorem formT_symm (X Y : LawT) : formT X Y = formT Y X :=
  (hasSum_formT X Y).unique ((hasSum_formT Y X).congr_fun fun _ => mul_comm _ _)

theorem formT_push (μ X Y : LawT) : formT (pushT μ X) Y = formT X (pushT μ Y) :=
  form_push μ.2 X.2 Y.2

theorem formT_iter (μ : LawT) (p : ℕ) (X Y : LawT) :
    formT ((pushT μ)^[p] X) Y = formT X ((pushT μ)^[p] Y) := by
  induction p generalizing X with
  | zero => rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply, ih, formT_push, ← Function.iterate_succ_apply' (pushT μ) p Y]

theorem two_push_left (μ ν : LawT) (p q : ℕ) : pushT μ (two μ ν p q) = two μ ν (p + 1) q := by
  rw [two, two, Function.iterate_succ_apply']

theorem two_push_right (μ ν : LawT) (p q : ℕ) : pushT ν (two μ ν p q) = two μ ν p (q + 1) := by
  rw [two, two, Function.iterate_succ_apply']
  exact (((pushT_commute μ ν).iterate_left p).eq _).symm

/-- Only the numbers of the layers of both types count. -/
theorem formT_two (μ ν : LawT) (p q p' q' : ℕ) :
    formT (two μ ν p q) (two μ ν p' q') = formT (two μ ν (p + p') (q + q')) zeroT := by
  have h1 : ∀ k, (pushT μ)^[k] (two μ ν p q) = two μ ν (p + k) q := by
    intro k; rw [two, two, ← Function.iterate_add_apply, add_comm k p]
  have h2 : ∀ k r, (pushT ν)^[k] (two μ ν r q) = two μ ν r (q + k) := by
    intro k r
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, two_push_right]; rfl
  conv_lhs => rw [show two μ ν p' q' = (pushT μ)^[p'] ((pushT ν)^[q'] zeroT) from rfl]
  rw [← formT_iter, ← formT_iter, h1, h2]

/-- Mean transmission of `p` layers of the first and `q` layers of the second type. -/
def wordT (μ ν : LawT) (p q : ℕ) : ℝ := formT (two μ ν p q) zeroT

theorem moment_nonneg (X : LawT) (m : ℕ) : 0 ≤ moment X.1 m :=
  integral_nonneg fun x => hh_nonneg m x

theorem moment_zero_pos (X : LawT) : 0 < moment X.1 0 := by
  have := X.2.prob
  have hint : Integrable (hh 0) X.1 := integrable_of_bdd (continuous_hh 0) (abs_hh_le 0)
  rw [moment, integral_pos_iff_support_of_nonneg (hh_nonneg 0) hint]
  have : Function.support (hh 0) = Set.univ := by
    ext x
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    unfold hh; positivity
  rw [this]; simp

theorem formT_pos (X Y : LawT) : 0 < formT X Y := by
  have h := hasSum_formT X Y
  have h1 : moment X.1 0 * moment Y.1 0 ≤ formT X Y :=
    le_hasSum h 0 fun m _ => mul_nonneg (moment_nonneg X m) (moment_nonneg Y m)
  exact lt_of_lt_of_le (mul_pos (moment_zero_pos X) (moment_zero_pos Y)) h1

theorem hasSum_sq_sub (X Y : LawT) : HasSum (fun m => (moment X.1 m - moment Y.1 m) ^ 2)
    (formT X X + formT Y Y - 2 * formT X Y) := by
  have h := ((hasSum_formT X X).add (hasSum_formT Y Y)).sub ((hasSum_formT X Y).mul_left 2)
  exact h.congr_fun fun m => by ring

/-- Cauchy-Schwarz for the form. -/
theorem formT_cs (X Y : LawT) : formT X Y ^ 2 ≤ formT X X * formT Y Y := by
  have h : ∀ t : ℝ, 0 ≤ formT X X * (t * t) + 2 * formT X Y * t + formT Y Y := by
    intro t
    have h1 := (((hasSum_formT X X).mul_left (t * t)).add ((hasSum_formT X Y).mul_left (2 * t))).add
      (hasSum_formT Y Y)
    have h2 := h1.nonneg fun m => (by
      have : t * t * (moment X.1 m * moment X.1 m) + 2 * t * (moment X.1 m * moment Y.1 m) +
        moment Y.1 m * moment Y.1 m = (t * moment X.1 m + moment Y.1 m) ^ 2 := by ring
      rw [this]; positivity)
    linarith
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

/-- The mean of `1 + 2x`, that is of `2/T - 1`. -/
def big (X : LawT) : ENNReal := ∫⁻ x, ENNReal.ofReal (1 + 2 * |x|) ∂X.1

theorem hasSum_hh (x : ℝ) : HasSum (fun m : ℕ => (2 * m + 1) * hh m x) (1 + 2 * |x|) := by
  have h0 : 0 ≤ |x| / (1 + |x|) := by positivity
  have hn : ‖|x| / (1 + |x|)‖ < 1 := by rw [Real.norm_of_nonneg h0]; exact frac_lt x
  have h1 := hasSum_geometric_of_lt_one h0 (frac_lt x)
  have h2 := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have h := ((h2.mul_left 2).add h1).mul_left (1 / (1 + |x|))
  have hx : (1 + |x|) ≠ 0 := by positivity
  have e : 1 / (1 + |x|) * (2 * (|x| / (1 + |x|) / (1 - |x| / (1 + |x|)) ^ 2) +
      (1 - |x| / (1 + |x|))⁻¹) = 1 + 2 * |x| := by
    have e2 : 1 - |x| / (1 + |x|) = 1 / (1 + |x|) := by field_simp; ring
    rw [e2]; field_simp; ring
  rw [e] at h
  exact h.congr_fun fun m => by unfold hh; ring

/-- The moments determine the mean of `1 + 2x`. -/
theorem big_eq_tsum (X : LawT) :
    big X = ∑' m : ℕ, ENNReal.ofReal ((2 * m + 1) * moment X.1 m) := by
  have := X.2.prob
  have h1 : ∀ x : ℝ, ENNReal.ofReal (1 + 2 * |x|) = ∑' m : ℕ, ENNReal.ofReal ((2 * m + 1) * hh m x) := by
    intro x
    rw [← (hasSum_hh x).tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun m => mul_nonneg (by positivity) (hh_nonneg m x)) (hasSum_hh x).summable]
  unfold big
  simp only [h1]
  have hm : ∀ m : ℕ, AEMeasurable (fun x => ENNReal.ofReal ((2 * m + 1) * hh m x)) X.1 := fun m =>
    (ENNReal.measurable_ofReal.comp ((continuous_hh m).measurable.const_mul _)).aemeasurable
  rw [lintegral_tsum hm]
  congr 1; funext m
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_of_bdd (continuous_hh m) (abs_hh_le m)).const_mul _)
    (Eventually.of_forall fun x => mul_nonneg (by positivity) (hh_nonneg m x)), integral_const_mul]
  rfl

theorem big_congr {X Y : LawT} (h : ∀ m, moment X.1 m = moment Y.1 m) : big X = big Y := by
  rw [big_eq_tsum, big_eq_tsum]; simp only [h]

theorem integral_step (b x : ℝ) :
    ∫ θ, (1 + 2 * step b x θ) ∂phase = (1 + 2 * b) * (1 + 2 * x) := by
  have h0 : ∫ θ, (factor θ).re ∂phase = 0 := by
    have h := integral_phase_eq_circleAverage (fun ω => ω.re)
    have h2 := circleAverage_re (h := fun ω => ω) (fun z _ => differentiableAt_id)
    rw [h]; simpa using h2
  have hc : Continuous fun θ : UnitAddCircle => (factor θ).re :=
    Complex.continuous_re.comp continuous_factor
  have e : ∀ θ, 1 + 2 * step b x θ = (1 + 2 * b) * (1 + 2 * x) +
      4 * Real.sqrt (b * (1 + b) * (x * (1 + x))) * (factor θ).re := by
    intro θ; unfold step; ring
  have h1 : ∫ _ : UnitAddCircle, (1 + 2 * b) * (1 + 2 * x) ∂phase = (1 + 2 * b) * (1 + 2 * x) := by simp
  have h2 : ∫ θ, 4 * Real.sqrt (b * (1 + b) * (x * (1 + x))) * (factor θ).re ∂phase = 0 := by
    rw [integral_const_mul, h0, mul_zero]
  simp only [e]
  rw [integral_add (integrable_const _) ((integrable_of_bdd hc abs_factor_re).const_mul _), h1, h2,
    add_zero]

/-- The mean of `1 + 2x` is multiplicative. -/
theorem lintegral_big_push {b : ℝ} (hb : 0 ≤ b) {lam : Measure ℝ} (hl : Law lam) :
    ∫⁻ y, ENNReal.ofReal (1 + 2 * |y|) ∂(push (Measure.dirac b) lam) =
      ENNReal.ofReal (1 + 2 * b) * ∫⁻ y, ENNReal.ofReal (1 + 2 * |y|) ∂lam := by
  have := hl.prob
  have hm : Measurable fun y : ℝ => ENNReal.ofReal (1 + 2 * |y|) := by fun_prop
  have hs : Measurable fun p : ℝ × ℝ × UnitAddCircle => ENNReal.ofReal (1 + 2 * |step p.2.1 p.1 p.2.2|) :=
    hm.comp continuous_step'.measurable
  have inner : ∀ x : ℝ, 0 ≤ x → ∫⁻ q : ℝ × UnitAddCircle, ENNReal.ofReal (1 + 2 * |step q.1 x q.2|)
      ∂((Measure.dirac b).prod phase) = ENNReal.ofReal (1 + 2 * b) * ENNReal.ofReal (1 + 2 * |x|) := by
    intro x hx
    have hc : Continuous fun θ : UnitAddCircle => step b x θ :=
      continuous_step.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hc1 : Continuous fun q : ℝ × UnitAddCircle => step q.1 x q.2 :=
      continuous_step.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    have hs1 : Measurable fun q : ℝ × UnitAddCircle => ENNReal.ofReal (1 + 2 * |step q.1 x q.2|) :=
      hm.comp hc1.measurable
    rw [Measure.dirac_prod, lintegral_map hs1 measurable_prodMk_left]
    calc ∫⁻ θ, ENNReal.ofReal (1 + 2 * |step b x θ|) ∂phase
        = ∫⁻ θ, ENNReal.ofReal (1 + 2 * step b x θ) ∂phase := by
          refine lintegral_congr fun θ => ?_
          rw [abs_of_nonneg (step_nonneg hb hx θ)]
      _ = ENNReal.ofReal (∫ θ, (1 + 2 * step b x θ) ∂phase) := by
          refine (ofReal_integral_eq_lintegral_ofReal
            ((continuous_const.add (continuous_const.mul hc)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) (Eventually.of_forall fun θ => ?_)).symm
          have := step_nonneg hb hx θ
          show (0 : ℝ) ≤ 1 + 2 * step b x θ
          linarith
      _ = _ := by
          rw [integral_step, ENNReal.ofReal_mul (by linarith), abs_of_nonneg hx]
  unfold push
  rw [lintegral_map hm continuous_step'.measurable, MeasureTheory.lintegral_prod _ hs.aemeasurable,
    ← lintegral_const_mul _ hm]
  refine lintegral_congr_ae ?_
  filter_upwards [hl.nonneg] with x hx
  exact inner x hx

theorem big_push (b : ℝ) (hb : 0 ≤ b) (X : LawT) :
    big (pushT (fixedT b hb) X) = ENNReal.ofReal (1 + 2 * b) * big X :=
  lintegral_big_push hb X.2

theorem big_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p q : ℕ) :
    big (two (fixedT a ha) (fixedT b hb) p q) =
      ENNReal.ofReal ((1 + 2 * a) ^ p * (1 + 2 * b) ^ q) := by
  have h0 : big zeroT = 1 := by
    unfold big zeroT
    simp only
    rw [lintegral_dirac' _ (by fun_prop)]; simp
  have hq : big ((pushT (fixedT b hb))^[q] zeroT) = ENNReal.ofReal ((1 + 2 * b) ^ q) := by
    induction q with
    | zero => simpa using h0
    | succ q ih =>
      rw [Function.iterate_succ_apply', big_push, ih, ← ENNReal.ofReal_mul (by linarith), pow_succ,
        mul_comm]
  induction p with
  | zero => simpa [two] using hq
  | succ p ih =>
    rw [← two_push_left, big_push, ih, ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring

/-- Laws with different means of `1 + 2x` are separated by the form. -/
theorem formT_strict {X Y : LawT} (h : big X ≠ big Y) :
    2 * formT X Y < formT X X + formT Y Y := by
  have hs := hasSum_sq_sub X Y
  have h0 : 0 ≤ formT X X + formT Y Y - 2 * formT X Y := hs.nonneg fun m => sq_nonneg _
  rcases h0.lt_or_eq with h1 | h1
  · linarith
  · exfalso
    rw [← h1] at hs
    have h2 := (hasSum_zero_iff_of_nonneg fun m => sq_nonneg _).1 hs
    refine h (big_congr fun m => ?_)
    have h3 := congrFun h2 m
    simp only [Pi.zero_apply] at h3
    linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h3]

/-! ### Discrete log-convexity -/

/-- A sequence that is convex on `0, …, n` lies below its chord. -/
theorem below_chord (u : ℕ → ℝ) (n : ℕ) (h : ∀ q, q + 2 ≤ n → 2 * u (q + 1) ≤ u q + u (q + 2))
    {q : ℕ} (hq : q ≤ n) : n * u q ≤ (n - q) * u 0 + q * u n := by
  have mono : ∀ k i, i + k + 1 ≤ n → u (i + 1) - u i ≤ u (i + k + 1) - u (i + k) := by
    intro k i
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := h (i + k) (by omega)
      have e1 : i + (k + 1) + 1 = i + k + 2 := by ring
      have e2 : i + (k + 1) = i + k + 1 := by ring
      rw [e1, e2]; linarith
  rcases hq.lt_or_eq with hlt | rfl
  · have A : ∀ r, r ≤ q → u r - u 0 ≤ r * (u (q + 1) - u q) := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have h1 := ih (by omega)
        have h2 := mono (q - r) r (by omega)
        rw [show r + (q - r) = q by omega] at h2
        push_cast; linarith
    have B : ∀ k, q + k ≤ n → k * (u (q + 1) - u q) ≤ u (q + k) - u q := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := mono k q (by omega)
        rw [show q + (k + 1) = q + k + 1 by ring]
        push_cast; linarith
    have hA := A q le_rfl
    have hB := B (n - q) (by omega)
    rw [show q + (n - q) = n by omega, Nat.cast_sub hlt.le] at hB
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hnq : (0 : ℝ) ≤ (n : ℝ) - q := by
      have : (q : ℝ) ≤ n := by exact_mod_cast hq
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hA hnq, mul_le_mul_of_nonneg_left hB hq0]
  · simp

section words
variable (μ ν : LawT)

theorem wordT_pos (p q : ℕ) : 0 < wordT μ ν p q := formT_pos _ _

theorem wordT_split (p q p' q' : ℕ) :
    wordT μ ν (p + p') (q + q') = formT (two μ ν p q) (two μ ν p' q') := (formT_two μ ν p q p' q').symm

theorem wordT_odd (p q : ℕ) : wordT μ ν (2 * p + 1) (2 * q + 1) ^ 2 ≤
    wordT μ ν (2 * p + 2) (2 * q) * wordT μ ν (2 * p) (2 * q + 2) := by
  have h := formT_cs (two μ ν (p + 1) q) (two μ ν p (q + 1))
  rw [← wordT_split, ← wordT_split, ← wordT_split] at h
  convert h using 3 <;> ring

theorem wordT_even (p q : ℕ) : wordT μ ν (2 * p + 2) (2 * q + 2) ^ 2 ≤
    wordT μ ν (2 * p + 4) (2 * q) * wordT μ ν (2 * p) (2 * q + 4) := by
  have h := formT_cs (two μ ν (p + 2) q) (two μ ν p (q + 2))
  rw [← wordT_split, ← wordT_split, ← wordT_split] at h
  convert h using 3 <;> ring

/-- Logarithmic form of the bound for an even number `2n` of layers, `2q` of the second type. -/
theorem log_word_even {n q : ℕ} (hq : q ≤ n) :
    n * Real.log (wordT μ ν (2 * (n - q)) (2 * q)) ≤
      (n - q) * Real.log (wordT μ ν (2 * n) 0) + q * Real.log (wordT μ ν 0 (2 * n)) := by
  have h := below_chord (fun q => Real.log (wordT μ ν (2 * (n - q)) (2 * q))) n ?_ hq
  · simpa using h
  · intro r hr
    have h1 := wordT_even μ ν (n - (r + 2)) r
    have e1 : 2 * (n - (r + 2)) + 2 = 2 * (n - (r + 1)) := by omega
    have e2 : 2 * (n - (r + 2)) + 4 = 2 * (n - r) := by omega
    have e3 : 2 * r + 2 = 2 * (r + 1) := by ring
    have e4 : 2 * r + 4 = 2 * (r + 2) := by ring
    rw [e1, e2, e3, e4] at h1
    have h2 := Real.log_le_log (pow_pos (wordT_pos μ ν _ _) 2) h1
    rw [Real.log_pow, Real.log_mul (wordT_pos μ ν _ _).ne' (wordT_pos μ ν _ _).ne'] at h2
    exact_mod_cast h2

/-- **Logarithmic form of the bound** for an even number `p + q` of layers. -/
theorem log_word {p q : ℕ} (h : Even (p + q)) :
    ((p + q : ℕ) : ℝ) * Real.log (wordT μ ν p q) ≤
      p * Real.log (wordT μ ν (p + q) 0) + q * Real.log (wordT μ ν 0 (p + q)) := by
  rcases Nat.even_or_odd' p with ⟨r, rfl | rfl⟩
  · obtain ⟨s, rfl⟩ : ∃ s, q = 2 * s := by
      obtain ⟨k, hk⟩ := h; exact ⟨k - r, by omega⟩
    have h1 := log_word_even μ ν (n := r + s) (q := s) (by omega)
    rw [show r + s - s = r by omega, show 2 * (r + s) = 2 * r + 2 * s by ring] at h1
    push_cast at h1 ⊢
    linarith
  · obtain ⟨s, rfl⟩ : ∃ s, q = 2 * s + 1 := by
      obtain ⟨k, hk⟩ := h; exact ⟨k - r - 1, by omega⟩
    have h1 := log_word_even μ ν (n := r + s + 1) (q := s) (by omega)
    have h2 := log_word_even μ ν (n := r + s + 1) (q := s + 1) (by omega)
    rw [show 2 * (r + s + 1 - s) = 2 * r + 2 by omega,
      show 2 * (r + s + 1) = 2 * r + 1 + (2 * s + 1) by ring] at h1
    rw [show 2 * (r + s + 1 - (s + 1)) = 2 * r by omega, show 2 * (s + 1) = 2 * s + 2 by ring,
      show 2 * (r + s + 1) = 2 * r + 1 + (2 * s + 1) by ring] at h2
    have h3 := Real.log_le_log (pow_pos (wordT_pos μ ν _ _) 2) (wordT_odd μ ν r s)
    rw [Real.log_pow, Real.log_mul (wordT_pos μ ν _ _).ne' (wordT_pos μ ν _ _).ne'] at h3
    push_cast at h1 h2 h3 ⊢
    have hn : (0 : ℝ) ≤ (r : ℝ) + s + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 hn]

end words

/-- From the logarithmic form to the weighted geometric mean. -/
theorem rpow_of_log {F A B : ℝ} {p q : ℕ} (hF : 0 < F) (hA : 0 < A) (hB : 0 < B) (hpq : 0 < p + q)
    (h : ((p + q : ℕ) : ℝ) * Real.log F ≤ p * Real.log A + q * Real.log B) :
    F ≤ A ^ ((p : ℝ) / (p + q : ℕ)) * B ^ ((q : ℝ) / (p + q : ℕ)) := by
  have hN : (0 : ℝ) < ((p + q : ℕ) : ℝ) := by exact_mod_cast hpq
  rw [Real.rpow_def_of_pos hA, Real.rpow_def_of_pos hB, ← Real.exp_add, ← Real.log_le_iff_le_exp hF]
  have : Real.log A * (p / ((p + q : ℕ) : ℝ)) + Real.log B * (q / ((p + q : ℕ) : ℝ)) =
      (p * Real.log A + q * Real.log B) / ((p + q : ℕ) : ℝ) := by ring
  rw [this, le_div_iff₀ hN]; linarith

/-- The two weighted geometric means together are at most the sum. -/
theorem two_means {A B w v : ℝ} (hA : 0 < A) (hB : 0 < B) (hw : 0 ≤ w) (hv : 0 ≤ v) (h : w + v = 1) :
    A ^ w * B ^ v + A ^ v * B ^ w ≤ A + B := by
  have h1 := Real.geom_mean_le_arith_mean2_weighted hw hv hA.le hB.le h
  have h2 := Real.geom_mean_le_arith_mean2_weighted hv hw hA.le hB.le (by linarith)
  nlinarith

theorem two_means_strict {A B w v : ℝ} (hA : 0 < A) (hB : 0 < B) (hw : 0 < w) (hv : 0 < v)
    (h : w + v = 1) (hAB : A ≠ B) : A ^ w * B ^ v + A ^ v * B ^ w < A + B := by
  have h1 := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos hw hv hA.le hB.le h).2 hAB
  have h2 := Real.geom_mean_le_arith_mean2_weighted hv.le hw.le hA.le hB.le (by linarith)
  nlinarith

/-- Strict inequality for an even number of layers, if neighbouring words are separated by the form. -/
theorem word_strict_of (μ ν : LawT)
    (sep1 : ∀ r s, 2 * formT (two μ ν (r + 1) s) (two μ ν r (s + 1)) <
      formT (two μ ν (r + 1) s) (two μ ν (r + 1) s) + formT (two μ ν r (s + 1)) (two μ ν r (s + 1)))
    (sep2 : ∀ r s, 2 * formT (two μ ν (r + 2) s) (two μ ν r (s + 2)) <
      formT (two μ ν (r + 2) s) (two μ ν (r + 2) s) + formT (two μ ν r (s + 2)) (two μ ν r (s + 2)))
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (h : Even (p + q)) :
    wordT μ ν p q + wordT μ ν q p < wordT μ ν (p + q) 0 + wordT μ ν 0 (p + q) := by
  have hA := wordT_pos μ ν (p + q) 0
  have hB := wordT_pos μ ν 0 (p + q)
  have hN : (0 : ℝ) < ((p + q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p + q)
  have h1 := rpow_of_log (wordT_pos μ ν p q) hA hB (by omega) (log_word μ ν h)
  have h2 := rpow_of_log (wordT_pos μ ν q p) (p := q) (q := p)
    (wordT_pos μ ν (q + p) 0) (wordT_pos μ ν 0 (q + p)) (by omega)
    (log_word μ ν (by rwa [add_comm]))
  rw [add_comm q p] at h2
  have hw : (0 : ℝ) < (p : ℝ) / (p + q : ℕ) := div_pos (by exact_mod_cast hp) hN
  have hv : (0 : ℝ) < (q : ℝ) / (p + q : ℕ) := div_pos (by exact_mod_cast hq) hN
  have hwv : (p : ℝ) / (p + q : ℕ) + (q : ℝ) / (p + q : ℕ) = 1 := by
    rw [← add_div, ← Nat.cast_add]; exact div_self hN.ne'
  by_cases hAB : wordT μ ν (p + q) 0 = wordT μ ν 0 (p + q)
  · -- equal parallel conductances: strict Cauchy-Schwarz
    set A := wordT μ ν (p + q) 0 with hAdef
    have hle : ∀ r s, r + s = p + q → wordT μ ν r s ≤ A := by
      intro r s hrs
      have h3 := rpow_of_log (wordT_pos μ ν r s) (wordT_pos μ ν (r + s) 0) (wordT_pos μ ν 0 (r + s))
        (by omega) (log_word μ ν (by rwa [hrs]))
      rw [hrs] at h3
      rw [← hAB, ← hAdef, ← Real.rpow_add hA] at h3
      have e : (r : ℝ) / ((p + q : ℕ) : ℝ) + (s : ℝ) / ((p + q : ℕ) : ℝ) = 1 := by
        rw [← add_div, ← Nat.cast_add, hrs]; exact div_self hN.ne'
      rwa [e, Real.rpow_one] at h3
    have hlt : wordT μ ν p q < A := by
      rcases Nat.even_or_odd' p with ⟨r, hr | hr⟩
      · obtain ⟨s, hs⟩ : ∃ s, q = 2 * s := by
          obtain ⟨k, hk⟩ := h; exact ⟨k - r, by omega⟩
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        have h5 := sep2 r' s'
        rw [← wordT_split, ← wordT_split, ← wordT_split] at h5
        have h6 := hle (r' + 2 + (r' + 2)) (s' + s') (by omega)
        have h7 := hle (r' + r') (s' + 2 + (s' + 2)) (by omega)
        rw [show r' + 2 + r' = p by omega, show s' + (s' + 2) = q by omega] at h5
        linarith
      · obtain ⟨s, hs⟩ : ∃ s, q = 2 * s + 1 := by
          obtain ⟨k, hk⟩ := h; exact ⟨k - r - 1, by omega⟩
        have h5 := sep1 r s
        rw [← wordT_split, ← wordT_split, ← wordT_split] at h5
        have h6 := hle (r + 1 + (r + 1)) (s + s) (by omega)
        have h7 := hle (r + r) (s + 1 + (s + 1)) (by omega)
        rw [show r + 1 + r = p by omega, show s + (s + 1) = q by omega] at h5
        linarith
    have := hle q p (by ring)
    rw [← hAB]; linarith
  · have h3 := two_means_strict hA hB hw hv hwv hAB
    calc _ ≤ _ := add_le_add h1 h2
      _ < _ := h3

/-- **Strict inequality for fixed layers of two different types**, even number of layers. -/
theorem word_strict {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) {p q : ℕ} (hp : 0 < p)
    (hq : 0 < q) (h : Even (p + q)) :
    wordT (fixedT a ha) (fixedT b hb) p q + wordT (fixedT a ha) (fixedT b hb) q p <
      wordT (fixedT a ha) (fixedT b hb) (p + q) 0 + wordT (fixedT a ha) (fixedT b hb) 0 (p + q) := by
  have p1 : (0 : ℝ) < 1 + 2 * a := by linarith
  have p2 : (0 : ℝ) < 1 + 2 * b := by linarith
  refine word_strict_of _ _ (fun r s => formT_strict ?_) (fun r s => formT_strict ?_) hp hq h
  · intro hbig
    rw [big_two ha hb, big_two ha hb,
      ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at hbig
    have hr' : (0 : ℝ) < (1 + 2 * a) ^ r * (1 + 2 * b) ^ s := by positivity
    have : (1 + 2 * a) ^ r * (1 + 2 * b) ^ s * (1 + 2 * a) =
        (1 + 2 * a) ^ r * (1 + 2 * b) ^ s * (1 + 2 * b) := by
      rw [pow_succ, pow_succ] at hbig; linarith
    have := mul_left_cancel₀ hr'.ne' this
    exact hab (by linarith)
  · intro hbig
    rw [big_two ha hb, big_two ha hb,
      ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at hbig
    have hr' : (0 : ℝ) < (1 + 2 * a) ^ r * (1 + 2 * b) ^ s := by positivity
    have : (1 + 2 * a) ^ r * (1 + 2 * b) ^ s * (1 + 2 * a) ^ 2 =
        (1 + 2 * a) ^ r * (1 + 2 * b) ^ s * (1 + 2 * b) ^ 2 := by
      rw [pow_add, pow_add] at hbig; linarith
    have h4 := mul_left_cancel₀ hr'.ne' this
    have := (pow_left_inj₀ p1.le p2.le two_ne_zero).1 h4
    exact hab (by linarith)

/-! ### Three layers -/

/-- `E T` of three layers with two independent phases, squared and inverted. -/
theorem word_three {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    wordT (fixedT a ha) (fixedT b hb) 2 1 = 1 / Real.sqrt ((1 + b) * (b + (1 + 2 * a) ^ 2)) := by
  have h1 : wordT (fixedT a ha) (fixedT b hb) 2 1 =
      formT (two (fixedT a ha) (fixedT b hb) 2 0) (two (fixedT a ha) (fixedT b hb) 0 1) :=
    (formT_two (fixedT a ha) (fixedT b hb) 2 0 0 1).symm
  rw [h1]
  have e1 : (two (fixedT a ha) (fixedT b hb) 2 0).1 =
      push (Measure.dirac a) (push (Measure.dirac a) (Measure.dirac 0)) := rfl
  have e2 : (two (fixedT a ha) (fixedT b hb) 0 1).1 = push (Measure.dirac b) (Measure.dirac 0) := rfl
  have single : ∀ {c : ℝ}, 0 ≤ c → push (Measure.dirac c) (Measure.dirac 0) = Measure.dirac c := by
    intro c hc
    have i1 := (law_push (law_dirac hc) (law_dirac le_rfl)).prob
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
    rw [integral_push (law_dirac hc) (law_dirac le_rfl) F.continuous (C := ‖F‖)
      fun x => by simpa using F.norm_coe_le_norm x]
    simp [mean1, step]
  rw [formT, e1, e2, single ha, single hb, form,
    integral_push (law_dirac ha) (law_dirac ha) (C := 1)
      (continuous_integral_param (f := fun x y => ker x y) continuous_ker (C := 1) abs_ker_le)
      fun x => abs_integral_le_of_prob _ fun y => abs_ker_le x y]
  simp only [integral_dirac]
  rw [mean1_ker ha ha hb]
  congr 2; ring

theorem word_all {a : ℝ} (ha : 0 ≤ a) :
    wordT (fixedT a ha) (fixedT a ha) 2 1 = 1 / Real.sqrt ((1 + a) ^ 2 * (1 + 4 * a)) := by
  rw [word_three ha ha]; congr 2; ring

end GMR
