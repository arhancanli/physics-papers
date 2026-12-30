import GMR.Defs

/-!
# The stack: conservation of the current, modulus of the composition, mirror symmetric layers
-/

open MeasureTheory ComplexConjugate

noncomputable section

namespace GMR

namespace Scatterer

/-- The relations between the entries of a unitary scattering matrix. -/
theorem Unitary.rel {S : Scatterer} (h : S.Unitary) :
    conj S.r * S.r + conj S.t * S.t = 1 ∧ conj S.t' * S.t' + conj S.r' * S.r' = 1 ∧
      conj S.r * S.t' + conj S.t * S.r' = 0 ∧ conj S.t' * S.r + conj S.r' * S.t = 0 := by
  have h1 := Matrix.mem_unitaryGroup_iff'.1 h
  have e := fun i j => congrFun (congrFun h1 i) j
  have e00 := e 0 0
  have e11 := e 1 1
  have e01 := e 0 1
  have e10 := e 1 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] at e00 e11 e01 e10
  exact ⟨e00, e11, e01, e10⟩

theorem Unitary.rel' {S : Scatterer} (h : S.Unitary) :
    S.r * conj S.r + S.t' * conj S.t' = 1 ∧ S.t * conj S.t + S.r' * conj S.r' = 1 := by
  have h1 := Matrix.mem_unitaryGroup_iff.1 h
  have e := fun i j => congrFun (congrFun h1 i) j
  have e00 := e 0 0
  have e11 := e 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] at e00 e11
  exact ⟨e00, e11⟩

theorem Unitary.normSq_left {S : Scatterer} (h : S.Unitary) : ‖S.r‖ ^ 2 + ‖S.t‖ ^ 2 = 1 := by
  have := h.rel.1
  rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self] at this
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  exact_mod_cast this

theorem Unitary.normSq_right {S : Scatterer} (h : S.Unitary) : ‖S.t‖ ^ 2 + ‖S.r'‖ ^ 2 = 1 := by
  have := h.rel'.2
  rw [Complex.mul_conj, Complex.mul_conj] at this
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  exact_mod_cast this

theorem Unitary.norm_r_lt {S : Scatterer} (h : S.Unitary) (ht : S.t ≠ 0) : ‖S.r‖ < 1 := by
  have h1 := h.normSq_left
  have h2 : 0 < ‖S.t‖ ^ 2 := by positivity
  nlinarith [norm_nonneg S.r]

theorem Unitary.transmission_eq {S : Scatterer} (h : S.Unitary) :
    S.transmission = 1 - ‖S.r‖ ^ 2 := by
  have := h.normSq_left; unfold transmission; linarith

/-- A mirror symmetric layer is, up to one phase `c`, a layer with a positive reflection
amplitude. -/
theorem mirror_gauge {S : Scatterer} (h : S.Unitary) (m : S.Mirror) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ S.r = c * (‖S.r‖ : ℝ) ∧ S.r ^ 2 - S.t ^ 2 = c ^ 2 := by
  obtain ⟨h1, -, h3, -⟩ := h.rel
  rw [m.1, m.2] at h3
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (S.r ^ 2 - S.t ^ 2) (n := 2) (by norm_num)
  have hr : S.r = c ^ 2 * conj S.r := by
    rw [hc]; linear_combination (-S.r) * h1 + S.t * h3
  have hcc : conj c ^ 2 * c ^ 2 = 1 := by
    have : conj c ^ 2 = conj S.r ^ 2 - conj S.t ^ 2 := by
      rw [← map_pow, hc]; simp
    rw [this, hc]
    linear_combination (conj S.r * S.r + conj S.t * S.t + 1) * h1 -
      (conj S.r * S.t + conj S.t * S.r) * h3
  have hn : ‖c‖ = 1 := by
    have : ‖conj c ^ 2 * c ^ 2‖ = 1 := by rw [hcc]; simp
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_conj] at this
    have h4 : ‖c‖ ^ 4 = 1 := by rw [← this]; ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) (by norm_num)).1 h4
  have hc1 : c * conj c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  -- `r conj c` is real
  have hreal : conj (S.r * conj c) = S.r * conj c := by
    rw [map_mul, Complex.conj_conj]
    calc conj S.r * c = conj S.r * c * (c * conj c) := by rw [hc1, mul_one]
      _ = (c ^ 2 * conj S.r) * conj c := by ring
      _ = S.r * conj c := by rw [← hr]
  obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.1 hreal
  have hrx : S.r = c * x := by
    rw [← hx]; linear_combination (-S.r) * hc1
  have hnx : ‖S.r‖ = |x| := by rw [hrx, norm_mul, hn, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rcases le_total 0 x with h0 | h0
  · exact ⟨c, hn, by rw [hnx, abs_of_nonneg h0]; exact hrx, hc.symm⟩
  · refine ⟨-c, by rw [norm_neg, hn], ?_, by rw [neg_sq]; exact hc.symm⟩
    rw [hnx, abs_of_nonpos h0, hrx]; push_cast; ring

end Scatterer

/-- `|v + ρ u|² - |u + ρ v|² = (1 - ρ²)(|v|² - |u|²)` for real `ρ`. -/
theorem normSq_boost (ρ : ℝ) (u v : ℂ) :
    ‖v + ρ * u‖ ^ 2 - ‖u + ρ * v‖ ^ 2 = (1 - ρ ^ 2) * (‖v‖ ^ 2 - ‖u‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem norm_boost_lt {ρ : ℝ} (h0 : |ρ| < 1) {u v : ℂ} (h : ‖u‖ < ‖v‖) :
    ‖u + ρ * v‖ < ‖v + ρ * u‖ := by
  have h1 := normSq_boost ρ u v
  have h2 : 0 < 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have h3 : 0 < ‖v‖ ^ 2 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u, norm_nonneg v]
  have h4 := mul_pos h2 h3
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

/-- Numerator and denominator of the reflection amplitude of a stack of layers with the positive
reflection amplitudes `ρ 0, ρ 1, …`, as polynomials in the phase factor `ω` of a round trip. -/
def vec (ρ : ℕ → ℝ) (ω : ℂ) : ℕ → ℂ × ℂ
  | 0 => (ρ 0, 1)
  | n + 1 => (ω * (vec ρ ω n).1 + ρ (n + 1) * (vec ρ ω n).2,
      (vec ρ ω n).2 + ρ (n + 1) * (ω * (vec ρ ω n).1))

theorem vec_lt {ρ : ℕ → ℝ} (hρ : ∀ j, |ρ j| < 1) {ω : ℂ} (hω : ‖ω‖ ≤ 1) (n : ℕ) :
    ‖(vec ρ ω n).1‖ < ‖(vec ρ ω n).2‖ := by
  induction n with
  | zero => simpa [vec] using hρ 0
  | succ n ih =>
    refine norm_boost_lt (hρ (n + 1)) (lt_of_le_of_lt ?_ ih)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hω

theorem vec_ne_zero {ρ : ℕ → ℝ} (hρ : ∀ j, |ρ j| < 1) {ω : ℂ} (hω : ‖ω‖ ≤ 1) (n : ℕ) :
    (vec ρ ω n).2 ≠ 0 :=
  norm_pos_iff.1 (lt_of_le_of_lt (norm_nonneg _) (vec_lt hρ hω n))

/-- Reflection and transmission of a stack of mirror symmetric layers with equal spacers. -/
theorem stack_mirror {S : ℕ → Scatterer} (hm : ∀ j, (S j).Mirror)
    {c : ℕ → ℂ} {κ : ℂ} (hc : ∀ j, (S j).r = c j * (‖(S j).r‖ : ℝ))
    (hc2 : ∀ j, (S j).r ^ 2 - (S j).t ^ 2 = c j ^ 2) (hκ : ∀ j, c j * c (j + 1) = κ)
    (hlt : ∀ j, ‖(S j).r‖ < 1) {u ω : ℂ} (hu : ‖ω‖ ≤ 1) (hω : ω = -(u ^ 2 * κ)) (n : ℕ) :
    (stack S (fun _ => u) n).r' * (vec (fun j => ‖(S j).r‖) ω n).2 =
        c n * (vec (fun j => ‖(S j).r‖) ω n).1 ∧
      (stack S (fun _ => u) n).t * (vec (fun j => ‖(S j).r‖) ω n).2 =
        (∏ j ∈ Finset.range (n + 1), (S j).t) * u ^ n := by
  have hρ : ∀ j, |‖(S j).r‖| < 1 := fun j => by rw [abs_of_nonneg (norm_nonneg _)]; exact hlt j
  induction n with
  | zero =>
    refine ⟨?_, by simp [stack, vec]⟩
    simp only [stack, vec, mul_one]; rw [(hm 0).1]; exact hc 0
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hB := vec_ne_zero hρ hu n
    have hB' := vec_ne_zero hρ hu (n + 1)
    set A := (vec (fun j => ‖(S j).r‖) ω n).1 with hA
    set B := (vec (fun j => ‖(S j).r‖) ω n).2 with hBdef
    set ρ : ℂ := ((‖(S (n + 1)).r‖ : ℝ) : ℂ) with hρdef
    have e2 : (vec (fun j => ‖(S j).r‖) ω (n + 1)).2 = B + ρ * (ω * A) := rfl
    have e1 : (vec (fun j => ‖(S j).r‖) ω (n + 1)).1 = ω * A + ρ * B := rfl
    rw [e2] at hB' ⊢
    rw [e1]
    have hr := hc (n + 1)
    have hr2 := hc2 (n + 1)
    have hk := hκ n
    rw [← hρdef] at hr
    -- the denominator of the composition
    have hD : (1 - u ^ 2 * (stack S (fun _ => u) n).r' * (S (n + 1)).r) * B = B + ρ * (ω * A) := by
      rw [hω, ← hk]
      linear_combination (-u ^ 2 * (S (n + 1)).r) * ih1 - u ^ 2 * c n * A * hr
    have hD0 : 1 - u ^ 2 * (stack S (fun _ => u) n).r' * (S (n + 1)).r ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hD; exact hB' hD.symm
    constructor
    · show (comp (stack S (fun _ => u) n) u (S (n + 1))).r' * _ = _
      simp only [comp]
      rw [(hm (n + 1)).1, (hm (n + 1)).2]
      have ht : (S (n + 1)).t ^ 2 = c (n + 1) ^ 2 * (ρ ^ 2 - 1) := by
        rw [hr] at hr2; linear_combination -hr2
      have hω' : ω = -(u ^ 2 * (c n * c (n + 1))) := by rw [hk]; exact hω
      generalize 1 - u ^ 2 * (stack S (fun _ => u) n).r' * (S (n + 1)).r = Dn at hD hD0
      rw [← hD]
      have e3 : ((S (n + 1)).r + (S (n + 1)).t * u ^ 2 * (stack S (fun _ => u) n).r' * (S (n + 1)).t / Dn) *
          (Dn * B) = (S (n + 1)).r * (Dn * B) +
            (S (n + 1)).t ^ 2 * u ^ 2 * ((stack S (fun _ => u) n).r' * B) := by
        field_simp
      rw [e3, ih1, hD]
      linear_combination (B + ρ * (ω * A)) * hr + (u ^ 2 * c n * A) * ht +
        (c (n + 1) * (ρ ^ 2 - 1) * A) * hω'
    · show (comp (stack S (fun _ => u) n) u (S (n + 1))).t * _ = _
      simp only [comp]
      rw [← hD, Finset.prod_range_succ]
      field_simp
      linear_combination (S (n + 1)).t * u * ih2

/-- Transmission of a stack of mirror symmetric layers with equal spacers. -/
theorem stackT_mirror {S : ℕ → Scatterer} (hU : ∀ j, (S j).Unitary) (hm : ∀ j, (S j).Mirror)
    {c : ℕ → ℂ} {κ : ℂ} (hc : ∀ j, (S j).r = c j * (‖(S j).r‖ : ℝ))
    (hc2 : ∀ j, (S j).r ^ 2 - (S j).t ^ 2 = c j ^ 2) (hκ : ∀ j, c j * c (j + 1) = κ)
    (hκ1 : ‖κ‖ = 1) (ht : ∀ j, (S j).t ≠ 0) {u : ℂ} (hu : ‖u‖ = 1) (n : ℕ) :
    stackT S (fun _ => u) (n + 1) = (∏ j ∈ Finset.range (n + 1), (1 - ‖(S j).r‖ ^ 2)) /
      ‖(vec (fun j => ‖(S j).r‖) (-(u ^ 2 * κ)) n).2‖ ^ 2 := by
  have hlt : ∀ j, ‖(S j).r‖ < 1 := fun j => (hU j).norm_r_lt (ht j)
  have hρ : ∀ j, |‖(S j).r‖| < 1 := fun j => by rw [abs_of_nonneg (norm_nonneg _)]; exact hlt j
  have h1 : ‖-(u ^ 2 * κ)‖ ≤ 1 := by rw [norm_neg, norm_mul, norm_pow, hu, hκ1]; norm_num
  have h2 := (stack_mirror hm hc hc2 hκ hlt h1 rfl n).2
  have hB := vec_ne_zero hρ h1 n
  have hB' : 0 < ‖(vec (fun j => ‖(S j).r‖) (-(u ^ 2 * κ)) n).2‖ := norm_pos_iff.2 hB
  have h3 := congrArg (fun z : ℂ => ‖z‖ ^ 2) h2
  simp only [norm_mul, norm_pow, hu, one_pow, mul_one, norm_prod, mul_pow] at h3
  rw [stackT, Nat.add_sub_cancel, Scatterer.transmission, eq_div_iff (by positivity), h3,
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  have := (hU j).normSq_left; linarith

end GMR
