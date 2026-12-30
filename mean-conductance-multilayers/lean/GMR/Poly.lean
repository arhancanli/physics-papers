import GMR.Stack
import GMR.Circle

/-!
# The alternating stack: closed form of the denominator and mean of the transmission

`p + ζ q` with two polynomials `p = pp a b n`, `q = qq a b n` in the phase factor `ω` is the
denominator of the transmission amplitude of the stack `a, b, a, …`.  On the unit circle the
transmission is the real part of a rational function whose only poles in the closed disc are
`ω = 1` and `ω = -1`.
-/

open MeasureTheory ComplexConjugate Polynomial

noncomputable section

namespace GMR

/-- The alternating sequence `a, b, a, b, …`. -/
def alt {α : Type*} (a b : α) : ℕ → α := fun j => if Even j then a else b

theorem alt_even {α : Type*} (a b : α) (n : ℕ) : alt a b (2 * n) = a := by simp [alt]

theorem alt_odd {α : Type*} (a b : α) (n : ℕ) : alt a b (2 * n + 1) = b := by simp [alt]

def ex (a b : ℝ) (ω : ℂ) : ℂ := (ω ^ 2 + 2 * a * b * ω + 1) / 2
def ey (ω : ℂ) : ℂ := (1 - ω ^ 2) / 2
def eE (a b : ℝ) (ω : ℂ) : ℂ := ey ω ^ 2 + ω * (a + b * ω) * (b + a * ω)

/-- The polynomials `p` and `q`: `D^n = p + q (D - x)` for the transfer matrix `D` of one period. -/
def pq (a b : ℝ) : ℕ → ℂ[X] × ℂ[X]
  | 0 => (1, 0)
  | n + 1 =>
    (C (1 / 2) * (X ^ 2 + 2 * C (a : ℂ) * C (b : ℂ) * X + 1) * (pq a b n).1 +
        ((C (1 / 2) * (1 - X ^ 2)) ^ 2 + X * (C (a : ℂ) + C (b : ℂ) * X) * (C (b : ℂ) + C (a : ℂ) * X)) *
          (pq a b n).2,
      (pq a b n).1 + C (1 / 2) * (X ^ 2 + 2 * C (a : ℂ) * C (b : ℂ) * X + 1) * (pq a b n).2)

def pp (a b : ℝ) (n : ℕ) (ω : ℂ) : ℂ := (pq a b n).1.eval ω
def qq (a b : ℝ) (n : ℕ) (ω : ℂ) : ℂ := (pq a b n).2.eval ω

section
variable (a b : ℝ) (n : ℕ) (ω : ℂ)

@[simp] theorem pp_zero : pp a b 0 ω = 1 := by simp [pp, pq]
@[simp] theorem qq_zero : qq a b 0 ω = 0 := by simp [qq, pq]

theorem pp_succ : pp a b (n + 1) ω = ex a b ω * pp a b n ω + eE a b ω * qq a b n ω := by
  simp only [pp, qq, pq, ex, eE, ey]; simp; ring

theorem qq_succ : qq a b (n + 1) ω = pp a b n ω + ex a b ω * qq a b n ω := by
  simp only [pp, qq, pq, ex, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_ofNat]; ring

theorem pell : pp a b n ω ^ 2 - eE a b ω * qq a b n ω ^ 2 =
    (((1 - a ^ 2) * (1 - b ^ 2)) ^ n : ℝ) * ω ^ (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ex a b ω ^ 2 - eE a b ω = ((1 - a ^ 2) * (1 - b ^ 2) : ℝ) * ω ^ 2 := by
      simp only [ex, eE, ey]; push_cast; ring
    rw [pp_succ, qq_succ]
    calc _ = (ex a b ω ^ 2 - eE a b ω) * (pp a b n ω ^ 2 - eE a b ω * qq a b n ω ^ 2) := by ring
      _ = _ := by rw [h, ih]; push_cast; ring

/-- Denominator and numerator for an odd number `2n + 1` of layers. -/
theorem vec_two_mul : vec (alt a b) ω (2 * n) =
    (a * pp a b n ω + (-ey ω * a + b * ω + a) * qq a b n ω,
      pp a b n ω + (ey ω + a * ω * (a * ω + b)) * qq a b n ω) := by
  induction n with
  | zero => simp [vec, alt]
  | succ n ih =>
    have e1 : alt a b (2 * n + 1) = b := alt_odd a b n
    have e2 : alt a b (2 * n + 1 + 1) = a := by rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring]; exact alt_even a b _
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    simp only [vec, ih, e1, e2, pp_succ, qq_succ, ex, eE, ey]
    ext <;> simp only <;> ring

/-- Denominator and numerator for an even number `2n + 2` of layers. -/
theorem vec_two_mul_add_one : vec (alt a b) ω (2 * n + 1) =
    ((a * ω + b) * qq a b (n + 1) ω, pp a b (n + 1) ω + ey ω * qq a b (n + 1) ω) := by
  have e1 : alt a b (2 * n + 1) = b := alt_odd a b n
  simp only [vec, vec_two_mul, e1, pp_succ, qq_succ, ex, eE, ey]
  ext <;> simp only <;> ring

end

/-- Reflection of the polynomials in the unit circle. -/
theorem pq_conj (a b : ℝ) {ω : ℂ} (hw : ω * conj ω = 1) (n : ℕ) :
    conj (pp a b n ω) = conj ω ^ (2 * n) * pp a b n ω ∧
      conj (qq a b n ω) = conj ω ^ (2 * n) * ω ^ 2 * qq a b n ω := by
  have hw2 : ω ^ 2 * conj ω ^ 2 = 1 := by rw [← mul_pow, hw, one_pow]
  have hx : conj (ex a b ω) = conj ω ^ 2 * ex a b ω := by
    simp only [ex, map_div₀, map_add, map_mul, map_pow, map_one, map_ofNat, Complex.conj_ofReal]
    linear_combination (-(1 : ℂ) / 2) * hw2 - (a * b * conj ω) * hw
  have hE : conj (eE a b ω) = conj ω ^ 4 * eE a b ω := by
    have h : ∀ z : ℂ, eE a b z = ex a b z ^ 2 - (1 - a ^ 2) * (1 - b ^ 2) * z ^ 2 := by
      intro z; simp only [ex, eE, ey]; ring
    rw [h ω, map_sub, map_pow, hx]
    simp only [map_mul, map_sub, map_pow, map_one, Complex.conj_ofReal]
    linear_combination (conj ω ^ 2 * (1 - a ^ 2) * (1 - b ^ 2)) * hw2
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [pp_succ, qq_succ]
    simp only [map_add, map_mul, h1, h2, hx, hE]
    constructor
    · linear_combination (conj ω ^ (2 * n + 2) * eE a b ω * qq a b n ω) * hw2
    · linear_combination (-(conj ω ^ (2 * n) * pp a b n ω)) * hw2

theorem eE_conj (a b : ℝ) {ω : ℂ} (hw : ω * conj ω = 1) :
    conj (eE a b ω) = conj ω ^ 4 * eE a b ω := by
  have hw2 : ω ^ 2 * conj ω ^ 2 = 1 := by rw [← mul_pow, hw, one_pow]
  have hx : conj (ex a b ω) = conj ω ^ 2 * ex a b ω := by
    simp only [ex, map_div₀, map_add, map_mul, map_pow, map_one, map_ofNat, Complex.conj_ofReal]
    linear_combination (-(1 : ℂ) / 2) * hw2 - (a * b * conj ω) * hw
  have h : ∀ z : ℂ, eE a b z = ex a b z ^ 2 - (1 - a ^ 2) * (1 - b ^ 2) * z ^ 2 := by
    intro z; simp only [ex, eE, ey]; ring
  rw [h ω, map_sub, map_pow, hx]
  simp only [map_mul, map_sub, map_pow, map_one, Complex.conj_ofReal]
  linear_combination (conj ω ^ 2 * (1 - a ^ 2) * (1 - b ^ 2)) * hw2

/-- **The transmission as a real part.**  On the unit circle, away from `ω² = 1`. -/
theorem re_identity (a b κ : ℝ) (n : ℕ) {ω ζ : ℂ} (hω : ‖ω‖ = 1) (h2 : ω ^ 2 ≠ 1)
    (hζ : ζ - ω ^ 2 * conj ζ = 2 * ey ω * κ) (hB : pp a b n ω + ζ * qq a b n ω ≠ 0) :
    κ * ((1 - a ^ 2) * (1 - b ^ 2)) ^ n / ‖pp a b n ω + ζ * qq a b n ω‖ ^ 2 =
      1 + (2 * ((ζ - ey ω) * pp a b n ω + (eE a b ω - ey ω * ζ) * qq a b n ω) /
        ((1 - ω ^ 2) * (pp a b n ω + ζ * qq a b n ω))).re := by
  have hw : ω * conj ω = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω]; simp
  have hw2 : ω ^ 2 * conj ω ^ 2 = 1 := by rw [← mul_pow, hw, one_pow]
  obtain ⟨hp, hq⟩ := pq_conj a b hw n
  have hE := eE_conj a b hw
  have hs : conj ω ^ (2 * n) * ω ^ (2 * n) = 1 := by rw [← mul_pow, mul_comm, hw, one_pow]
  have hdet := pell a b n ω
  set p := pp a b n ω
  set q := qq a b n ω
  set E := eE a b ω
  set D0 : ℂ := ((((1 - a ^ 2) * (1 - b ^ 2)) ^ n : ℝ) : ℂ) with hD0
  have hy : (1 - ω ^ 2 : ℂ) = 2 * ey ω := by simp only [ey]; ring
  have hy0 : ey ω ≠ 0 := by
    intro e; rw [e, mul_zero] at hy; exact h2 (by linear_combination -hy)
  have hcy : conj (ey ω) = -(conj ω ^ 2 * ey ω) := by
    simp only [ey, map_div₀, map_sub, map_pow, map_one, map_ofNat]
    linear_combination (-(1 : ℂ) / 2) * hw2
  have hcy0 : conj (ey ω) ≠ 0 := (_root_.map_ne_zero (starRingEnd ℂ)).2 hy0
  have hcB : conj (p + ζ * q) ≠ 0 := (_root_.map_ne_zero (starRingEnd ℂ)).2 hB
  set G : ℂ := (ζ * p + E * q) / (ey ω * (p + ζ * q)) with hG
  have hG1 : 1 + 2 * ((ζ - ey ω) * p + (E - ey ω * ζ) * q) / ((1 - ω ^ 2) * (p + ζ * q)) = G := by
    rw [hy, hG]; field_simp; ring
  have hsum : G + conj G = 2 * κ * D0 / ((p + ζ * q) * conj (p + ζ * q)) := by
    rw [hG, map_div₀, map_mul]
    rw [div_add_div _ _ (mul_ne_zero hy0 hB) (mul_ne_zero hcy0 hcB),
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hy0 hB) (mul_ne_zero hcy0 hcB)) (mul_ne_zero hB hcB)]
    have key : (ζ * p + E * q) * (conj (ey ω) * conj (p + ζ * q)) +
        (ey ω * (p + ζ * q)) * conj (ζ * p + E * q) = 2 * κ * D0 * (ey ω * conj (ey ω)) := by
      simp only [map_add, map_mul, hp, hq, hE, hcy]
      linear_combination (-(conj ω ^ 2 * conj ω ^ (2 * n) * ey ω * (ζ - ω ^ 2 * conj ζ))) * hdet -
        (conj ω ^ 2 * conj ω ^ (2 * n) * ey ω * D0 * ω ^ (2 * n)) * hζ -
        (2 * conj ω ^ 2 * ey ω ^ 2 * D0 * κ) * hs +
        (ey ω * (p + ζ * q) * conj ω ^ (2 * n) * (conj ω ^ 2 * E * q - conj ζ * p)) * hw2
    linear_combination ((p + ζ * q) * conj (p + ζ * q)) * key
  have hre : 2 * G.re = 2 * (κ * ((1 - a ^ 2) * (1 - b ^ 2)) ^ n / ‖p + ζ * q‖ ^ 2) := by
    rw [Complex.add_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, hD0] at hsum
    have : ((2 * G.re : ℝ) : ℂ) =
        ((2 * (κ * ((1 - a ^ 2) * (1 - b ^ 2)) ^ n / ‖p + ζ * q‖ ^ 2) : ℝ) : ℂ) := by
      rw [hsum]; push_cast; ring
    exact_mod_cast this
  have h3 : G.re = 1 + (2 * ((ζ - ey ω) * p + (E - ey ω * ζ) * q) /
      ((1 - ω ^ 2) * (p + ζ * q))).re := by rw [← hG1]; simp
  rw [← h3]; linarith

/-- The recursion of `p` and `q` at `ω = ±1` is the addition theorem of `cosh` and `sinh`. -/
theorem hyp_rec {P Q : ℕ → ℂ} {x e : ℂ} {s c : ℝ} (hc : c ≠ 0)
    (hx : x = (Real.cosh s / c : ℝ)) (he : e = (Real.sinh s / c : ℝ))
    (h0 : P 0 = 1) (h0' : Q 0 = 0) (hP : ∀ n, P (n + 1) = x * P n + e ^ 2 * Q n)
    (hQ : ∀ n, Q (n + 1) = P n + x * Q n) (n : ℕ) :
    P n = (Real.cosh (n * s) / c ^ n : ℝ) ∧ e * Q n = (Real.sinh (n * s) / c ^ n : ℝ) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  induction n with
  | zero => simp [h0, h0']
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : ((n + 1 : ℕ) : ℝ) * s = n * s + s := by push_cast; ring
    constructor
    · rw [hP, show e ^ 2 * Q n = e * (e * Q n) by ring, h1, h2, hx, he, e1, Real.cosh_add]
      push_cast; field_simp; ring
    · rw [hQ, show e * (P n + x * Q n) = e * P n + x * (e * Q n) by ring, h1, h2, hx, he, e1,
        Real.sinh_add]
      push_cast; field_simp; ring

section closed
variable (α β : ℝ) (n : ℕ)

theorem tanh_facts : Real.cosh α * Real.cosh β ≠ 0 ∧
    1 + Real.tanh α * Real.tanh β = Real.cosh (α + β) / (Real.cosh α * Real.cosh β) ∧
    Real.tanh α + Real.tanh β = Real.sinh (α + β) / (Real.cosh α * Real.cosh β) := by
  have h1 := (Real.cosh_pos α).ne'
  have h2 := (Real.cosh_pos β).ne'
  refine ⟨mul_ne_zero h1 h2, ?_, ?_⟩
  · rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.cosh_add]; field_simp
  · rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_add]; field_simp

/-- Values at `ω = 1`. -/
theorem pq_at_one : pp (Real.tanh α) (Real.tanh β) n 1 =
      (Real.cosh (n * (α + β)) / (Real.cosh α * Real.cosh β) ^ n : ℝ) ∧
    ((Real.tanh α : ℂ) + Real.tanh β) * qq (Real.tanh α) (Real.tanh β) n 1 =
      (Real.sinh (n * (α + β)) / (Real.cosh α * Real.cosh β) ^ n : ℝ) := by
  obtain ⟨hc, hx, he⟩ := tanh_facts α β
  refine hyp_rec (P := fun n => pp _ _ n 1) (Q := fun n => qq _ _ n 1)
    (x := ex (Real.tanh α) (Real.tanh β) 1) hc ?_ ?_ (by simp) (by simp) ?_ ?_ n
  · rw [← hx]; simp only [ex]; push_cast; ring
  · rw [← he]; push_cast; ring
  · intro n; rw [pp_succ]; congr 2; simp only [eE, ey]; ring
  · intro n; rw [qq_succ]

/-- Values at `ω = -1`. -/
theorem pq_at_neg_one : pp (Real.tanh α) (Real.tanh β) n (-1) =
      (Real.cosh (n * (α - β)) / (Real.cosh α * Real.cosh β) ^ n : ℝ) ∧
    ((Real.tanh α : ℂ) - Real.tanh β) * qq (Real.tanh α) (Real.tanh β) n (-1) =
      (Real.sinh (n * (α - β)) / (Real.cosh α * Real.cosh β) ^ n : ℝ) := by
  obtain ⟨hc, hx, he⟩ := tanh_facts α (-β)
  rw [Real.cosh_neg, Real.tanh_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at *
  refine hyp_rec (P := fun n => pp _ _ n (-1)) (Q := fun n => qq _ _ n (-1))
    (x := ex (Real.tanh α) (Real.tanh β) (-1)) hc ?_ ?_ (by simp) (by simp) ?_ ?_ n
  · rw [← hx]; simp only [ex]; push_cast; ring
  · rw [← he]; push_cast; ring
  · intro n; rw [pp_succ]; congr 2; simp only [eE, ey]; ring
  · intro n; rw [qq_succ]

end closed

theorem abs_tanh_lt (x : ℝ) : |Real.tanh x| < 1 := Real.abs_tanh_lt_one x

theorem alt_abs_lt {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) (j : ℕ) : |alt a b j| < 1 := by
  unfold alt; split_ifs <;> assumption

/-- Mean for an odd number `2n + 1` of layers `a, b, …, a` with positive reflection amplitudes. -/
theorem mean_odd (α β : ℝ) (n : ℕ) :
    Real.circleAverage (fun ω => (1 - Real.tanh α ^ 2) *
        ((1 - Real.tanh α ^ 2) * (1 - Real.tanh β ^ 2)) ^ n /
          ‖(vec (alt (Real.tanh α) (Real.tanh β)) ω (2 * n)).2‖ ^ 2) 0 1 =
      1 - ((Real.tanh α + Real.tanh β) * Real.tanh ((n + 1) * α + n * β) +
        (Real.tanh α - Real.tanh β) * Real.tanh ((n + 1) * α - n * β)) / 2 := by
  set a := Real.tanh α with ha
  set b := Real.tanh β with hb
  let y : ℂ[X] := C (1 / 2) * (1 - X ^ 2)
  let E : ℂ[X] := y ^ 2 + X * (C (a : ℂ) + C (b : ℂ) * X) * (C (b : ℂ) + C (a : ℂ) * X)
  let z : ℂ[X] := y + C (a : ℂ) * X * (C (a : ℂ) * X + C (b : ℂ))
  let B : ℂ[X] := (pq a b n).1 + z * (pq a b n).2
  let R : ℂ[X] := (z - y) * (pq a b n).1 + (E - y * z) * (pq a b n).2
  have ey' : ∀ ω, y.eval ω = ey ω := fun ω => by simp [y, ey]; ring
  have ez' : ∀ ω, z.eval ω = ey ω + a * ω * (a * ω + b) := fun ω => by
    simp only [z, eval_add, eval_mul, eval_C, eval_X, ey']
  have eE' : ∀ ω, E.eval ω = eE a b ω := fun ω => by
    simp only [E, eval_add, eval_mul, eval_pow, eval_C, eval_X, ey', eE]
  have eB : ∀ ω, B.eval ω = pp a b n ω + (ey ω + a * ω * (a * ω + b)) * qq a b n ω := fun ω => by
    simp only [B, eval_add, eval_mul, ez', pp, qq]
  have eR : ∀ ω, R.eval ω = (ey ω + a * ω * (a * ω + b) - ey ω) * pp a b n ω +
      (eE a b ω - ey ω * (ey ω + a * ω * (a * ω + b))) * qq a b n ω := fun ω => by
    simp only [R, eval_add, eval_sub, eval_mul, ez', ey', eE', pp, qq]
  have hv : ∀ ω, (vec (alt a b) ω (2 * n)).2 = B.eval ω := fun ω => by rw [vec_two_mul, eB]
  have hB0 : ∀ ω : ℂ, ‖ω‖ ≤ 1 → B.eval ω ≠ 0 := fun ω hω => by
    rw [← hv]; exact vec_ne_zero (alt_abs_lt (abs_tanh_lt α) (abs_tanh_lt β)) hω _
  have hcα := (Real.cosh_pos α).ne'
  have hcβ := (Real.cosh_pos β).ne'
  have hC : (Real.cosh α * Real.cosh β) ^ n ≠ 0 := by positivity
  have hta : a = Real.sinh α / Real.cosh α := Real.tanh_eq_sinh_div_cosh α
  refine mean_of_poly (R := R) (k₁ := (a + b) * Real.tanh ((n + 1) * α + n * β))
    (k₂ := (a - b) * Real.tanh ((n + 1) * α - n * β)) hB0 ?_ ?_ ?_ ?_ |>.trans (by ring)
  · obtain ⟨h1, h2⟩ := pq_at_one α β n
    rw [← ha, ← hb] at h1 h2
    have hne := (Real.cosh_pos ((n + 1) * α + n * β)).ne'
    have e1 : Real.cosh ((n + 1) * α + n * β) = Real.cosh α * Real.cosh (n * (α + β)) +
        Real.sinh α * Real.sinh (n * (α + β)) := by rw [← Real.cosh_add]; congr 1; ring
    have e2 : Real.sinh ((n + 1) * α + n * β) = Real.sinh α * Real.cosh (n * (α + β)) +
        Real.cosh α * Real.sinh (n * (α + β)) := by rw [← Real.sinh_add]; congr 1; ring
    have r1 : R.eval 1 = (a + b) * (a * pp a b n 1 + (a + b) * qq a b n 1) := by
      rw [eR]; simp only [ey, eE]; ring
    have r2 : B.eval 1 = pp a b n 1 + a * ((a + b) * qq a b n 1) := by
      rw [eB]; simp only [ey]; ring
    rw [r1, r2, h1, h2]
    norm_cast
    push_cast
    rw [Real.tanh_eq_sinh_div_cosh ((n + 1) * α + n * β), hta]
    rw [e1] at hne ⊢
    rw [e2]
    field_simp
  · obtain ⟨h1, h2⟩ := pq_at_neg_one α β n
    rw [← ha, ← hb] at h1 h2
    have hne := (Real.cosh_pos ((n + 1) * α - n * β)).ne'
    have e1 : Real.cosh ((n + 1) * α - n * β) = Real.cosh α * Real.cosh (n * (α - β)) +
        Real.sinh α * Real.sinh (n * (α - β)) := by rw [← Real.cosh_add]; congr 1; ring
    have e2 : Real.sinh ((n + 1) * α - n * β) = Real.sinh α * Real.cosh (n * (α - β)) +
        Real.cosh α * Real.sinh (n * (α - β)) := by rw [← Real.sinh_add]; congr 1; ring
    have r1 : R.eval (-1) = (a - b) * (a * pp a b n (-1) + (a - b) * qq a b n (-1)) := by
      rw [eR]; simp only [ey, eE]; ring
    have r2 : B.eval (-1) = pp a b n (-1) + a * ((a - b) * qq a b n (-1)) := by
      rw [eB]; simp only [ey]; ring
    rw [r1, r2, h1, h2]
    norm_cast
    push_cast
    rw [Real.tanh_eq_sinh_div_cosh ((n + 1) * α - n * β), hta]
    rw [e1] at hne ⊢
    rw [e2]
    field_simp
  · rw [eR]; simp only [ey, eE]; ring
  · intro ω hω h2
    have hw : ω * conj ω = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω]; simp
    have hz : (ey ω + a * ω * (a * ω + b)) - ω ^ 2 * conj (ey ω + a * ω * (a * ω + b)) =
        2 * ey ω * ((1 - a ^ 2 : ℝ) : ℂ) := by
      simp only [ey, map_add, map_mul, map_sub, map_div₀, map_pow, map_one, map_ofNat,
        Complex.conj_ofReal]
      push_cast
      linear_combination ((1 / 2 - a ^ 2 : ℂ) * (ω * conj ω + 1) - a * b * ω) * hw
    have := re_identity a b (1 - a ^ 2) n hω h2 hz (by rw [← eB]; exact hB0 ω hω.le)
    simp only [hv]
    rw [eB, eR]
    exact this

/-- Mean for an even number `2n + 2` of layers `a, b, …, a, b`. -/
theorem mean_even (α β : ℝ) (n : ℕ) :
    Real.circleAverage (fun ω =>
        ((1 - Real.tanh α ^ 2) * (1 - Real.tanh β ^ 2)) ^ (n + 1) /
          ‖(vec (alt (Real.tanh α) (Real.tanh β)) ω (2 * n + 1)).2‖ ^ 2) 0 1 =
      1 - ((Real.tanh α + Real.tanh β) * Real.tanh ((n + 1) * α + (n + 1) * β) +
        (Real.tanh α - Real.tanh β) * Real.tanh ((n + 1) * α - (n + 1) * β)) / 2 := by
  set a := Real.tanh α with ha
  set b := Real.tanh β with hb
  let y : ℂ[X] := C (1 / 2) * (1 - X ^ 2)
  let E : ℂ[X] := y ^ 2 + X * (C (a : ℂ) + C (b : ℂ) * X) * (C (b : ℂ) + C (a : ℂ) * X)
  let B : ℂ[X] := (pq a b (n + 1)).1 + y * (pq a b (n + 1)).2
  let R : ℂ[X] := (E - y * y) * (pq a b (n + 1)).2
  have ey' : ∀ ω, y.eval ω = ey ω := fun ω => by simp [y, ey]; ring
  have eE' : ∀ ω, E.eval ω = eE a b ω := fun ω => by
    simp only [E, eval_add, eval_mul, eval_pow, eval_C, eval_X, ey', eE]
  have eB : ∀ ω, B.eval ω = pp a b (n + 1) ω + ey ω * qq a b (n + 1) ω := fun ω => by
    simp only [B, eval_add, eval_mul, ey', pp, qq]
  have eR : ∀ ω, R.eval ω = (eE a b ω - ey ω * ey ω) * qq a b (n + 1) ω := fun ω => by
    simp only [R, eval_sub, eval_mul, ey', eE', qq]
  have hv : ∀ ω, (vec (alt a b) ω (2 * n + 1)).2 = B.eval ω := fun ω => by
    rw [vec_two_mul_add_one, eB]
  have hB0 : ∀ ω : ℂ, ‖ω‖ ≤ 1 → B.eval ω ≠ 0 := fun ω hω => by
    rw [← hv]; exact vec_ne_zero (alt_abs_lt (abs_tanh_lt α) (abs_tanh_lt β)) hω _
  have hcα := (Real.cosh_pos α).ne'
  have hcβ := (Real.cosh_pos β).ne'
  have hC : (Real.cosh α * Real.cosh β) ^ (n + 1) ≠ 0 := by positivity
  refine mean_of_poly (R := R) (k₁ := (a + b) * Real.tanh ((n + 1) * α + (n + 1) * β))
    (k₂ := (a - b) * Real.tanh ((n + 1) * α - (n + 1) * β)) hB0 ?_ ?_ ?_ ?_ |>.trans (by ring)
  · obtain ⟨h1, h2⟩ := pq_at_one α β (n + 1)
    rw [← ha, ← hb] at h1 h2
    have hne := (Real.cosh_pos (((n + 1 : ℕ) : ℝ) * (α + β))).ne'
    have r1 : R.eval 1 = (a + b) * ((a + b) * qq a b (n + 1) 1) := by
      rw [eR]; simp only [ey, eE]; ring
    have r2 : B.eval 1 = pp a b (n + 1) 1 := by rw [eB]; simp only [ey]; ring
    rw [r1, r2, h1, h2, show (n + 1 : ℝ) * α + (n + 1) * β = ((n + 1 : ℕ) : ℝ) * (α + β) by
      push_cast; ring, Real.tanh_eq_sinh_div_cosh]
    norm_cast
    push_cast at hne ⊢
    field_simp
  · obtain ⟨h1, h2⟩ := pq_at_neg_one α β (n + 1)
    rw [← ha, ← hb] at h1 h2
    have hne := (Real.cosh_pos (((n + 1 : ℕ) : ℝ) * (α - β))).ne'
    have r1 : R.eval (-1) = (a - b) * ((a - b) * qq a b (n + 1) (-1)) := by
      rw [eR]; simp only [ey, eE]; ring
    have r2 : B.eval (-1) = pp a b (n + 1) (-1) := by rw [eB]; simp only [ey]; ring
    rw [r1, r2, h1, h2, show (n + 1 : ℝ) * α - (n + 1) * β = ((n + 1 : ℕ) : ℝ) * (α - β) by
      push_cast; ring, Real.tanh_eq_sinh_div_cosh]
    norm_cast
    push_cast at hne ⊢
    field_simp
  · rw [eR]; simp only [ey, eE]; ring
  · intro ω hω h2
    have hw : ω * conj ω = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω]; simp
    have hz : ey ω - ω ^ 2 * conj (ey ω) = 2 * ey ω * ((1 : ℝ) : ℂ) := by
      simp only [ey, map_sub, map_div₀, map_pow, map_one, map_ofNat]
      push_cast
      linear_combination ((1 / 2 : ℂ) * (ω * conj ω + 1)) * hw
    have := re_identity a b 1 (n + 1) hω h2 hz (by rw [← eB]; exact hB0 ω hω.le)
    simp only [hv]
    rw [eB, eR]
    rw [one_mul, sub_self, zero_mul, zero_add] at this
    exact this

end GMR
