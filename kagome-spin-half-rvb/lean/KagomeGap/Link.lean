import KagomeGap.LT
import KagomeGap.Board
import Mathlib.Analysis.Complex.ExponentialBounds

/-! **(LT) gives the gap**: `gap_of_LT`. What is left are four statements about the model alone (`cols`, `rows`, `base`, `kern`). -/

namespace KagomeGap
open Real
open scoped InnerProductSpace

/-- **One overlap `B = X ∩ Y` with its cut line**, as Lemma 4.1 needs it. `Z i x = Z_x(k_1, .., k_i)` on the labels of `B` of the
right parity; the ratio `Z (i+1) x / Z i x`, `i >= 1`, is a value at the place `pl i`; `row i` = row of the step, at most `m` in a row;
`w` = distance of the line from the sides; `J` = `V_B ⊗ 1`; `comp` = the components of a vector in the labels of `B`;
`U`, `U'`, `U ⊓ U'` are carried by `J` to the ranges of `X`, `Y`, `R`; last line: the metric of the cut line is a product. -/
def Overlap {P : Type*} (dep : P → ℝ) (val : P → Set ℝ) (A θ : ℝ) (m b : ℕ) (w : ℝ) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] (X Y R : W →L[ℂ] W) : Prop :=
  ∃ (V₀ V α : Type) (_ : AddCommGroup V₀) (_ : Module ℂ V₀) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Fintype α)
    (N : ℕ) (Z : ℕ → V₀ → ℝ) (pl : ℕ → P) (row : ℕ → ℕ) (J : V →ₗ[ℂ] W) (comp : α → V → V₀) (U U' : Submodule ℂ V),
    (∀ i, Z i 0 = 0) ∧ (∀ i x, x ≠ 0 → 0 < Z i x) ∧
    (∀ x x', x ≠ 0 → x' ≠ 0 → |log (Z 1 x / Z 0 x) - log (Z 1 x' / Z 0 x')| ≤ A) ∧
    (∀ i < N, 1 ≤ i → ∀ x, x ≠ 0 → Z (i + 1) x / Z i x ∈ val (pl i)) ∧
    (∀ n, ((Finset.range N).filter fun i => row i = n).card ≤ m) ∧ (∀ i < N, row i < b) ∧
    (∀ i < N, θ * min (min (row i : ℝ) ((b - 1 - row i : ℕ) : ℝ)) w ≤ dep (pl i)) ∧
    (∀ v, ‖J v‖ ^ 2 = ∑ a, Z 0 (comp a v)) ∧
    X = (U.map J).starProjection ∧ Y = (U'.map J).starProjection ∧ R = ((U ⊓ U').map J).starProjection ∧
    ∀ v ∈ U', ∀ u ∈ U, ∃ w ∈ U ⊓ U', ∑ a, Z N (comp a (v - w)) ≤ ∑ a, Z N (comp a (v - u))

/-- the definition can be met -/
example {P : Type*} (p : P) (dep : P → ℝ) (val : P → Set ℝ) {A θ w : ℝ} (hA : 0 ≤ A) (m b : ℕ) :
    Overlap dep val A θ m b w (1 : ℂ →L[ℂ] ℂ) 1 1 := by
  have top : ((⊤ : Submodule ℂ ℂ).map LinearMap.id).starProjection = 1 :=
    (Kagome.star_congr (Submodule.map_id _)).trans Submodule.starProjection_top'
  refine ⟨ℂ, ℂ, Unit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 0, fun _ x => ‖x‖ ^ 2,
    fun _ => p, fun _ => 0, LinearMap.id, fun _ v => v, ⊤, ⊤, by simp, fun _ x hx => by positivity, fun x x' h h' => ?_,
    by simp, by simp, by simp, by simp, by simp, top.symm, top.symm, ?_, fun v _ u _ => ⟨v, by simp, by simp⟩⟩
  · simpa [h, h'] using hA
  · rw [← top]; exact Kagome.star_congr (by rw [inf_idem])

/-- **(LT) bounds all wide overlaps at once.** `H` is word for word `KagomeFront.LogRatios dep val`. -/
theorem angle_of_LT {P : Type*} {dep : P → ℝ} {val : P → Set ℝ}
    (H : ∃ C κ : ℝ, 0 < κ ∧ ∀ p, ∀ a ∈ val p, ∀ b ∈ val p, |log a - log b| ≤ C * exp (-(κ * dep p)))
    {A θ : ℝ} (hA : 0 ≤ A) (hθ : 0 < θ) (m : ℕ) :
    ∃ K c : ℝ, 0 ≤ K ∧ 0 ≤ c ∧ c < 1 ∧ ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
      (X Y R : W →L[ℂ] W) (b : ℕ) (w : ℝ), 1 ≤ b → K * log b ≤ w → Overlap dep val A θ m b w X Y R → ‖X * Y - R‖ ≤ c := by
  obtain ⟨C, κ, hκ, lt⟩ := H
  refine ⟨(κ * θ)⁻¹, _, by positivity, Real.sqrt_nonneg _, overlap_lt_one A |C| κ θ m, ?_⟩
  rintro W _ _ _ X Y R b w hb hw ⟨V₀, V, α, _, _, _, _, _, N, Z, pl, row, J, comp, U, U', Z0, Zp, first, tie, fib, rl, dp, nJ,
    rfl, rfl, rfl, comm⟩
  refine overlap_of_LT dep val hA (abs_nonneg C) hκ hθ (fun p a ha b hb => (lt p a ha b hb).trans ?_) hb Z Z0 Zp first pl tie row
    fib rl dp ?_ J comp nJ U U' comm
  · gcongr; exact le_abs_self C
  · have : 0 < κ * θ := by positivity
    rwa [inv_mul_le_iff₀ this] at hw

/-- **(LT) ⟹ Theorem 2.1 (i)**, from statements about the model alone: every overlap of at least `h₁` columns (rows) is an
`Overlap` whose line stays `(h - h₁)/2` away from the sides; every shape has a gap; the kernel is `G_R` (Proposition 2.2 (i)). -/
theorem gap_of_LT {P : Type*} {dep : P → ℝ} {val : P → Set ℝ}
    (H : ∃ C κ : ℝ, 0 < κ ∧ ∀ p, ∀ a ∈ val p, ∀ b ∈ val p, |log a - log b| ≤ C * exp (-(κ * dep p)))
    {A θ : ℝ} (hA : 0 ≤ A) (hθ : 0 < θ) (m h₁ : ℕ)
    (cols : ∀ (w : ℕ × ℕ) (i a j b l q h : ℕ), i + a ≤ w.1 → j + b ≤ w.2 → 2 ≤ b → q ≤ a → l + h ≤ q → h₁ ≤ h →
      let y := Kagome.kag (Kagome.para w.1 w.2)
      Overlap dep val A θ m b (((h : ℝ) - h₁) / 2) (y.Pr (y.terms i q j b)) (y.Pr (y.terms (i + l) (a - l) j b)) (y.Pr (y.terms i a j b)))
    (rows : ∀ (w : ℕ × ℕ) (i a j b l q h : ℕ), i + a ≤ w.1 → j + b ≤ w.2 → 2 ≤ a → q ≤ b → l + h ≤ q → h₁ ≤ h →
      let y := Kagome.kag (Kagome.para w.1 w.2)
      Overlap dep val A θ m a (((h : ℝ) - h₁) / 2) (y.Pr (y.terms i a j q)) (y.Pr (y.terms i a (j + l) (b - l))) (y.Pr (y.terms i a j b)))
    (base : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → ∃ g, 0 < g ∧ ∀ (w : ℕ × ℕ) (i j : ℕ), i + a ≤ w.1 → j + b ≤ w.2 →
      let y := Kagome.kag (Kagome.para w.1 w.2)
      y.Gap g (y.terms i a j b))
    (kern : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b →
      (Kagome.kag (Kagome.para a b)).ker Finset.univ = Kagome.ground (Kagome.para a b) (Kagome.para a b)) :
    Kagome.GapOnParallelograms := by
  obtain ⟨K, c, hK, hc, hc1, big⟩ := angle_of_LT H hA hθ m
  have width : ∀ b h : ℕ, 2 ≤ b → (2 * K + h₁) * log (2 + b) ≤ h → h₁ ≤ h ∧ K * log b ≤ ((h : ℝ) - h₁) / 2 := by
    intro b h hb hh
    have b2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    have l1 : 1 ≤ log (2 + b) := by
      rw [le_log_iff_exp_le (by linarith)]
      exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans (by linarith : (4 : ℝ) ≤ 2 + b)
    have l2 : log b ≤ log (2 + b) := log_le_log (by linarith) (by linarith)
    have h1 : (0 : ℝ) ≤ h₁ := Nat.cast_nonneg _
    have a1 : (h₁ : ℝ) ≤ h₁ * log (2 + b) := le_mul_of_one_le_right h1 l1
    have a2 : K * log b ≤ K * log (2 + b) := mul_le_mul_of_nonneg_left l2 hK
    have a3 : 0 ≤ K * log (2 + b) := mul_nonneg hK (by linarith)
    constructor
    · have : (h₁ : ℝ) ≤ h := by linarith
      exact_mod_cast this
    · linarith
  refine Kagome.gap_of (K := 2 * K + h₁) (by positivity) hc hc1 ?_ ?_ base kern
  · intro w i a j b l q h hi hj hb hq hl hh
    obtain ⟨u, v⟩ := width b h hb hh
    exact big _ _ _ _ b _ (by omega) v (cols w i a j b l q h hi hj hb hq hl u)
  · intro w i a j b l q h hi hj ha hq hl hh
    obtain ⟨u, v⟩ := width a h ha hh
    have := big _ _ _ _ a _ (by omega) v (rows w i a j b l q h hi hj ha hq hl u)
    rw [Sys.ang, Sys.flip_terms, Sys.flip_terms, Sys.flip_terms]
    exact this

#print axioms gap_of_LT
end KagomeGap
