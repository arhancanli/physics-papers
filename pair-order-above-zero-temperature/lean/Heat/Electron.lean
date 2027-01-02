import Heat.OrderB
import Heat.Numbers
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The electrons: thermal means of pairs as means over the good vertices and the signs

`thermal_eq`: for `x ≠ y` the thermal mean of `q_x⁺ q_y` is `4 / M⁴` times the mean of the squared correlation of one group. `thermal_diag`: for `x = y` it is
not negative. `ham_self`: the Hamiltonian with `K = 0` is self-adjoint.
-/

open Finset
open scoped ComplexConjugate InnerProductSpace symmDiff
open PairOrder (Electrons occ hole)

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

namespace Heat
open Slot

/-- The weight of a good and of a broken vertex in units in which the whole Fock space of a vertex has the weight one. -/
noncomputable def wv (M : ℕ) (J T : ℝ) (e : Bool) : ℝ := if e = true then (1 / 4) ^ (slots M).length
  else ((Fintype.card (Cf M) : ℝ))⁻¹ * (1 - (Fintype.card (Cf M) : ℝ) * (1 / 4) ^ (slots M).length) * Real.exp (-(J / T))

theorem card_Cf (M : ℕ) : Fintype.card (Cf M) = (2 ^ M) ^ 2 * 2 ^ 6 := by
  rw [Fintype.card_congr E0]; simp [Fintype.card_prod, Fintype.card_fun]

theorem tr_real {m : Type} [Fintype m] {A : Matrix m m ℂ} (hA : A.IsHermitian) : ((A.trace.re : ℝ) : ℂ) = A.trace := by
  refine Complex.conj_eq_iff_re.1 ?_
  unfold Matrix.trace; rw [map_sum]; refine sum_congr rfl fun i _ => ?_
  exact congrFun (congrFun hA i) i

section Main
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
variable {M L : ℕ} [NeZero L] [NeZero M] {c : Orb M L × Bool → H →L[ℂ] H} {vac : H} (he : Electrons c vac)
include he

omit [NeZero M] in
theorem dim_pos : 0 < (Module.finrank ℂ H : ℝ) := by
  have : Nontrivial H := ⟨⟨vac, 0, fun h => by have := he.vac_norm; rw [h, norm_zero] at this; exact zero_ne_one this⟩⟩
  exact_mod_cast Module.finrank_pos
omit he [CompleteSpace H] [NeZero M] in
theorem Th_one : Th (1 : H →L[ℂ] H) = ((Module.finrank ℂ H : ℝ) : ℂ) := by
  change LinearMap.trace ℂ H (1 : H →ₗ[ℂ] H) = _; rw [LinearMap.trace_one]; push_cast; rfl

omit he [CompleteSpace H] [FiniteDimensional ℂ H] [NeZero M] in
/-- The weights of a set of good vertices. -/
theorem weights (J T : ℝ) (g : Vertex L → Bool) : (∏ v, vwt M (g v)) * ((Real.exp (-(J * br g / T)) : ℝ) : ℂ) = ((∏ v, wv M J T (g v) : ℝ) : ℂ) := by
  have e : Real.exp (-(J * br g / T)) = ∏ v, if g v = true then 1 else Real.exp (-(J / T)) := by
    have : -(J * br g / T) = ∑ v, if g v = true then 0 else -(J / T) := by
      unfold br; rw [mul_sum, sum_div, ← sum_neg_distrib]; exact sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [this, Real.exp_sum]; exact prod_congr rfl fun v _ => by split_ifs <;> simp
  rw [e]; push_cast; rw [← prod_mul_distrib]; refine prod_congr rfl fun v _ => ?_
  unfold vwt wv N0; split_ifs
  · push_cast; ring
  · push_cast; ring

variable (hL : ∀ (v : Vertex L) (j : Fin 3), v ≠ v + unit j)
include hL

theorem denominator (J t T : ℝ) : Th (NormedSpace.exp (-((1 / T : ℝ) : ℂ) • ham c J 0 t))
    = (((Module.finrank ℂ H : ℝ) * 4 ^ Fintype.card (Bond 3 L) * ∑ p : (Vertex L → Bool) × (Bond 3 L → SignType), weight (d := 3) (L := L) (spin₁ M) (spin₂ M) (1 / T) (2 * t) 0 (wv M J T) p.1 p.2 : ℝ) : ℂ) := by
  rw [trace_exp he hL, Fintype.sum_prod_type, mul_sum, Complex.ofReal_sum]; refine sum_congr rfl fun g _ => ?_
  rw [trace_signs hL, Th_one, mul_sum, mul_sum, Complex.ofReal_sum]; refine sum_congr rfl fun s _ => ?_
  have hs : 2 * (t / T) = 1 / T * (2 * t) := by ring
  have hZ : (NormedSpace.exp (((2 * (t / T) : ℝ) : ℂ) • hop (spin₁ M) (spin₂ M) g s)).trace = ((Zone (spin₁ M) (spin₂ M) (1 / T) (2 * t) g s : ℝ) : ℂ) := by
    rw [hs]; unfold Zone; exact (tr_real (Matrix.IsHermitian.exp (Ah_herm (M := M) (1 / T * (2 * t)) g s))).symm
  rw [hZ]
  have hw := weights (M := M) J T g
  have h4 : ∏ b, 4 * signProb (s b) = 4 ^ Fintype.card (Bond 3 L) * ∏ b, signProb (s b) := by rw [prod_mul_distrib, prod_const, card_univ]
  unfold weight; rw [mul_zero, zero_div, zero_mul, Real.exp_zero, mul_one, h4]
  push_cast at hw ⊢
  linear_combination ((Module.finrank ℂ H : ℂ) * (4 ^ Fintype.card (Bond 3 L) * ∏ b, ((signProb (s b) : ℝ) : ℂ)) * ((Zone (spin₁ M) (spin₂ M) (1 / T) (2 * t) g s : ℝ) : ℂ) ^ 2) * hw

theorem numerator (J t T : ℝ) {x y : Vertex L} (hxy : x ≠ y) : Th (NormedSpace.exp (-((1 / T : ℝ) : ℂ) • ham c J 0 t) * (star (pairOp c x) * pairOp c y))
    = (((Module.finrank ℂ H : ℝ) * 4 ^ Fintype.card (Bond 3 L) * (4 / (M : ℝ) ^ 4 * ∑ p : (Vertex L → Bool) × (Bond 3 L → SignType),
        weight (d := 3) (L := L) (spin₁ M) (spin₂ M) (1 / T) (2 * t) 0 (wv M J T) p.1 p.2 * gg (M := M) (1 / T) (2 * t) p.1 p.2 x y ^ 2) : ℝ) : ℂ) := by
  rw [trace_pair he hL J t T hxy, Fintype.sum_prod_type, mul_sum, mul_sum, Complex.ofReal_sum]; refine sum_congr rfl fun g _ => ?_
  rw [trace_signs_pair hL, Th_one, mul_sum, mul_sum, mul_sum, Complex.ofReal_sum]; refine sum_congr rfl fun s _ => ?_
  have hs : 2 * (t / T) = 1 / T * (2 * t) := by ring
  have hZ := (Zone_pos' (M := M) (1 / T) (2 * t) g s).ne'
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  set G := (site x (spin₁ M) * (site y (spin₁ M) * EE (1 / T * (2 * t)) g s)).trace.re with hG
  have hGc : (site x (spin₁ M) * (site y (spin₁ M) * EE (1 / T * (2 * t)) g s)).trace = ((G : ℝ) : ℂ) := by
    refine (Complex.conj_eq_iff_re.1 ?_).symm
    have hE : (EE (M := M) (1 / T * (2 * t)) g s).IsHermitian := Matrix.IsHermitian.exp (Ah_herm (M := M) (1 / T * (2 * t)) g s)
    have h1 := Matrix.trace_conjTranspose (site x (spin₁ M) * (site y (spin₁ M) * EE (1 / T * (2 * t)) g s))
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hE.eq, (site_herm (spin₁_herm M) x).eq, (site_herm (spin₁_herm M) y).eq, mul_assoc, Matrix.trace_mul_comm, site_comm, mul_assoc] at h1
    exact h1.symm
  have h1 : (site x (site 0 (flm false)) * (site y (site 0 (flm true)) * NormedSpace.exp (((2 * (t / T) : ℝ) : ℂ) • hop (spin₁ M) (spin₂ M) g s))).trace = ((2 / (M : ℝ) ^ 2 * G : ℝ) : ℂ) := by
    have h := single_total (M := M) (1 / T * (2 * t)) g s hxy 0
    rw [hGc] at h; rw [hs]
    have h' : (site x (site (0 : Fin M) (flm false)) * (site y (site (0 : Fin M) (flm true)) * EE (1 / T * (2 * t)) g s)).trace = 2 * ((G : ℝ) : ℂ) / (M : ℂ) ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hM), ← h, mul_comm]
    refine Eq.trans h' ?_; push_cast; ring
  rw [h1]
  have hw := weights (M := M) J T g
  have h4 : ∏ b, 4 * signProb (s b) = 4 ^ Fintype.card (Bond 3 L) * ∏ b, signProb (s b) := by rw [prod_mul_distrib, prod_const, card_univ]
  have hgg : weight (d := 3) (L := L) (spin₁ M) (spin₂ M) (1 / T) (2 * t) 0 (wv M J T) g s * gg (M := M) (1 / T) (2 * t) g s x y ^ 2
      = (∏ v, wv M J T (g v)) * (∏ b, signProb (s b)) * (on g x * on g y * G ^ 2) := by
    unfold weight gg; rw [mul_zero, zero_div, zero_mul, Real.exp_zero, mul_one, ← hG, div_pow, mul_div_assoc', mul_assoc _ (_ ^ 2), mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 hZ)]
    have a := on_sq g x; have b := on_sq g y
    linear_combination (∏ v, wv M J T (g v)) * (∏ b, signProb (s b)) * G ^ 2 * (on g y ^ 2 * a + on g x * b)
  rw [hgg, h4]
  push_cast at hw ⊢
  have e : (2 / (M : ℂ) ^ 2 * (G : ℂ)) ^ 2 = 4 / (M : ℂ) ^ 4 * (G : ℂ) ^ 2 := by field_simp; ring
  rw [e]
  linear_combination ((Module.finrank ℂ H : ℂ) * (4 ^ Fintype.card (Bond 3 L) * ∏ b, ((signProb (s b) : ℝ) : ℂ)) * (((on g x : ℝ) : ℂ) * ((on g y : ℝ) : ℂ) * (4 / (M : ℂ) ^ 4 * (G : ℂ) ^ 2))) * hw

/-- **The correlation of pairs is a mean of squares.** -/
theorem thermal_eq (J t T : ℝ) {x y : Vertex L} (hxy : x ≠ y) : thermal T (ham c J 0 t) (star (pairOp c x) * pairOp c y)
    = 4 / (M : ℝ) ^ 4 * Mn M (1 / T) (2 * t) (wv M J T) fun g s => gg (M := M) (1 / T) (2 * t) g s x y ^ 2 := by
  have h1 := numerator he hL J t T hxy
  have h2 := denominator he hL J t T
  have hK : (Module.finrank ℂ H : ℝ) * 4 ^ Fintype.card (Bond 3 L) ≠ 0 := (mul_pos (dim_pos he) (by positivity)).ne'
  unfold thermal
  change (Th (NormedSpace.exp (-((1 / T : ℝ) : ℂ) • ham c J 0 t) * (star (pairOp c x) * pairOp c y))).re / (Th (NormedSpace.exp (-((1 / T : ℝ) : ℂ) • ham c J 0 t))).re = _
  rw [h1, h2, Complex.ofReal_re, Complex.ofReal_re, mul_div_mul_left _ _ hK, mul_div_assoc]; congr 1
  unfold Mn mean; simp only [← Fintype.sum_prod_type']

omit hL [NeZero M] in
theorem ham_self (J t : ℝ) : star (ham c J 0 t) = ham c J 0 t := by
  unfold ham
  rw [zero_div, Complex.ofReal_zero, zero_smul, sub_zero, star_sub, star_smul, star_smul, star_sum, star_sum]
  simp only [star_sum, star_sub, star_one, good_star he, star_add, star_star, Complex.star_def, Complex.conj_ofReal]
  congr 2; exact sum_congr rfl fun v _ => sum_congr rfl fun j _ => add_comm _ _

omit hL he [NeZero M] in
/-- The trace of `Z⁺ Z` is not negative. -/
theorem Th_pos (Z : H →L[ℂ] H) : 0 ≤ (Th (star Z * Z)).re := by
  have h : Th (star Z * Z) = ∑ i, ⟪stdOrthonormalBasis ℂ H i, (star Z * Z) (stdOrthonormalBasis ℂ H i)⟫_ℂ := LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ H)
  rw [h, Complex.re_sum]; refine sum_nonneg fun i _ => ?_
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_nonneg (𝕜 := ℂ)

omit hL [NeZero M] in
theorem exp_sq (J t r : ℝ) : ∃ G : H →L[ℂ] H, star G = G ∧ NormedSpace.exp (-((r : ℝ) : ℂ) • ham c J 0 t) = G * G := by
  letI : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ _
  refine ⟨NormedSpace.exp (-((r / 2 : ℝ) : ℂ) • ham c J 0 t), ?_, ?_⟩
  · rw [NormedSpace.star_exp, star_smul, ham_self he]; congr 2; simp
  · rw [← NormedSpace.exp_add_of_commute (Commute.refl _), ← add_smul]; congr 2; push_cast; ring

omit hL in
theorem thermal_diag (J t T : ℝ) (q : H →L[ℂ] H) : 0 ≤ thermal T (ham c J 0 t) (star q * q) := by
  obtain ⟨G, hG, e⟩ := exp_sq he J t (1 / T)
  unfold thermal
  change 0 ≤ (Th (NormedSpace.exp (-((1 / T : ℝ) : ℂ) • ham c J 0 t) * (star q * q))).re / (Th (NormedSpace.exp (-((1 / T : ℝ) : ℂ) • ham c J 0 t))).re
  rw [e]
  have h1 : Th (G * G * (star q * q)) = Th (star (q * G) * (q * G)) := by
    rw [mul_assoc, Th_comm, star_mul, hG]; simp only [mul_assoc]
  rw [h1]; refine div_nonneg (Th_pos _) ?_
  have := Th_pos G; rwa [hG] at this

end Main
end Heat
