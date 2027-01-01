import KagomeGap.WinK
import Mathlib.Analysis.Matrix.PosDef

/-! **The functional of a vector**: `Fq v`, linear in the form of the window; `ZT_form`: on `form` it is `ZT` of `v`, up to one constant that does not
depend on `v`; `Fq_sq`: on a positive form it is a sum of squares of linear functions of `v`. -/

namespace KagomeGap.Kagome
open Finset KagomeFront ComplexConjugate

theorem swap3 {A B Q R : Type*} [Fintype A] [Fintype B] [Fintype Q] [AddCommMonoid R] (f : A → B → Q → R) : ∑ a, ∑ b, ∑ q, f a b q = ∑ q, ∑ a, ∑ b, f a b q :=
  calc ∑ a, ∑ b, ∑ q, f a b q = ∑ a, ∑ q, ∑ b, f a b q := sum_congr rfl fun a _ => sum_comm
    _ = ∑ q, ∑ a, ∑ b, f a b q := sum_comm

section
variable {T : Finset Tri}
theorem ZT_kernel (r : ℝ) (M : Finset Site) (v : All T → ℂ) : (ZT r T M v : ℂ) = ∑ μ, ∑ ν, v μ * conj (v ν) *
    ((∑ q : Ends T → Bool, ∑ σ : Ends T → Fin 2, if Tied M q σ then wT r T M q * (VM T M (ex μ) (qT T (eL true q)) (eL 0 σ) : ℝ) * (VM T M (ex ν) (qT T (eL true q)) (eL 0 σ) : ℝ) else 0 : ℝ) : ℂ) := by
  have R : ∀ μ ν, v μ * conj (v ν) * ((∑ q : Ends T → Bool, ∑ σ : Ends T → Fin 2, if Tied M q σ then wT r T M q * (VM T M (ex μ) (qT T (eL true q)) (eL 0 σ) : ℝ) * (VM T M (ex ν) (qT T (eL true q)) (eL 0 σ) : ℝ) else 0 : ℝ) : ℂ) =
      ∑ q : Ends T → Bool, ∑ σ : Ends T → Fin 2, v μ * conj (v ν) * ((if Tied M q σ then wT r T M q * (VM T M (ex μ) (qT T (eL true q)) (eL 0 σ) : ℝ) * (VM T M (ex ν) (qT T (eL true q)) (eL 0 σ) : ℝ) else 0 : ℝ) : ℂ) := fun μ ν => by
    rw [Complex.ofReal_sum, mul_sum]; refine sum_congr rfl fun q _ => ?_; rw [Complex.ofReal_sum, mul_sum]
  rw [sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => R μ ν, swap4]
  unfold ZT
  rw [Complex.ofReal_sum]; refine sum_congr rfl fun q _ => ?_
  rw [Complex.ofReal_sum]; refine sum_congr rfl fun σ _ => ?_
  by_cases t : Tied M q σ
  · simp only [if_pos t]
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun μ _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun ν _ => ?_
    rw [map_mul, map_intCast]; push_cast; ring
  · simp [if_neg t]

/-- `ZT` only looks at the cut steps of `T` -/
theorem ZT_off (r : ℝ) {M M' : Finset Site} (h : ∀ s ∈ sites T, (s ∈ M ↔ s ∈ M')) (v : All T → ℂ) : ZT r T M v = ZT r T M' v := by
  have o : ∀ s b, ow M T s b ↔ ow M' T s b := fun s b => and_congr_right fun hs => by rw [h s hs]
  have t : ∀ q σ, Tied (R := T) M q σ ↔ Tied M' q σ := fun q σ => forall_congr' fun s => by rw [h s.1 s.2]
  have w : ∀ q, wT r T M q = wT r T M' q := fun q => prod_congr rfl fun e _ => if_congr (o _ _) rfl rfl
  have V : ∀ l q σ, VM T M l q σ = VM T M' l q σ := fun l q σ => by
    have c : ∀ c : Choice T, CoversM M c l q ↔ CoversM M' c l q := fun c => forall₂_congr fun s hs => by
      by_cases k : s ∈ M
      · rw [if_pos k, if_pos ((h s hs).1 k)]
      · rw [if_neg k, if_neg fun k' => k ((h s hs).2 k')]
    unfold VM; split_ifs with a
    · exact sum_congr rfl fun c' _ => if_congr (c c') rfl rfl
    · rfl
  unfold ZT
  exact sum_congr rfl fun q _ => sum_congr rfl fun σ _ => by rw [if_congr (t q σ) rfl rfl, w q]; simp only [V]
end

theorem psd_sq {n : Type} [Fintype n] {A : n → n → ℝ} (h : Psd A) : ∃ a : n → n → ℝ, ∀ x y, A x y = ∑ j, a j x * a j y := by
  classical
  have H : (Matrix.of A).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j => by simpa using h.symm j i) fun x => ?_
    have := h.pos x
    simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.of_apply, mul_sum]
    refine this.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)
  have hH := H.1
  obtain ⟨U, hU⟩ : ∃ U : Matrix n n ℝ, Matrix.of A = U * Matrix.diagonal hH.eigenvalues * Star.star U := ⟨(hH.eigenvectorUnitary : Matrix n n ℝ), by
    have sp := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at sp
    first | exact sp | simpa [Function.comp_def] using sp⟩
  refine ⟨fun j x => √(hH.eigenvalues j) * U x j, fun x y => ?_⟩
  have e := congrFun (congrFun hU x) y
  rw [Matrix.mul_apply] at e
  refine e.trans (sum_congr rfl fun j _ => ?_)
  rw [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
  linear_combination (-(U x j * U y j)) * Real.mul_self_sqrt (H.eigenvalues_nonneg j)

namespace Mt
variable {X : List Win.Tri} {T : Finset Tri} {rev : Bool} (m : Mt X T rev)

open Classical in
/-- **the functional of the vector `v`**, linear in the form of the window -/
noncomputable def Fq (γ : ℂ) (r : ℝ) (C : List Win.Step) (M₀ : Finset Site) (v : All T → ℂ) : (({h // Leg X C h} → Fin 3) → ({h // Leg X C h} → Fin 3) → ℝ) →ₗ[ℝ] ℝ where
  toFun A := ∑ t : ↥(sites T) → Fin 3, (∏ s : ↥(sites T), m.kL r C M₀ s (t s)) * ∑ μ, ∑ ν, (v μ * Dm γ T M₀ μ * conj (v ν * Dm γ T M₀ ν)).re * A (m.xl C M₀ μ t) (m.xl C M₀ ν t)
  map_add' A B := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c A := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun t _ => sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => by ring

open Classical in
theorem ZT_form {γ : ℂ} {r : ℝ} (hγ : γ * γ = (((if rev = true then -1 else 1) * (1 / √2) : ℝ) : ℂ)) (hr : 0 < r) (hc : γ * conj γ * (√2 : ℂ) = 1) (h6 : γ * conj γ * (67 / 64) * (2 * (r : ℂ)) = 1)
    {C C' : List Win.Step} {M M₀ : Finset Site} (cu : m.Cu C C' M M₀) : ∃ κ : ℝ, 0 < κ ∧ ∀ v : All T → ℂ, (∀ μ, v μ ≠ 0 → ∀ s ∈ legs T, s ∈ M₀ → ex μ s = none) →
      ZT r T M v = κ * m.Fq γ r C M₀ v (form X C C') := by
  obtain ⟨κ, k0, H⟩ := m.K_form hγ hr hc h6 cu
  refine ⟨κ, k0, fun v no => ?_⟩
  have e : (ZT r T M v : ℂ) = (κ : ℂ) * ∑ t : ↥(sites T) → Fin 3, ((∏ s : ↥(sites T), m.kL r C M₀ s (t s) : ℝ) : ℂ) * ∑ μ, ∑ ν, (v μ * Dm γ T M₀ μ * conj (v ν * Dm γ T M₀ ν)) * (form X C C' (m.xl C M₀ μ t) (m.xl C M₀ ν t) : ℂ) := by
    have one : ∀ μ ν, v μ * conj (v ν) * ((∑ q : Ends T → Bool, ∑ σ : Ends T → Fin 2, if Tied M q σ then wT r T M q * (VM T M (ex μ) (qT T (eL true q)) (eL 0 σ) : ℝ) * (VM T M (ex ν) (qT T (eL true q)) (eL 0 σ) : ℝ) else 0 : ℝ) : ℂ) =
        ∑ t : ↥(sites T) → Fin 3, (κ : ℂ) * (((∏ s : ↥(sites T), m.kL r C M₀ s (t s) : ℝ) : ℂ) * ((v μ * Dm γ T M₀ μ * conj (v ν * Dm γ T M₀ ν)) * (form X C C' (m.xl C M₀ μ t) (m.xl C M₀ ν t) : ℂ))) := fun μ ν => by
      by_cases a : v μ = 0
      · simp [a]
      by_cases b : v ν = 0
      · simp [b]
      rw [H μ ν fun s hs q => ⟨no μ a s hs q, no ν b s hs q⟩, mul_sum, mul_sum]
      exact sum_congr rfl fun t _ => by rw [map_mul]; ring
    rw [ZT_kernel, sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => one μ ν, swap3, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    simp only [mul_sum]
  have e' := congrArg Complex.re e
  simp only [Complex.re_ofReal_mul, Complex.re_sum, Complex.re_mul_ofReal, Complex.ofReal_re] at e'
  exact e'

open Classical in
/-- **on a positive form the functional is a sum of squares** -/
theorem Fq_sq (γ : ℂ) (r : ℝ) (C : List Win.Step) (M₀ : Finset Site) {A : ({h // Leg X C h} → Fin 3) → ({h // Leg X C h} → Fin 3) → ℝ} {a : ({h // Leg X C h} → Fin 3) → ({h // Leg X C h} → Fin 3) → ℝ}
    (hA : ∀ x y, A x y = ∑ j, a j x * a j y) (v : All T → ℂ) : m.Fq γ r C M₀ v A = ∑ t : ↥(sites T) → Fin 3, ∑ j, (∏ s : ↥(sites T), m.kL r C M₀ s (t s)) * ‖∑ μ, ((a j (m.xl C M₀ μ t) : ℂ) * Dm γ T M₀ μ) * v μ‖ ^ 2 := by
  change ∑ t : ↥(sites T) → Fin 3, (∏ s : ↥(sites T), m.kL r C M₀ s (t s)) * ∑ μ, ∑ ν, (v μ * Dm γ T M₀ μ * conj (v ν * Dm γ T M₀ ν)).re * A (m.xl C M₀ μ t) (m.xl C M₀ ν t) = _
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sum]
  refine congrArg _ ?_
  have sq : ∀ j, ‖∑ μ, ((a j (m.xl C M₀ μ t) : ℂ) * Dm γ T M₀ μ) * v μ‖ ^ 2 = ∑ μ, ∑ ν, (v μ * Dm γ T M₀ μ * conj (v ν * Dm γ T M₀ ν)).re * (a j (m.xl C M₀ μ t) * a j (m.xl C M₀ ν t)) := fun j => by
    have c : ((‖∑ μ, ((a j (m.xl C M₀ μ t) : ℂ) * Dm γ T M₀ μ) * v μ‖ ^ 2 : ℝ) : ℂ) = ∑ μ, ∑ ν, (v μ * Dm γ T M₀ μ * conj (v ν * Dm γ T M₀ ν)) * ((a j (m.xl C M₀ μ t) * a j (m.xl C M₀ ν t) : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
      refine sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => ?_
      rw [map_mul, map_mul, map_mul, Complex.conj_ofReal]; push_cast; ring
    have c' := congrArg Complex.re c
    simp only [Complex.re_sum, Complex.re_mul_ofReal, Complex.ofReal_re] at c'
    exact c'
  refine Eq.trans ?_ ((sum_congr rfl fun j _ => sq j).trans (swap3 _).symm).symm
  refine sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => ?_
  rw [hA, mul_sum]
end Mt
#print axioms psd_sq
#print axioms Mt.ZT_form
#print axioms Mt.Fq_sq
end KagomeGap.Kagome
