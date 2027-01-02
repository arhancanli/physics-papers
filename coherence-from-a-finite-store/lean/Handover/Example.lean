import Handover.Best
import Handover.Store
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Examples: the hypotheses of `LorentzBeam`, `Growth`, `OneCutStore` and `MapLemma` are met by something that is not
trivial. -/

open scoped InnerProductSpace
open MeasureTheory Set

noncomputable section

namespace Handover

/-! ### Mixtures of pure states of one cut -/

section Mix

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {C : Cut n H}
  {κ : Type} [Fintype κ]

lemma root_sq {w : ℝ} (hw : 0 ≤ w) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u : E) :
    ‖((√w : ℝ) : ℂ) • u‖ ^ 2 = w * ‖u‖ ^ 2 := by
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hw]

lemma Mode.a_smul (M : Mode H) (r : ℂ) (x : H) (h : x ∈ M.dom) (h' : r • x ∈ M.dom) :
    M.a ⟨r • x, h'⟩ = r • M.a ⟨x, h⟩ := by
  rw [← map_smul]; rfl

/-- The state `∑ₖ w k |k⟩⟨k|`. -/
def mix (ω : κ → State C Unit) (w : κ → ℝ) (h0 : ∀ k, 0 ≤ w k) (h1 : ∑ k, w k = 1) : State C κ where
  Ψ k := ((√(w k) : ℝ) : ℂ) • (ω k).Ψ ()
  inA k := C.A.dom.smul_mem _ ((ω k).inA ())
  inB k := C.B.dom.smul_mem _ ((ω k).inB ())
  norm := by
    have e : ∀ k, ‖(ω k).Ψ ()‖ ^ 2 = 1 := fun k => by
      have := (hasSum_fintype fun i : Unit => ‖(ω k).Ψ i‖ ^ 2).unique (ω k).norm
      simpa using this
    have := hasSum_fintype fun k => ‖((√(w k) : ℝ) : ℂ) • (ω k).Ψ ()‖ ^ 2
    simp only [root_sq (h0 _), e, mul_one, h1] at this ⊢
    exact this
  finA := summable_of_hasFiniteSupport (Set.toFinite _)
  finB := summable_of_hasFiniteSupport (Set.toFinite _)
  charge k := by
    obtain ⟨m, hm⟩ := (ω k).charge ()
    exact ⟨m, by rw [map_smul, hm]⟩

variable (ω : κ → State C Unit) (w : κ → ℝ) (h0 : ∀ k, 0 ≤ w k) (h1 : ∑ k, w k = 1)

lemma mix_NA : (mix ω w h0 h1).NA = ∑ k, w k * (ω k).NA := by
  rw [State.NA, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [State.NA, tsum_fintype, Fintype.sum_unique, ← root_sq (h0 k)]
  exact congrArg (fun u => ‖u‖ ^ 2) (C.A.a_smul _ _ ((ω k).inA ()) _)

lemma mix_NB : (mix ω w h0 h1).NB = ∑ k, w k * (ω k).NB := by
  rw [State.NB, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [State.NB, tsum_fintype, Fintype.sum_unique, ← root_sq (h0 k)]
  exact congrArg (fun u => ‖u‖ ^ 2) (C.B.a_smul _ _ ((ω k).inB ()) _)

lemma mix_coh : (mix ω w h0 h1).coh = ∑ k, (w k : ℂ) * (ω k).coh := by
  rw [State.coh, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [State.coh, tsum_fintype, Fintype.sum_unique]
  refine (congrArg₂ (fun u v => ⟪u, v⟫_ℂ) (C.A.a_smul _ _ ((ω k).inA ()) _) (C.B.a_smul _ _ ((ω k).inB ()) _)).trans ?_
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (h0 k)]

end Mix

/-! ### Basis states of the device -/

def dl {n : ℕ} (x0 x : Xn n) : ℂ := if x = x0 then 1 else 0

lemma dl_fin {n : ℕ} (x0 : Xn n) : (Function.support (dl x0)).Finite :=
  (Set.finite_singleton x0).subset fun x hx => by
    by_contra h; exact hx (if_neg h)

lemma tsum_dl {n : ℕ} (x0 : Xn n) (L : Xn n → ℝ) : ∑' x, L x * ‖ofFin (dl x0) (dl_fin x0) x‖ ^ 2 = L x0 := by
  rw [tsum_eq_single x0]
  · simp [dl]
  · intro x hx; simp [dl, hx]

/-- The pure state `|a⟩_A |k⟩_S |j⟩_I`. -/
def bas (n m : ℕ) (x0 : Xn n) : State (devCut n m) Unit where
  Ψ _ := ofFin (dl x0) (dl_fin x0)
  inA _ := dl_fin x0
  inB _ := dl_fin x0
  norm := by
    have h := tsum_dl x0 fun _ => 1
    simp only [one_mul] at h
    have := hasSum_fintype fun _ : Unit => ‖ofFin (dl x0) (dl_fin x0)‖ ^ 2
    rw [Fintype.sum_unique, norm_sq_L2, h] at this
    simpa only [norm_sq_L2, h] using this
  finA := summable_of_hasFiniteSupport (Set.toFinite _)
  finB := summable_of_hasFiniteSupport (Set.toFinite _)
  charge _ := ⟨x0.2.2, by
    ext x
    show (if (x.2.2 : ℤ) = x0.2.2 then dl x0 x else 0) = dl x0 x
    by_cases e : x = x0
    · rw [if_pos (by rw [e])]
    · rw [dl, if_neg e, ite_self]⟩

lemma bas_NA (n m : ℕ) (x0 : Xn n) : (bas n m x0).NA = x0.1 := by
  rw [State.NA, tsum_fintype, Fintype.sum_unique]
  exact ((ladA n).norm_a _).trans (tsum_dl x0 _)

lemma bas_NB (n m : ℕ) (x0 : Xn n) : (bas n m x0).NB = (sg n m x0.2).2 := by
  rw [State.NB, tsum_fintype, Fintype.sum_unique]
  exact ((ladB n m).norm_a _).trans (tsum_dl x0 _)

lemma bas_coh (n m : ℕ) (x0 : Xn n) : (bas n m x0).coh = 0 := by
  rw [State.coh, tsum_fintype, Fintype.sum_unique]
  refine (lp.inner_eq_tsum _ _).trans ?_
  refine (tsum_congr fun x => ?_).trans tsum_zero
  show ⟪((√((ladA n).L x + 1) : ℝ) : ℂ) * dl x0 ((ladA n).u x),
    ((√((ladB n m).L x + 1) : ℝ) : ℂ) * dl x0 ((ladB n m).u x)⟫_ℂ = 0
  by_cases e : (ladA n).u x = x0
  · have e' : (ladB n m).u x ≠ x0 := fun h => by
      have := congrArg Prod.fst (e.trans h.symm)
      simp only [ladA, ladB] at this
      omega
    rw [show dl x0 ((ladB n m).u x) = 0 from if_neg e']; simp
  · rw [show dl x0 ((ladA n).u x) = 0 from if_neg e]; simp

/-- With one quantum in the store every coherence `0 ≤ g ≤ N` is possible for `N ≤ ½`. -/
lemma tri {N g : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ N) (h2 : N ≤ 1 / 2) : Reaches 1 N N g := by
  let ω : Fin 4 → State (devCut 1 0) Unit := ![devState 1 0, bas 1 0 (1, 0, 0), bas 1 0 (0, 1, 0), bas 1 0 (0, 0, 0)]
  let w : Fin 4 → ℝ := ![2 * g, N - g, N - g, 1 - 2 * N]
  have w0 : ∀ k, 0 ≤ w k := by
    intro k; fin_cases k
    · show 0 ≤ 2 * g; linarith
    · show 0 ≤ N - g; linarith
    · show 0 ≤ N - g; linarith
    · show 0 ≤ 1 - 2 * N; linarith
  have w1 : ∑ k, w k = 1 := by
    rw [Fin.sum_univ_four]; show 2 * g + (N - g) + (N - g) + (1 - 2 * N) = 1; ring
  have s1 : sg 1 0 (1, 0) = (0, 0 + 1) := sg_m 1 0 1
  have s0 : sg 1 0 (0, 0) = (0, 0 + 0) := sg_m 1 0 0
  have dc : (devState 1 0).coh = ((1 / 2 : ℝ) : ℂ) := by
    have h := corr_amp 1
    rw [Fin.sum_univ_one, c_one] at h
    rw [dev_coh, Fin.sum_univ_one, ← h]
    norm_num
  refine ⟨Space 1, inferInstance, inferInstance, inferInstance, devCut 1 0, Fin 4, mix ω w w0 w1, ?_, ?_, ?_⟩
  · rw [mix_NA, Fin.sum_univ_four]
    show 2 * g * (devState 1 0).NA + (N - g) * (bas 1 0 (1, 0, 0)).NA + (N - g) * (bas 1 0 (0, 1, 0)).NA
      + (1 - 2 * N) * (bas 1 0 (0, 0, 0)).NA = N
    rw [dev_NA, bas_NA, bas_NA, bas_NA]; push_cast; ring
  · rw [mix_NB, Fin.sum_univ_four]
    show 2 * g * (devState 1 0).NB + (N - g) * (bas 1 0 (1, 0, 0)).NB + (N - g) * (bas 1 0 (0, 1, 0)).NB
      + (1 - 2 * N) * (bas 1 0 (0, 0, 0)).NB = N
    rw [dev_NB, bas_NB, bas_NB, bas_NB]
    simp only [s0, s1]; push_cast; ring
  · rw [mix_coh, Fin.sum_univ_four]
    show ((2 * g : ℝ) : ℂ) * (devState 1 0).coh + ((N - g : ℝ) : ℂ) * (bas 1 0 (1, 0, 0)).coh
      + ((N - g : ℝ) : ℂ) * (bas 1 0 (0, 1, 0)).coh + ((1 - 2 * N : ℝ) : ℂ) * (bas 1 0 (0, 0, 0)).coh = (g : ℂ)
    rw [dc, bas_coh, bas_coh, bas_coh]; push_cast; ring

/-! ### A beam with a Lorentzian line, `C = ½`, `b = 1`, from a store with one quantum -/

def G1 (t : ℝ) : ℂ := ((1 / 4 * Real.exp (-|t|) : ℝ) : ℂ)

lemma photons_G1 {y : ℝ} (hy : 0 < y) : photons G1 y = 1 / 2 * 1 / (1 + y) := by
  have e : ∀ t : ℝ, Real.exp (-(y * |t|)) * (G1 t).re = (fun τ => 1 / 4 * Real.exp (-(1 + y) * τ)) |t| := fun t => by
    rw [G1, Complex.ofReal_re]; simp only
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [photons]
  simp_rw [e]
  rw [integral_comp_abs (f := fun τ => 1 / 4 * Real.exp (-(1 + y) * τ)), integral_const_mul,
    integral_exp_mul_Ioi (by linarith) 0]
  have : 1 + y ≠ 0 := by positivity
  rw [mul_zero, Real.exp_zero]; field_simp; norm_num

lemma coh_G1 {y : ℝ} (hy : 0 < y) :
    (((2 * y : ℝ) : ℂ) * ∫ τ in Ioi (0 : ℝ), ((τ * Real.exp (-(y * τ)) : ℝ) : ℂ) * G1 (-τ))
      = ((y / (2 * (1 + y) ^ 2) : ℝ) : ℂ) := by
  have p : (0 : ℝ) < 1 + y := by positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1 + y) two_pos p
  have e : ∫ τ in Ioi (0 : ℝ), ((τ * Real.exp (-(y * τ)) : ℝ) : ℂ) * G1 (-τ)
      = ∫ τ in Ioi (0 : ℝ), ((1 / 4 * (τ ^ ((2 : ℝ) - 1) * Real.exp (-((1 + y) * τ))) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
    have hτ' : 0 < τ := hτ
    simp only [G1]
    rw [← Complex.ofReal_mul, abs_neg, abs_of_pos hτ', show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      show -((1 + y) * τ) = -(y * τ) + -τ by ring, Real.exp_add]
    congr 1; ring
  have g2 : Real.Gamma 2 = 1 := by norm_num
  rw [e, integral_complex_ofReal, integral_const_mul, h, ← Complex.ofReal_mul, g2]
  congr 1
  rw [show ((1 / (1 + y)) ^ (2 : ℝ) : ℝ) = (1 / (1 + y)) ^ (2 : ℕ) from Real.rpow_natCast _ 2]
  field_simp; norm_num

/-- **Example of a `Beam`.**  One quantum in the store, a Lorentzian line with peak `C = ½` and half width 1. -/
theorem beam_example : ∃ β : Beam 1, ∀ y > 0, photons β.G y = 1 / 2 * 1 / (1 + y) := by
  have cont : Continuous G1 := Complex.continuous_ofReal.comp (by fun_prop)
  refine ⟨{ G := G1
            flux := 1 / 4
            meas := cont.aestronglyMeasurable
            bound := fun t => ?_
            herm := fun t => ?_
            cut := fun y hy => ?_ }, fun y hy => photons_G1 hy⟩
  · rw [G1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : Real.exp (-|t|) ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
    linarith
  · rw [G1, G1, Complex.conj_ofReal, abs_neg]
  · rw [coh_G1 hy, photons_G1 hy]
    have p : (0 : ℝ) < 1 + y := by positivity
    refine tri (by positivity) ?_ ?_
    · rw [div_le_div_iff₀ (by positivity) p]; nlinarith
    · rw [div_le_iff₀ p]; linarith

/-! ### One quantum in the store: `b = |0⟩⟨1|`, `E = |1⟩⟨1|` -/

abbrev X2 : Type := ℕ × Fin 2

def fl (x : X2) : X2 := (x.1, Fin.rev x.2)

lemma fl_fl (x : X2) : fl (fl x) = x := by simp [fl]

def flipL : L2 X2 →ₗ[ℂ] L2 X2 where
  toFun φ := ⟨fun x => φ (fl x), memℓp_gen (((lp.memℓp φ).summable (by norm_num)).comp_injective
    (Function.LeftInverse.injective fl_fl))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma flipL_symm : flipL.IsSymmetric := by
  intro φ ψ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine Eq.trans ?_ ((Function.LeftInverse.injective fl_fl).tsum_eq (f := fun x => ⟪φ x, ψ (fl x)⟫_ℂ)
    fun x _ => ⟨fl x, fl_fl x⟩)
  refine tsum_congr fun x => ?_
  show ⟪φ (fl x), ψ x⟫_ℂ = ⟪φ (fl x), ψ (fl (fl x))⟫_ℂ
  rw [fl_fl]

def flip : L2 X2 →L[ℂ] L2 X2 := flipL_symm.toSelfAdjoint

def pr (k : Fin 2) : L2 X2 →L[ℂ] L2 X2 := coord fun x : X2 => x.2 = k

lemma pr_proj (k : Fin 2) : IsStarProjection (pr k) := coord_proj _

def low : L2 X2 →L[ℂ] L2 X2 := pr 0 * flip * pr 1

lemma low_apply (φ : L2 X2) (x : X2) : low φ x = if x.2 = 0 then φ (x.1, 1) else 0 := by
  show (if x.2 = 0 then (if (fl x).2 = 1 then φ (fl x) else 0) else 0) = _
  obtain ⟨a, k⟩ := x
  fin_cases k <;> simp [fl, Fin.rev]

lemma low_star (φ : L2 X2) (x : X2) : star low φ x = if x.2 = 1 then φ (x.1, 0) else 0 := by
  have e : star low = pr 1 * flip * pr 0 := by
    have s : star flip = flip := (flipL_symm.toSelfAdjoint).2
    rw [low, star_mul, star_mul, s, (pr_proj 0).isSelfAdjoint.star_eq,
      (pr_proj 1).isSelfAdjoint.star_eq, mul_assoc]
  rw [e]
  show (if x.2 = 1 then (if (fl x).2 = 0 then φ (fl x) else 0) else 0) = _
  obtain ⟨a, k⟩ := x
  fin_cases k <;> simp [fl, Fin.rev]

lemma star_low_low : star low * low = pr 1 := by
  ext φ x
  rw [ContinuousLinearMap.mul_apply, low_star, low_apply]
  show _ = if x.2 = 1 then φ x else 0
  obtain ⟨a, k⟩ := x
  fin_cases k <;> simp

lemma low_low_star : low * star low = pr 0 := by
  ext φ x
  rw [ContinuousLinearMap.mul_apply, low_apply, low_star]
  show _ = if x.2 = 0 then φ x else 0
  obtain ⟨a, k⟩ := x
  fin_cases k <;> simp

lemma pr_sum : ∑ k, pr k = 1 := by
  ext φ x
  rw [sum_apply, Finset.sum_eq_single x.2]
  · exact if_pos rfl
  · intro k _ hk; exact if_neg fun h => hk h.symm
  · simp

lemma pr_le : low * star low ≤ star low * low + 1 := by
  rw [star_low_low, low_low_star]
  refine le_of_re (pr_proj 0).isSelfAdjoint ((pr_proj 1).isSelfAdjoint.add (IsSelfAdjoint.one _)) fun x => ?_
  have q : ∀ k, (⟪x, pr k x⟫_ℂ).re = ‖pr k x‖ ^ 2 := fun k => by
    rw [← proj_inner (pr_proj k), ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  have h1 := proj_le pr_proj pr_sum x 0
  have h2 : (⟪x, (1 : L2 X2 →L[ℂ] L2 X2) x⟫_ℂ).re = ‖x‖ ^ 2 := by
    rw [ContinuousLinearMap.one_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  have h3 := q 0
  have h4 := q 1
  rw [ContinuousLinearMap.add_apply, inner_add_right, Complex.add_re, h2]
  show (⟪x, pr 0 x⟫_ℂ).re ≤ (⟪x, pr 1 x⟫_ℂ).re + _
  rw [h3, h4]; linarith [sq_nonneg ‖pr 1 x‖]

def ladX : Ladder X2 where
  L x := x.1
  u x := (x.1 + 1, x.2)
  d x := (x.1 - 1, x.2)
  Lu _ := rfl
  du _ := rfl
  ud x h := Prod.ext (Nat.sub_add_cancel h) rfl

/-- **Example of a `StoreCut`**: one two-level atom, `b = |0⟩⟨1|`, `E = |1⟩⟨1|`. -/
theorem store_example : ∃ C : StoreCut 1 (L2 X2), C.b ≠ 0 := by
  refine ⟨{ A := ladX.mode
            P := pr
            b := low
            E := pr 1
            P_proj := pr_proj
            P_sum := pr_sum
            A_P := fun _ => ladX.commutes _ fun _ => Iff.rfl
            A_b := fun φ => ?_
            lower := fun j k h => ?_
            E_P := fun k => ?_
            le_E := star_low_low.le
            le_E_one := ?_ }, fun h => ?_⟩
  · have hf : low (φ : L2 X2) ∈ finS X2 := by
      refine (Set.Finite.image (fun x : X2 => (x.1, (0 : Fin 2))) φ.2).subset fun x hx => ?_
      have hx' : low (φ : L2 X2) x ≠ 0 := hx
      rw [low_apply] at hx'
      by_cases e : x.2 = 0
      · rw [if_pos e] at hx'; exact ⟨(x.1, 1), hx', Prod.ext rfl e.symm⟩
      · exact absurd (if_neg e) hx'
    refine ⟨hf, ?_, ?_⟩
    · ext x
      rw [low_apply]
      refine (ladX.a_apply ⟨_, hf⟩ x).trans ?_
      rw [show ladX.mode.a φ (x.1, 1) = _ from ladX.a_apply φ (x.1, 1)]
      show ((√(x.1 + 1) : ℝ) : ℂ) * low (φ : L2 X2) (x.1 + 1, x.2) = _
      rw [low_apply]; split_ifs <;> simp [ladX]
    · ext x
      rw [low_apply]
      refine (ladX.ad_apply ⟨_, hf⟩ x).trans ?_
      rw [show ladX.mode.ad φ (x.1, 1) = _ from ladX.ad_apply φ (x.1, 1)]
      show ((√(x.1) : ℝ) : ℂ) * low (φ : L2 X2) (x.1 - 1, x.2) = _
      rw [low_apply]; split_ifs <;> simp [ladX]
  · ext φ x
    show (if x.2 = j then low (pr k φ) x else 0) = 0
    rw [low_apply]
    show (if x.2 = j then (if x.2 = 0 then (if (1 : Fin 2) = k then φ (x.1, 1) else 0) else 0) else 0) = 0
    split_ifs with a1 a2 a3
    · exact absurd (by rw [← a1, a2, ← a3]; rfl) h
    all_goals rfl
  · show _ * _ = _ * _
    ext φ x
    show (if x.2 = k then (if x.2 = 1 then φ x else 0) else 0) = if x.2 = 1 then (if x.2 = k then φ x else 0) else 0
    split_ifs <;> rfl
  · rw [← star_low_low]; exact pr_le
  · have h2 : star low * low = 0 := by
      have : low = 0 := h
      rw [this, mul_zero]
    rw [star_low_low] at h2
    have h3 := congrArg (fun T : L2 X2 →L[ℂ] L2 X2 => T (lp.single 2 ((0, 1) : X2) (1 : ℂ)) (0, 1)) h2
    have h4 : (if ((0, 1) : X2).2 = 1 then (lp.single 2 ((0, 1) : X2) (1 : ℂ) : L2 X2) (0, 1) else 0) = 0 := h3
    rw [if_pos rfl, lp.single_apply_self] at h4
    exact one_ne_zero h4

/-- **The hypotheses of `MapLemma` are met** by the same atom that hands its quantum over (`V = 1`, one input without
charge, `B = |0⟩⟨1|`). -/
theorem map_example : ∃ (R : ℤ → L2 X2 →L[ℂ] L2 X2), (∀ M, IsStarProjection (R M)) ∧
    (∀ L M, L ≠ M → R L * R M = 0) ∧ (∀ k : Fin 2, pr k = R ((k : ℕ) + 0)) ∧
    (∀ M, low * R M = R (M - 1) * low) ∧ low * star low ≤ star low * low + 1 := by
  refine ⟨fun M => coord fun x : X2 => ((x.2 : ℕ) : ℤ) = M, fun _ => coord_proj _, fun L M h => ?_, fun k => ?_,
    fun M => ?_, pr_le⟩
  · ext φ x
    rw [coord_mul, if_neg fun e => h (e.1.symm.trans e.2)]; rfl
  · ext φ x
    show (if x.2 = k then φ x else 0) = if ((x.2 : ℕ) : ℤ) = (k : ℕ) + 0 then φ x else 0
    exact if_congr ⟨fun h => by rw [h, add_zero], fun h => Fin.ext (by omega)⟩ rfl rfl
  · ext φ x
    rw [ContinuousLinearMap.mul_apply, low_apply]
    show (if x.2 = 0 then (if (((1 : Fin 2) : ℕ) : ℤ) = M then φ (x.1, 1) else 0) else 0)
      = if ((x.2 : ℕ) : ℤ) = M - 1 then low φ x else 0
    rw [low_apply]
    obtain ⟨a, k⟩ := x
    fin_cases k
    · simp; exact if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl
    · simp

end Handover
