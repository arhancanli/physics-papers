import Handover.OneCut

/-! Two operators on the store (the remark after Theorem 2); and the map from store to later mode (bounded case). -/

open scoped InnerProductSpace

noncomputable section

namespace Handover

universe u v

section StoreForm

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

lemma le_apply {S T : H →L[ℂ] H} (h : S ≤ T) (x : H) : (⟪x, S x⟫_ℂ).re ≤ (⟪x, T x⟫_ℂ).re := by
  have h1 := (ContinuousLinearMap.le_def.mp h).re_inner_nonneg_right x
  rw [ContinuousLinearMap.sub_apply, inner_sub_right, map_sub] at h1
  exact sub_nonneg.mp h1

lemma star_mul_inner (T : H →L[ℂ] H) (x : H) : (⟪x, (star T * T) x⟫_ℂ).re = ‖T x‖ ^ 2 := by
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]

lemma le_of_re {S T : H →L[ℂ] H} (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T)
    (h : ∀ x, (⟪x, S x⟫_ℂ).re ≤ (⟪x, T x⟫_ℂ).re) : S ≤ T := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def]
  refine ⟨?_, fun x => ?_⟩
  · intro x y
    exact sa_inner (hT.sub hS) x y
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, sa_inner (hT.sub hS), ContinuousLinearMap.sub_apply,
      inner_sub_right, map_sub]
    exact sub_nonneg.mpr (h x)

theorem pure_store (C : StoreCut n H) (x : H) (hA : x ∈ C.A.dom) :
    ‖⟪C.A.a ⟨x, hA⟩, C.b x⟫_ℂ‖ ≤ c n / 2 * (‖C.A.a ⟨x, hA⟩‖ ^ 2 + ((⟪x, C.E x⟫_ℂ).re + ‖x‖ ^ 2)) := by
  have hPA : ∀ k, ∃ h : C.P k x ∈ C.A.dom, C.A.a ⟨C.P k x, h⟩ = C.P k (C.A.a ⟨x, hA⟩) := fun k => by
    obtain ⟨h, e, _⟩ := C.A_P k ⟨x, hA⟩; exact ⟨h, e⟩
  choose pA eA using hPA
  set a := C.A.a ⟨x, hA⟩ with ha
  set y : Fin (n + 1) → H := fun k => C.b (C.P k x) with hy
  set β : Fin (n + 1) → ℝ := fun k => (⟪C.P k x, C.E (C.P k x)⟫_ℂ).re with hβ
  have sel : ∀ j k : Fin (n + 1), (j : ℕ) + 1 ≠ k → ⟪C.P j a, y k⟫_ℂ = 0 := fun j k h => by
    have e := congrArg (fun T : H →L[ℂ] H => T x) (C.lower j k h)
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.zero_apply] at e
    rw [sa_inner (C.P_proj j).isSelfAdjoint, hy]
    simp only
    rw [e, inner_zero_right]
  have hsum : ⟪a, C.b x⟫_ℂ = ∑ k : Fin n, ⟪C.P k.castSucc a, y k.succ⟫_ℂ := by
    rw [← ladder_sum (fun j k => ⟪C.P j a, y k⟫_ℂ) sel]
    have : C.b x = ∑ k, y k := by rw [hy, ← map_sum, sum_apply_one C.P_sum]
    rw [this, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sum_inner, sum_apply_one C.P_sum]
  have bound1 : ∀ k, ‖y k‖ ^ 2 ≤ β k := fun k => by
    have := le_apply C.le_E (C.P k x)
    rwa [star_mul_inner] at this
  have bound2 : ∀ k, ‖star C.b (C.P k x)‖ ^ 2 ≤ β k + ‖C.P k x‖ ^ 2 := fun k => by
    have h := le_apply C.le_E_one (C.P k x)
    have e := star_mul_inner (star C.b) (C.P k x)
    rw [star_star] at e
    rw [e, ContinuousLinearMap.add_apply, inner_add_right, Complex.add_re, ContinuousLinearMap.one_apply] at h
    have e2 : (⟪C.P k x, C.P k x⟫_ℂ).re = ‖C.P k x‖ ^ 2 := by
      rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    rw [e2] at h
    exact h
  have β0 : ∀ k, 0 ≤ β k := fun k => (sq_nonneg _).trans (bound1 k)
  have sβ : ∑ k, β k = (⟪x, C.E x⟫_ℂ).re := by
    have e : ∀ k, ⟪C.P k x, C.E (C.P k x)⟫_ℂ = ⟪x, C.E (C.P k x)⟫_ℂ := fun k => by
      have q := congrArg (fun T : H →L[ℂ] H => T (C.P k x)) (C.E_P k).eq
      simp only [ContinuousLinearMap.mul_apply, proj_apply (C.P_proj k)] at q
      rw [sa_inner (C.P_proj k).isSelfAdjoint, q]
    simp only [hβ, e]
    rw [← Complex.re_sum, ← inner_sum, ← map_sum, sum_apply_one C.P_sum]
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  have key := numbers n (fun k => ‖C.P k a‖ ^ 2) β (fun k => ‖C.P k x‖ ^ 2)
    (fun k => ‖⟪C.P k.castSucc a, y k.succ⟫_ℂ‖) (fun _ => sq_nonneg _) β0 (fun _ => sq_nonneg _)
    (fun k => (inner_sq_le _ _).trans (mul_le_mul_of_nonneg_left (bound1 _) (sq_nonneg _))) (fun k => ?_) one_pos
  · rw [proj_norm C.P_proj C.P_sum a, sβ, proj_norm C.P_proj C.P_sum x] at key
    refine key.trans (le_of_eq ?_); ring
  · obtain ⟨hb, _, e2⟩ := C.A_b ⟨C.P k.succ x, pA _⟩
    have e : ⟪C.P k.castSucc a, y k.succ⟫_ℂ
        = ⟪star C.b (C.P k.castSucc x), C.A.ad ⟨C.P k.succ x, pA _⟩⟫_ℂ := by
      rw [← eA, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, ← e2]
      exact C.A.adjoint ⟨_, pA _⟩ ⟨_, hb⟩
    have n1 := C.A.norm_ad ⟨C.P k.succ x, pA _⟩
    rw [eA] at n1
    calc _ = ‖⟪star C.b (C.P k.castSucc x), C.A.ad ⟨C.P k.succ x, pA _⟩⟫_ℂ‖ ^ 2 := by rw [e]
      _ ≤ _ := inner_sq_le _ _
      _ ≤ _ := by
        rw [n1, mul_comm]
        exact mul_le_mul_of_nonneg_left (bound2 _) (by positivity)

theorem one_cut_store : OneCutStore.{u, v} := by
  intro H _ _ _ n C ι Ψ inA norm finA
  have hE : Summable fun i => (⟪Ψ i, C.E (Ψ i)⟫_ℂ).re := by
    refine Summable.of_norm_bounded (norm.summable.mul_left ‖C.E‖) fun i => ?_
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have := C.E.le_opNorm (Ψ i)
    nlinarith [norm_nonneg (Ψ i)]
  have S := (finA.hasSum.add (hE.hasSum.add norm)).mul_left (c n / 2)
  refine (tsum_of_norm_bounded S fun i => pure_store C (Ψ i) (inA i)).trans (le_of_eq ?_)
  ring

end StoreForm

section Map

/-- **The map, bounded case.** -/
theorem map_lemma : MapLemma.{u, v} := by
  intro S _ _ _ T _ _ _ n P R μ _ V κ B hP hR hRR hV hVP hB hBB b E
  have hVP' : ∀ m k, P k ∘L (V m).adjoint = (V m).adjoint ∘L R ((k : ℕ) + κ m) := fun m k => by
    have h := congrArg ContinuousLinearMap.adjoint (hVP m k)
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at h
    rwa [← ContinuousLinearMap.star_eq_adjoint (P k), (hP k).isSelfAdjoint.star_eq,
      ← ContinuousLinearMap.star_eq_adjoint (R _), (hR _).isSelfAdjoint.star_eq] at h
  have hBR : ∀ M, Commute (R M) (star B * B) := fun M => by
    have h1 : R M * star B = star B * R (M - 1) := by
      have h := congrArg star (hB M)
      rwa [star_mul, star_mul, (hR _).isSelfAdjoint.star_eq, (hR _).isSelfAdjoint.star_eq] at h
    show R M * (star B * B) = star B * B * R M
    rw [← mul_assoc, h1, mul_assoc, ← hB, mul_assoc]
  have bx : ∀ x, b x = ∑ m, (V m).adjoint (B (V m x)) := fun x => by
    simp only [b, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]
  have Ex : ∀ x, E x = ∑ m, (V m).adjoint ((star B * B) (V m x)) := fun x => by
    simp only [E, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]
  have Vn : ∀ x y : S, ∑ m, ⟪V m x, V m y⟫_ℂ = ⟪x, y⟫_ℂ := fun x y => by
    have h := congrArg (fun T : S →L[ℂ] S => ⟪x, T y⟫_ℂ) hV
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, inner_sum,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.one_apply] at h
    exact h
  -- the inequality of Kadison and Schwarz, for `Y = B` and for `Y = B†`
  have KS : ∀ (Y : T →L[ℂ] T) (x : S),
      ‖∑ m, (V m).adjoint (Y (V m x))‖ ^ 2 ≤ ∑ m, ‖Y (V m x)‖ ^ 2 := fun Y x => by
    set z := ∑ m, (V m).adjoint (Y (V m x)) with hz
    have h0 : 0 ≤ ∑ m, ‖Y (V m x) - V m z‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have e : ∀ m, ‖Y (V m x) - V m z‖ ^ 2
        = ‖Y (V m x)‖ ^ 2 - 2 * (⟪(V m).adjoint (Y (V m x)), z⟫_ℂ).re + (⟪V m z, V m z⟫_ℂ).re := fun m => by
      rw [@norm_sub_sq ℂ, ContinuousLinearMap.adjoint_inner_left, ← RCLike.re_eq_complex_re,
        inner_self_eq_norm_sq]
    simp_rw [e] at h0
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.re_sum, ← Complex.re_sum,
      ← sum_inner, ← hz, Vn, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at h0
    linarith
  have Esa : IsSelfAdjoint E := by
    refine isSelfAdjoint_sum _ fun m _ => ?_
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      star_mul, star_star]
    rfl
  have Ere : ∀ x, (⟪x, E x⟫_ℂ).re = ∑ m, ‖B (V m x)‖ ^ 2 := fun x => by
    rw [Ex, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, star_mul_inner]
  have bstar : ∀ x, star b x = ∑ m, (V m).adjoint (star B (V m x)) := fun x => by
    have : star b = ∑ m, (V m).adjoint ∘L star B ∘L V m := by
      simp only [b, star_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.star_eq_adjoint]
      rfl
    rw [this]; simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]
  refine ⟨fun j k h => ?_, fun k => ?_, ?_, ?_⟩
  · simp only [b]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun m _ => ?_
    have e : P j * ((V m).adjoint ∘L B ∘L V m) * P k
        = (V m).adjoint ∘L (R ((j : ℕ) + κ m) * R ((k : ℕ) + κ m - 1)) ∘L B ∘L V m := by
      calc P j * ((V m).adjoint ∘L B ∘L V m) * P k
          = (P j ∘L (V m).adjoint) ∘L B ∘L (V m ∘L P k) := rfl
        _ = (V m).adjoint ∘L R ((j : ℕ) + κ m) ∘L (B * R ((k : ℕ) + κ m)) ∘L V m := by rw [hVP', hVP]; rfl
        _ = _ := by rw [hB]; rfl
    rw [e, hRR _ _ (by omega)]
    ext x; simp
  · show P k * E = E * P k
    simp only [E]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    calc P k * ((V m).adjoint ∘L (star B * B) ∘L V m)
        = (P k ∘L (V m).adjoint) ∘L (star B * B) ∘L V m := rfl
      _ = (V m).adjoint ∘L (R ((k : ℕ) + κ m) * (star B * B)) ∘L V m := by rw [hVP']; rfl
      _ = (V m).adjoint ∘L (star B * B) ∘L (R ((k : ℕ) + κ m) ∘L V m) := by rw [(hBR _).eq]; rfl
      _ = (V m).adjoint ∘L (star B * B) ∘L (V m ∘L P k) := by rw [hVP]
      _ = _ := rfl
  · refine le_of_re (IsSelfAdjoint.star_mul_self b) Esa fun x => ?_
    rw [star_mul_inner, Ere, bx]; exact KS B x
  · have sa : IsSelfAdjoint (b * star b) := IsSelfAdjoint.mul_star_self b
    refine le_of_re sa (Esa.add (IsSelfAdjoint.one _)) fun x => ?_
    have h1 : (⟪x, (b * star b) x⟫_ℂ).re = ‖star b x‖ ^ 2 := by
      have := star_mul_inner (star b) x; rwa [star_star] at this
    rw [h1, bstar, ContinuousLinearMap.add_apply, inner_add_right, Complex.add_re, Ere,
      ContinuousLinearMap.one_apply, ← Vn, Complex.re_sum, ← Finset.sum_add_distrib]
    refine (KS (star B) x).trans (Finset.sum_le_sum fun m _ => ?_)
    have h := le_apply hBB (V m x)
    have e := star_mul_inner (star B) (V m x)
    rw [star_star] at e
    rwa [e, ContinuousLinearMap.add_apply, inner_add_right, Complex.add_re, ContinuousLinearMap.one_apply,
      star_mul_inner] at h

end Map

end Handover
