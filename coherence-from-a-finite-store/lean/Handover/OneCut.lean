import Handover.Numbers

/-! Theorem 2 for one cut. -/

open scoped InnerProductSpace

noncomputable section

namespace Handover

universe u v

section Tools

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma Mode.norm_ad (M : Mode H) (x : M.dom) : ‖M.ad x‖ ^ 2 = ‖M.a x‖ ^ 2 + ‖(x : H)‖ ^ 2 := by
  have h := congrArg Complex.re (M.ccr x x)
  rw [Complex.add_re] at h
  simpa only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] using h

lemma Mode.a_congr (M : Mode H) {x y : H} (e : x = y) (hx : x ∈ M.dom) (hy : y ∈ M.dom) :
    M.a ⟨x, hx⟩ = M.a ⟨y, hy⟩ := by subst e; rfl

lemma Mode.ad_congr (M : Mode H) {x y : H} (e : x = y) (hx : x ∈ M.dom) (hy : y ∈ M.dom) :
    M.ad ⟨x, hx⟩ = M.ad ⟨y, hy⟩ := by subst e; rfl

/-- A double sum with entries only at `j + 1 = k`. -/
lemma ladder_sum {n : ℕ} {E : Type*} [AddCommMonoid E] (F : Fin (n + 1) → Fin (n + 1) → E)
    (h : ∀ j k : Fin (n + 1), (j : ℕ) + 1 ≠ k → F j k = 0) :
    ∑ k, ∑ j, F j k = ∑ k : Fin n, F k.castSucc k.succ := by
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ => h j 0 (by simp), zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_eq_single k.castSucc (fun j _ hj => h j _ fun e => hj ?_) (by simp)
  ext; simpa using e

variable [CompleteSpace H]

lemma sa_inner {p : H →L[ℂ] H} (hp : IsSelfAdjoint p) (x y : H) : ⟪p x, y⟫_ℂ = ⟪x, p y⟫_ℂ := by
  have h := ContinuousLinearMap.adjoint_inner_right p x y
  rw [← ContinuousLinearMap.star_eq_adjoint, hp.star_eq] at h
  exact h.symm

lemma proj_apply {p : H →L[ℂ] H} (hp : IsStarProjection p) (x : H) : p (p x) = p x := by
  have := congrArg (fun T : H →L[ℂ] H => T x) hp.isIdempotentElem.eq
  simpa using this

lemma proj_inner {p : H →L[ℂ] H} (hp : IsStarProjection p) (x : H) : ⟪p x, p x⟫_ℂ = ⟪x, p x⟫_ℂ := by
  rw [sa_inner hp.isSelfAdjoint, proj_apply hp]

lemma sum_apply_one {κ : Type*} [Fintype κ] {P : κ → H →L[ℂ] H} (h : ∑ k, P k = 1) (x : H) :
    ∑ k, P k x = x := by
  have := congrArg (fun T : H →L[ℂ] H => T x) h
  simpa using this

/-- `∑ₖ ‖P k x‖² = ‖x‖²`. -/
lemma proj_norm {κ : Type*} [Fintype κ] {P : κ → H →L[ℂ] H} (hP : ∀ k, IsStarProjection (P k))
    (h : ∑ k, P k = 1) (x : H) : ∑ k, ‖P k x‖ ^ 2 = ‖x‖ ^ 2 := by
  have e : ∀ k, ‖P k x‖ ^ 2 = (⟪x, P k x⟫_ℂ).re := fun k => by
    rw [← proj_inner (hP k), ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  simp_rw [e]
  rw [← Complex.re_sum, ← inner_sum, sum_apply_one h, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]

lemma proj_le {κ : Type*} [Fintype κ] {P : κ → H →L[ℂ] H} (hP : ∀ k, IsStarProjection (P k))
    (h : ∑ k, P k = 1) (x : H) (k : κ) : ‖P k x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [← proj_norm hP h x]
  exact Finset.single_le_sum (f := fun k => ‖P k x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)

lemma inner_sq_le (x y : H) : ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm x y) 2

end Tools

section Charge

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} (C : Cut n H)
include C

lemma Cut.P_mul (i j : Fin (n + 1)) : C.P i * C.P j = if i = j then C.P i else 0 := by
  split_ifs with h
  · subst h; exact (C.P_proj i).isIdempotentElem.eq
  · exact C.P_orth i j h

lemma Cut.Q_mul (l m : ℤ) : C.Q l * C.Q m = if l = m then C.Q l else 0 := by
  split_ifs with h
  · subst h; exact (C.Q_proj l).isIdempotentElem.eq
  · exact C.Q_orth l m h

/-- A definite number in the store and a definite charge of the inputs fix the total charge. -/
lemma Cut.PQ_total (j : Fin (n + 1)) (m M : ℤ) (h : ((j : ℕ) : ℤ) + m ≠ M) :
    C.P j * C.Q m * total C.P C.Q M = 0 := by
  rw [total, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mul_assoc, ← mul_assoc (C.Q m), ← (C.P_Q i m).eq, mul_assoc (C.P i), ← mul_assoc (C.P j), C.P_mul, C.Q_mul]
  split_ifs with h1 h2
  · subst h1; exact absurd (by omega) h
  all_goals simp

lemma Cut.total_star (M : ℤ) : IsSelfAdjoint (total C.P C.Q M) := by
  rw [total]
  refine isSelfAdjoint_sum _ fun k _ => ?_
  exact ((C.P_proj k).isSelfAdjoint.commute_iff (C.Q_proj _).isSelfAdjoint).mp (C.P_Q k _)

lemma Cut.total_orth (L M : ℤ) (h : L ≠ M) : total C.P C.Q L * total C.P C.Q M = 0 := by
  conv_lhs => rw [total]
  rw [Finset.sum_mul]
  exact Finset.sum_eq_zero fun j _ => C.PQ_total j _ M (by omega)

/-- On a vector with the definite charge `m` of the inputs, `P k` is the projection on the total charge `k + m`. -/
lemma Cut.total_eq {x : H} {m : ℤ} (hx : C.Q m x = x) (k : Fin (n + 1)) :
    total C.P C.Q ((k : ℕ) + m) x = C.P k x := by
  rw [total, ContinuousLinearMap.sum_apply]
  have e : ∀ l, C.Q l x = if l = m then x else 0 := fun l => by
    have := congrArg (fun T : H →L[ℂ] H => T x) (C.Q_mul l m)
    simp only [ContinuousLinearMap.mul_apply, hx] at this
    rw [this]; split_ifs with h
    · subst h; exact hx
    · rfl
  rw [Finset.sum_eq_single k]
  · rw [ContinuousLinearMap.mul_apply, e, if_pos (by omega)]
  · intro j _ hj
    have : ((j : ℕ) : ℤ) ≠ (k : ℕ) := fun h => hj (Fin.ext (by exact_mod_cast h))
    rw [ContinuousLinearMap.mul_apply, e, if_neg (by omega), map_zero]
  · simp

end Charge

section Pure

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

/-- The inequality for one vector with a definite charge of the inputs. -/
theorem pure_cut (C : Cut n H) (x : H) (hA : x ∈ C.A.dom) (hB : x ∈ C.B.dom) {m : ℤ} (hm : C.Q m x = x)
    {t : ℝ} (ht : 0 < t) : ‖⟪C.A.a ⟨x, hA⟩, C.B.a ⟨x, hB⟩⟫_ℂ‖ ≤ c n / 2 *
      (t * (‖C.A.a ⟨x, hA⟩‖ ^ 2 + rr n fun k => ‖C.P k x‖ ^ 2)
        + (‖C.B.a ⟨x, hB⟩‖ ^ 2 + ‖x‖ ^ 2 - rr n fun k => ‖C.P k x‖ ^ 2) / t) := by
  have hPA : ∀ k, ∃ h : C.P k x ∈ C.A.dom, C.A.a ⟨C.P k x, h⟩ = C.P k (C.A.a ⟨x, hA⟩) := fun k => by
    obtain ⟨h, e, _⟩ := C.A_P k ⟨x, hA⟩; exact ⟨h, e⟩
  have hPB : ∀ k : Fin (n + 1), ∃ h : C.P k x ∈ C.B.dom,
      C.B.a ⟨C.P k x, h⟩ = total C.P C.Q ((k : ℕ) + m - 1) (C.B.a ⟨x, hB⟩) := fun k => by
    obtain ⟨h, e⟩ := C.charge ((k : ℕ) + m) ⟨x, hB⟩
    have q : total C.P C.Q ((k : ℕ) + m) x = C.P k x := C.total_eq hm k
    have h' : C.P k x ∈ C.B.dom := q ▸ h
    exact ⟨h', (C.B.a_congr q.symm h' h).trans e⟩
  choose pA eA using hPA
  choose pB eB using hPB
  have hQ : C.Q m (C.A.a ⟨x, hA⟩) = C.A.a ⟨x, hA⟩ := by
    obtain ⟨h, e, _⟩ := C.A_Q m ⟨x, hA⟩
    exact e.symm.trans (C.A.a_congr hm h hA)
  have hBx : C.B.a ⟨x, hB⟩ = ∑ k, C.B.a ⟨C.P k x, pB k⟩ := by
    rw [← map_sum]; congr 1; ext
    rw [AddSubmonoidClass.coe_finset_sum]; exact (sum_apply_one C.P_sum x).symm
  set a := C.A.a ⟨x, hA⟩ with ha
  set w := C.B.a ⟨x, hB⟩ with hw
  set y : Fin (n + 1) → H := fun k => C.B.a ⟨C.P k x, pB k⟩ with hy
  -- only the step from `k + 1` to `k` contributes
  have sel : ∀ j k : Fin (n + 1), (j : ℕ) + 1 ≠ k → ⟪C.P j a, y k⟫_ℂ = 0 := fun j k h => by
    have e : C.P j (C.Q m (total C.P C.Q ((k : ℕ) + m - 1) w)) = 0 := by
      have := congrArg (fun T : H →L[ℂ] H => T w) (C.PQ_total j m ((k : ℕ) + m - 1) (by omega))
      simpa using this
    have e' : C.Q m (C.P j (total C.P C.Q ((k : ℕ) + m - 1) w)) = 0 := by
      rw [← e]
      have := congrArg (fun T : H →L[ℂ] H => T (total C.P C.Q ((k : ℕ) + m - 1) w)) (C.P_Q j m).eq
      simpa using this.symm
    rw [sa_inner (C.P_proj j).isSelfAdjoint]
    conv_lhs => rw [← hQ]
    rw [sa_inner (C.Q_proj m).isSelfAdjoint]
    show ⟪a, C.Q m (C.P j (y k))⟫_ℂ = 0
    rw [show y k = total C.P C.Q ((k : ℕ) + m - 1) w from eB k, e', inner_zero_right]
  have hsum : ⟪a, w⟫_ℂ = ∑ k : Fin n, ⟪C.P k.castSucc a, y k.succ⟫_ℂ := by
    rw [← ladder_sum (fun j k => ⟪C.P j a, y k⟫_ℂ) sel, hBx, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sum_inner, sum_apply_one C.P_sum]
  -- photon numbers
  have hα : ∑ k, ‖C.P k a‖ ^ 2 = ‖a‖ ^ 2 := proj_norm C.P_proj C.P_sum a
  have hβ : ∑ k, ‖y k‖ ^ 2 = ‖w‖ ^ 2 := by
    have orth : ∀ j k, j ≠ k → ⟪y j, y k⟫_ℂ = 0 := fun j k h => by
      have h' : ((j : ℕ) : ℤ) ≠ (k : ℕ) := fun e => h (Fin.ext (by exact_mod_cast e))
      rw [show y j = _ from eB j, show y k = _ from eB k, sa_inner (C.total_star _)]
      have := congrArg (fun T : H →L[ℂ] H => T w) (C.total_orth ((j : ℕ) + m - 1) ((k : ℕ) + m - 1) (by omega))
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.zero_apply] at this
      rw [this, inner_zero_right]
    have : (⟪w, w⟫_ℂ).re = ∑ k, (⟪y k, y k⟫_ℂ).re := by
      rw [hBx, sum_inner, ← Complex.re_sum]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      rw [inner_sum]
      exact Finset.sum_eq_single j (fun k _ h => orth j k h.symm) (by simp)
    simpa only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] using this.symm
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  have key := numbers n (fun k => ‖C.P k a‖ ^ 2) (fun k => ‖y k‖ ^ 2) (fun k => ‖C.P k x‖ ^ 2)
    (fun k => ‖⟪C.P k.castSucc a, y k.succ⟫_ℂ‖) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun _ => sq_nonneg _) (fun k => inner_sq_le _ _) (fun k => ?_) ht
  · rwa [hα, hβ, proj_norm C.P_proj C.P_sum x] at key
  · have e : ⟪C.P k.castSucc a, y k.succ⟫_ℂ
        = ⟪C.B.ad ⟨C.P k.castSucc x, pB _⟩, C.A.ad ⟨C.P k.succ x, pA _⟩⟫_ℂ := by
      rw [← C.A_B _ _ (pA _) (pB _) (pA _) (pB _), eA]
    have n1 := C.A.norm_ad ⟨C.P k.succ x, pA _⟩
    have n2 := C.B.norm_ad ⟨C.P k.castSucc x, pB _⟩
    rw [eA] at n1
    calc _ = ‖⟪C.B.ad ⟨C.P k.castSucc x, pB _⟩, C.A.ad ⟨C.P k.succ x, pA _⟩⟫_ℂ‖ ^ 2 := by rw [e]
      _ ≤ _ := inner_sq_le _ _
      _ = _ := by rw [n1, n2, mul_comm]

end Pure

section Mixed

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {ι : Type v}

lemma hasSum_q {P : Fin (n + 1) → H →L[ℂ] H} (hP : ∀ k, IsStarProjection (P k)) (h : ∑ k, P k = 1) {Ψ : ι → H}
    (hΨ : HasSum (fun i => ‖Ψ i‖ ^ 2) 1) (k : Fin (n + 1)) :
    HasSum (fun i => ‖P k (Ψ i)‖ ^ 2) (∑' i, ‖P k (Ψ i)‖ ^ 2) :=
  (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => proj_le hP h (Ψ i) k) hΨ.summable).hasSum

lemma hasSum_rr {q : ι → Fin (n + 1) → ℝ} {Q : Fin (n + 1) → ℝ} (h : ∀ k, HasSum (fun i => q i k) (Q k)) :
    HasSum (fun i => rr n (q i)) (rr n Q) := by
  refine HasSum.div_const (hasSum_sum fun k _ => ?_) _
  exact ((h k.succ).mul_right _).div_const _

lemma sum_q_one {P : Fin (n + 1) → H →L[ℂ] H} (hP : ∀ k, IsStarProjection (P k)) (h : ∑ k, P k = 1) {Ψ : ι → H}
    (hΨ : HasSum (fun i => ‖Ψ i‖ ^ 2) 1) : ∑ k, ∑' i, ‖P k (Ψ i)‖ ^ 2 = 1 := by
  have a := hasSum_sum (s := Finset.univ) fun k _ => hasSum_q hP h hΨ k
  simp only [proj_norm hP h] at a
  exact a.unique hΨ

/-- **Theorem 2.** -/
theorem one_cut : OneCut.{u, v} := by
  intro H _ _ _ n C ι ω
  have hq := fun k => hasSum_q C.P_proj C.P_sum ω.norm k
  have er : ω.r = rr n ω.q := rfl
  have q0 : ∀ k, 0 ≤ ω.q k := fun k => tsum_nonneg fun _ => sq_nonneg _
  have r0 : 0 ≤ ω.r := er ▸ rr_nonneg n _ q0
  have r1 : ω.r ≤ 1 := by
    rw [er, ← sum_q_one C.P_proj C.P_sum ω.norm]; exact rr_le n _ q0
  have a0 : 0 ≤ ω.NA := tsum_nonneg fun _ => sq_nonneg _
  have b0 : 0 ≤ ω.NB := tsum_nonneg fun _ => sq_nonneg _
  refine ⟨r0, r1, best_t (norm_nonneg _) (c_nonneg n) (by linarith) (by linarith) fun t ht => ?_, ?_⟩
  · have hr : HasSum (fun i => rr n fun k => ‖C.P k (ω.Ψ i)‖ ^ 2) ω.r := hasSum_rr hq
    have S := (((ω.finA.hasSum.add hr).mul_left t).add
      (((ω.finB.hasSum.add ω.norm).sub hr).div_const t)).mul_left (c n / 2)
    refine tsum_of_norm_bounded S fun i => ?_
    obtain ⟨m, hm⟩ := ω.charge i
    exact pure_cut C (ω.Ψ i) (ω.inA i) (ω.inB i) hm ht
  · refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩) (c_nonneg n)
    nlinarith [sq_nonneg ((ω.NA + ω.r) - (ω.NB + 1 - ω.r))]

end Mixed

end Handover
