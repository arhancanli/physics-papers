import PairOrder.Local

/-!
# Two separate groups of sites: the weights of the whole are the convolution of the weights of the parts
-/

open Finset

namespace PairOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

section Degree

variable {c : Λ × Bool → H →L[ℂ] H} {vac : H}

/-- The states with `n` electrons on the sites of `c`. -/
noncomputable def deg (c : Λ × Bool → H →L[ℂ] H) (vac : H) (n : ℕ) : Submodule ℂ H :=
  Submodule.span ℂ {v | ∃ l : List (Λ × Bool), l.length = n ∧ word c vac l = v}

omit [Fintype Λ] [DecidableEq Λ] in
theorem deg_zero {v : H} (hv : v ∈ deg c vac 0) : ∃ a : ℂ, v = a • vac := by
  have : deg c vac 0 = Submodule.span ℂ {vac} := by
    unfold deg
    congr 1
    ext v
    constructor
    · rintro ⟨l, hl, rfl⟩; rw [List.length_eq_zero_iff.mp hl]; rfl
    · rintro rfl; exact ⟨[], rfl, rfl⟩
  rw [this, Submodule.mem_span_singleton] at hv
  obtain ⟨a, ha⟩ := hv
  exact ⟨a, ha.symm⟩

omit [Fintype Λ] [DecidableEq Λ] in
theorem deg_star {n : ℕ} {v : H} (hv : v ∈ deg c vac n) (i) : star (c i) v ∈ deg c vac (n + 1) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l, hl, rfl⟩ := hv
    exact Submodule.subset_span ⟨i :: l, by simp [hl], rfl⟩
  | zero => simp
  | add v w _ _ hv hw => rw [map_add]; exact Submodule.add_mem _ hv hw
  | smul r v _ hv => rw [map_smul]; exact Submodule.smul_mem _ r hv

variable (he : Electrons c vac)
include he

omit [Fintype Λ] in
theorem deg_c_zero {v : H} (hv : v ∈ deg c vac 0) (i) : c i v = 0 := by
  obtain ⟨a, rfl⟩ := deg_zero hv
  rw [map_smul, he.vac_zero, smul_zero]

omit [Fintype Λ] in
theorem deg_c {n : ℕ} {v : H} (hv : v ∈ deg c vac (n + 1)) (i) : c i v ∈ deg c vac n := by
  have key : ∀ (l : List (Λ × Bool)) (j), c i (word c vac (j :: l)) ∈ deg c vac l.length := by
    intro l
    induction l with
    | nil =>
      intro j
      change c i (star (c j) vac) ∈ _
      rw [he.c_star_apply, he.vac_zero, map_zero, sub_zero]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], rfl, rfl⟩)
    | cons m l ih =>
      intro j
      change c i (star (c j) (word c vac (m :: l))) ∈ _
      rw [he.c_star_apply]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m :: l, rfl, rfl⟩))
        (deg_star (ih m) j)
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨l, hl, rfl⟩ := hv
    cases l with
    | nil => simp at hl
    | cons j l =>
      have := key l j
      rwa [show l.length = n by simpa using hl] at this
  | zero => simp
  | add v w _ _ hv hw => rw [map_add]; exact Submodule.add_mem _ hv hw
  | smul r v _ hv => rw [map_smul]; exact Submodule.smul_mem _ r hv

omit [Fintype Λ] in
theorem deg_empt {n : ℕ} {v : H} (hv : v ∈ deg c vac n) (i) : (1 - occ c i) v ∈ deg c vac n := by
  change v - star (c i) (c i v) ∈ _
  refine Submodule.sub_mem _ hv ?_
  cases n with
  | zero => rw [deg_c_zero he hv, map_zero]; exact Submodule.zero_mem _
  | succ n => exact deg_star (deg_c he hv i) i

omit [Fintype Λ] in
theorem deg_put {n : ℕ} {v : H} (hv : v ∈ deg c vac n) (i) : put c i v ∈ deg c vac (n + 1) :=
  deg_star (deg_empt he hv _) i

theorem star_put_apply (i) (v : H) : star (put c i) v = (1 - occ c (i.1, !i.2)) (c i v) := by
  rw [put, star_mul, star_star, star_sub, star_one, Electrons.star_occ]; rfl

theorem deg_star_put {n : ℕ} {v : H} (hv : v ∈ deg c vac (n + 1)) (i) :
    star (put c i) v ∈ deg c vac n := by
  rw [star_put_apply he]; exact deg_empt he (deg_c he hv i) _

theorem deg_star_put_zero {v : H} (hv : v ∈ deg c vac 0) (i) : star (put c i) v = 0 := by
  rw [star_put_apply he, deg_c_zero he hv, map_zero]

theorem star_localCreator_apply (g : Λ → Λ → ℂ) (v : H) : star (localCreator c g) v
    = (√2)⁻¹ • ∑ p : Λ × Λ, star (g p.1 p.2) • star (put c (p.2, false)) (star (put c (p.1, true)) v) := by
  rw [localCreator, star_smul, star_trivial, star_sum, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [star_smul, pairPut, star_mul]; rfl

theorem deg_localCreator (g : Λ → Λ → ℂ) {n : ℕ} {v : H} (hv : v ∈ deg c vac n) :
    localCreator c g v ∈ deg c vac (n + 2) := by
  rw [localCreator, real_smul_clm, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ => ?_)
  rw [ContinuousLinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  have h := deg_put he (deg_put he hv (p.2, false)) (p.1, true)
  exact h

theorem deg_star_localCreator (g : Λ → Λ → ℂ) {n : ℕ} {v : H} (hv : v ∈ deg c vac (n + 2)) :
    star (localCreator c g) v ∈ deg c vac n := by
  rw [star_localCreator_apply he, ← Complex.coe_smul]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ => ?_)
  have h := deg_star_put he (deg_star_put he hv (p.1, true)) (p.2, false)
  exact Submodule.smul_mem _ _ h

theorem deg_star_localCreator_zero (g : Λ → Λ → ℂ) {v : H} (hv : v ∈ deg c vac 0) :
    star (localCreator c g) v = 0 := by
  rw [star_localCreator_apply he]
  simp [deg_star_put_zero he hv]

theorem deg_pow (g : Λ → Λ → ℂ) (a : ℕ) : (localCreator c g ^ a) vac ∈ deg c vac (2 * a) := by
  induction a with
  | zero => exact Submodule.subset_span ⟨[], rfl, rfl⟩
  | succ a ih => rw [pow_succ']; exact deg_localCreator he g ih

/-- Taking out as many pairs as there are leaves a multiple of the vacuum. -/
theorem star_pow_pow (g : Λ → Λ → ℂ) (a : ℕ) :
    ∃ z : ℂ, (star (localCreator c g) ^ a) ((localCreator c g ^ a) vac) = z • vac := by
  have h : ∀ (a n : ℕ) (v : H), v ∈ deg c vac (n + 2 * a) →
      (star (localCreator c g) ^ a) v ∈ deg c vac n := by
    intro a
    induction a with
    | zero => intro n v hv; simpa using hv
    | succ a ih =>
      intro n v hv
      rw [pow_succ]
      exact ih n _ (deg_star_localCreator he g (by rw [show n + 2 * a + 2 = n + 2 * (a + 1) by ring]; exact hv))
  exact deg_zero (h a 0 _ (by rw [zero_add]; exact deg_pow he g a))

/-- Taking out more pairs than there are gives zero. -/
theorem star_pow_pow_zero (g : Λ → Λ → ℂ) {a b : ℕ} (h : b < a) :
    (star (localCreator c g) ^ a) ((localCreator c g ^ b) vac) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  obtain ⟨z, hz⟩ := star_pow_pow he g b
  rw [show b + d + 1 = d + 1 + b by ring, pow_add, ContinuousLinearMap.mul_apply, hz, map_smul, pow_succ,
    ContinuousLinearMap.mul_apply, deg_star_localCreator_zero he g
      (Submodule.subset_span ⟨[], rfl, rfl⟩ : vac ∈ deg c vac 0), map_zero, smul_zero]

end Degree

/-- The convolution rule for two commuting pair creators, the first of which counts its pairs. -/
theorem weight_add {T R : H →L[ℂ] H} {vac : H} (hv : ‖vac‖ = 1) (hTR : Commute T R)
    (hsTR : Commute (star T) R) (h1 : ∀ a, ∃ z : ℂ, (star T ^ a) ((T ^ a) vac) = z • vac)
    (h0 : ∀ a b, b < a → (star T ^ a) ((T ^ b) vac) = 0) (k : ℕ) :
    weight (T + R) vac k = ∑ p ∈ antidiagonal k, weight T vac p.1 * weight R vac p.2 := by
  have adj : ∀ (a : ℕ) (u v : H), inner ℂ ((T ^ a) u) v = inner ℂ u ((star T ^ a) v) := by
    intro a u v
    rw [← star_pow, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have move : ∀ (a b d : ℕ), (star T ^ a) ((T ^ b) ((R ^ d) vac))
      = (R ^ d) ((star T ^ a) ((T ^ b) vac)) := by
    intro a b d
    have e1 : Commute (star T ^ a * T ^ b) (R ^ d) :=
      (hsTR.pow_pow a d).mul_left (hTR.pow_pow b d)
    have := congrArg (fun X : H →L[ℂ] H => X vac) e1.eq
    exact this
  -- orthogonality of different pair numbers in the first group
  have orth : ∀ a b d e, b < a →
      inner ℂ ((T ^ a) ((R ^ d) vac)) ((T ^ b) ((R ^ e) vac)) = 0 := by
    intro a b d e hab
    rw [adj, move, h0 a b hab, map_zero, inner_zero_right]
  have nsq : ∀ a d, ‖(T ^ a) ((R ^ d) vac)‖ ^ 2 = ‖(T ^ a) vac‖ ^ 2 * ‖(R ^ d) vac‖ ^ 2 := by
    intro a d
    obtain ⟨z, hz⟩ := h1 a
    have e1 : ((‖(T ^ a) vac‖ ^ 2 : ℝ) : ℂ) = z := by
      have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((T ^ a) vac)
      rw [adj, hz, inner_smul_right, inner_self_eq_norm_sq_to_K, hv] at this
      push_cast
      simpa using this.symm
    have e2 : ((‖(T ^ a) ((R ^ d) vac)‖ ^ 2 : ℝ) : ℂ) = z * ((‖(R ^ d) vac‖ ^ 2 : ℝ) : ℂ) := by
      have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((T ^ a) ((R ^ d) vac))
      rw [adj, move, hz, map_smul, inner_smul_right, inner_self_eq_norm_sq_to_K] at this
      rw [Complex.ofReal_pow, Complex.ofReal_pow]
      exact this.symm
    rw [← e1] at e2
    exact_mod_cast e2
  set f : ℕ × ℕ → H := fun p => ((p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹) •
    (T ^ p.1) ((R ^ p.2) vac) with hf
  have e1 : pairState (T + R) vac k = ∑ p ∈ antidiagonal k, f p := by
    rw [pairState, hTR.add_pow', ContinuousLinearMap.sum_apply, smul_sum]
    refine sum_congr rfl fun p hp => ?_
    have hk := mem_antidiagonal.mp hp
    have hc : ((k.choose p.1 : ℕ) : ℝ) * (p.1.factorial : ℝ) * (p.2.factorial : ℝ) = (k.factorial : ℝ) := by
      rw [← hk, Nat.choose_symm_add]; exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
    have n1 : (p.1.factorial : ℝ) ≠ 0 := by exact_mod_cast p.1.factorial_ne_zero
    have n2 : (p.2.factorial : ℝ) ≠ 0 := by exact_mod_cast p.2.factorial_ne_zero
    have n3 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have n4 : ((k.choose p.1 : ℕ) : ℝ) ≠ 0 := by
      intro h; rw [h, zero_mul, zero_mul] at hc; exact n3 hc.symm
    have q : ((k.factorial : ℝ)⁻¹) * ((k.choose p.1 : ℕ) : ℝ) = (p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹ := by
      rw [← hc]; field_simp
    rw [← Nat.cast_smul_eq_nsmul ℝ, ContinuousLinearMap.smul_apply, smul_smul, q]
    rfl
  have e2 : ∀ p, ‖f p‖ ^ 2 = weight T vac p.1 * weight R vac p.2 := by
    intro p
    simp only [hf, weight, pairState, norm_smul, norm_mul, mul_pow, nsq]
    ring
  have e3 : ∀ p ∈ antidiagonal k, ∀ q ∈ antidiagonal k, p ≠ q → inner ℂ (f p) (f q) = 0 := by
    intro p hp q hq hpq
    have h1 := mem_antidiagonal.mp hp
    have h2 := mem_antidiagonal.mp hq
    have z : inner ℂ ((T ^ p.1) ((R ^ p.2) vac)) ((T ^ q.1) ((R ^ q.2) vac)) = 0 := by
      rcases lt_trichotomy p.1 q.1 with h | h | h
      · rw [← inner_conj_symm, orth _ _ _ _ h, map_zero]
      · exact absurd (Prod.ext h (by omega)) hpq
      · exact orth _ _ _ _ h
    simp only [hf]
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right, z, mul_zero, mul_zero]
  rw [weight, e1, ← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [inner_sum, sum_eq_single_of_mem p hp fun q hq hqp => e3 p hp q hq hqp.symm,
    inner_self_eq_norm_sq, e2]

/-- Creation on different sites anticommutes. -/
theorem Electrons.put_mul_put {c : Λ × Bool → H →L[ℂ] H} {vac : H} (he : Electrons c vac) {i j : Λ × Bool}
    (h : i.1 ≠ j.1) : put c i * put c j = -(put c j * put c i) := by
  have h1 : (i.1, !i.2) ≠ j := fun e => h (by have := congrArg Prod.fst e; exact this)
  have h2 : (j.1, !j.2) ≠ i := fun e => h (by have := congrArg Prod.fst e; exact this.symm)
  have h3 : (i.1, !i.2) ≠ (j.1, !j.2) := fun e => h (by have := congrArg Prod.fst e; exact this)
  have a1 : Commute (1 - occ c (i.1, !i.2)) (star (c j)) := he.empt_comm_s h1
  have a2 : Commute (1 - occ c (j.1, !j.2)) (star (c i)) := he.empt_comm_s h2
  have a3 := he.empt_comm h3
  rw [put, put]
  set p := 1 - occ c (i.1, !i.2)
  set q := 1 - occ c (j.1, !j.2)
  calc star (c i) * p * (star (c j) * q) = star (c i) * (p * star (c j)) * q := by simp only [mul_assoc]
    _ = star (c i) * star (c j) * (p * q) := by rw [a1.eq]; simp only [mul_assoc]
    _ = -(star (c j) * star (c i) * (q * p)) := by rw [he.ss, neg_mul, a3.eq]
    _ = -(star (c j) * (star (c i) * q) * p) := by simp only [mul_assoc]
    _ = -(star (c j) * q * (star (c i) * p)) := by rw [← a2.eq]; simp only [mul_assoc]

/-- **Two separate groups**: a pair function without pairs between two copies. -/
theorem wt_blocks (g₀ g₁ : Λ → Λ → ℂ) (k : ℕ) :
    wt (fun x y : Bool × Λ => if x.1 = y.1 then (if x.1 then g₁ x.2 y.2 else g₀ x.2 y.2) else 0) k
      = ∑ p ∈ antidiagonal k, wt g₀ p.1 * wt g₁ p.2 := by
  have he := electrons_ref (Λ := Bool × Λ)
  rw [← he.weight_eq_wt]
  set c : (Bool × Λ) × Bool → _ := ann fun i => (Fintype.equivFin ((Bool × Λ) × Bool) i : ℕ)
  have i0 : Function.Injective fun x : Λ => (false, x) := fun x y h => congrArg Prod.snd h
  have i1 : Function.Injective fun x : Λ => (true, x) := fun x y h => congrArg Prod.snd h
  have he0 := he.comp i0
  have he1 := he.comp i1
  set T := localCreator (fun i : Λ × Bool => c ((false, i.1), i.2)) g₀ with hT
  set R := localCreator (fun i : Λ × Bool => c ((true, i.1), i.2)) g₁ with hR
  have e : localCreator c (fun x y : Bool × Λ =>
      if x.1 = y.1 then (if x.1 then g₁ x.2 y.2 else g₀ x.2 y.2) else 0) = T + R := by
    rw [hT, hR, localCreator, localCreator, localCreator, ← smul_add]
    congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type,
      Fintype.sum_prod_type, add_comm]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    simp
    rfl
  have cP : ∀ p q : Λ × Λ, Commute (pairPut c (false, p.1) (false, p.2)) (pairPut c (true, q.1) (true, q.2)) := by
    intro p q
    have n : ∀ x y : Λ, ((false, x) : Bool × Λ) ≠ (true, y) := fun x y h => by simp at h
    have q1 : ∀ i b, Commute (pairPut c (false, p.1) (false, p.2)) (put c ((true, i), b)) := by
      intro i b
      change put c ((false, p.1), true) * put c ((false, p.2), false) * put c ((true, i), b) = _
      rw [mul_assoc, he.put_mul_put (i := ((false, p.2), false)) (j := ((true, i), b)) (n _ _), mul_neg,
        ← mul_assoc, he.put_mul_put (i := ((false, p.1), true)) (j := ((true, i), b)) (n _ _), neg_mul,
        neg_neg, mul_assoc]
      rfl
    exact (q1 _ _).mul_right (q1 _ _)
  have cS : ∀ p q : Λ × Λ,
      Commute (star (pairPut c (false, p.1) (false, p.2))) (pairPut c (true, q.1) (true, q.2)) := by
    intro p q
    have n : ∀ x y : Λ, ((false, x) : Bool × Λ) ≠ (true, y) := fun x y h => by simp at h
    have := he.pairComm_eq_zero (p := ((false, p.1), (false, p.2))) (q := ((true, q.1), (true, q.2)))
      (n _ _) (n _ _) (n _ _) (n _ _)
    exact sub_eq_zero.mp this
  have hTR : Commute T R := by
    refine Commute.smul_left (Commute.smul_right ?_ _) _
    exact Commute.sum_left _ _ _ fun p _ => Commute.smul_left
      (Commute.sum_right _ _ _ fun q _ => Commute.smul_right (cP p q) _) _
  have hsTR : Commute (star T) R := by
    have e1 : star T = (√2)⁻¹ • ∑ p : Λ × Λ, star (g₀ p.1 p.2) •
        star (pairPut c (false, p.1) (false, p.2)) := by
      rw [hT, localCreator, star_smul, star_trivial, star_sum]
      congr 1
      exact sum_congr rfl fun p _ => star_smul _ _
    rw [e1]
    refine Commute.smul_left (Commute.smul_right ?_ _) _
    exact Commute.sum_left _ _ _ fun p _ => Commute.smul_left
      (Commute.sum_right _ _ _ fun q _ => Commute.smul_right (cS p q) _) _
  rw [e, weight_add he.vac_norm hTR hsTR (star_pow_pow he0 g₀) (fun a b h => star_pow_pow_zero he0 g₀ h)]
  refine sum_congr rfl fun p _ => ?_
  rw [hT, hR, he0.weight_eq_wt, he1.weight_eq_wt]

end PairOrder
