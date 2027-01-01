import PairOrder.Bounds

/-!
# Long-range pair order of the Gutzwiller-projected pair states: the finite inequality for electrons
-/

open Finset

namespace PairOrder

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]
variable {c : Λ × Bool → H →L[ℂ] H} {vac : H}

omit [Fintype Λ] [DecidableEq Λ] [FiniteDimensional ℂ H] in
theorem mem_noDouble {v : H} :
    v ∈ noDouble c ↔ ∀ x, (occ c (x, true) * occ c (x, false)) v = 0 := by
  simp only [noDouble, Submodule.mem_iInf, LinearMap.mem_ker]; rfl

omit [Fintype Λ] [DecidableEq Λ] in
theorem gutz_mem (v : H) : gutz c v ∈ noDouble c := Submodule.starProjection_apply_mem _ v

omit [Fintype Λ] [DecidableEq Λ] in
theorem gutz_eq_self {v : H} (hv : v ∈ noDouble c) : gutz c v = v :=
  Submodule.starProjection_eq_self_iff.mpr hv

omit [Fintype Λ] [DecidableEq Λ] in
theorem star_gutz : star (gutz c) = gutz c := (isSelfAdjoint_starProjection (noDouble c)).star_eq

omit [Fintype Λ] [DecidableEq Λ] in
theorem gutz_idem : gutz c * gutz c = gutz c := by
  ext v; exact gutz_eq_self (gutz_mem v)

omit [Fintype Λ] [DecidableEq Λ] in
theorem norm_gutz_le : ‖gutz c‖ ≤ 1 := Submodule.starProjection_norm_le _

omit [Fintype Λ] [DecidableEq Λ] in
/-- An operator that never creates a doubly occupied site keeps the projected space. -/
theorem gutz_keep {a : H →L[ℂ] H}
    (h : ∀ x, Commute (occ c (x, true) * occ c (x, false)) a ∨ occ c (x, true) * occ c (x, false) * a = 0) :
    gutz c * a * gutz c = a * gutz c := by
  ext v
  change gutz c (a (gutz c v)) = a (gutz c v)
  refine gutz_eq_self (mem_noDouble.mpr fun x => ?_)
  have hv := mem_noDouble.mp (gutz_mem (c := c) v) x
  rw [← ContinuousLinearMap.mul_apply]
  rcases h x with h | h
  · rw [h.eq, ContinuousLinearMap.mul_apply, hv, map_zero]
  · rw [h]; simp

namespace Electrons

variable (he : Electrons c vac)
include he

omit [FiniteDimensional ℂ H] in
theorem double_eq (i : Λ × Bool) :
    occ c (i.1, true) * occ c (i.1, false) = occ c i * occ c (i.1, !i.2) := by
  rcases i with ⟨x, _ | _⟩
  · exact (he.occ_comm (by simp)).eq
  · rfl

omit [FiniteDimensional ℂ H] in
theorem star_double (x : Λ) : star (occ c (x, true) * occ c (x, false))
    = occ c (x, true) * occ c (x, false) := by
  have h1 : star (occ c (x, true)) = occ c (x, true) := star_occ _
  have h2 : star (occ c (x, false)) = occ c (x, false) := star_occ _
  have h3 : Commute (occ c (x, false)) (occ c (x, true)) := he.occ_comm (by simp)
  rw [star_mul, h1, h2]; exact h3.eq

theorem gutz_mul_double (x : Λ) : gutz c * (occ c (x, true) * occ c (x, false)) = 0 := by
  have h1 : occ c (x, true) * occ c (x, false) * gutz c = 0 := by
    ext v
    change (occ c (x, true) * occ c (x, false)) (gutz c v) = 0
    exact mem_noDouble.mp (gutz_mem (c := c) v) x
  have := congrArg star h1
  rwa [star_mul, star_gutz, he.star_double, star_zero] at this

theorem keep_c (i : Λ × Bool) : gutz c * c i * gutz c = c i * gutz c := by
  refine gutz_keep fun x => ?_
  by_cases hx : x = i.1
  · right
    rw [hx, he.double_eq, (he.occ_comm (bar_ne i).symm).eq, mul_assoc, he.occ_mul_self_c, mul_zero]
  · left
    have n : ∀ b : Bool, (x, b) ≠ i := fun b e => hx (by have := congrArg Prod.fst e; exact this)
    exact (he.occ_comm_c (n _)).mul_left (he.occ_comm_c (n _))

/-- The projection makes creation on an occupied site impossible. -/
theorem gutz_mul_star (i : Λ × Bool) : gutz c * star (c i) * gutz c = gutz c * star (c i) := by
  have := congrArg star (he.keep_c i)
  rw [star_mul, star_mul, star_mul, star_gutz] at this
  rw [mul_assoc]; exact this

theorem keep_put (i : Λ × Bool) : gutz c * put c i * gutz c = put c i * gutz c := by
  refine gutz_keep fun x => ?_
  have h0 : occ c (i.1, !i.2) * (1 - occ c (i.1, !i.2)) = 0 := by
    rw [mul_sub, mul_one, he.occ_idem, sub_self]
  by_cases hx : x = i.1
  · right
    rw [hx, he.double_eq, put, mul_assoc, ← mul_assoc (occ c (i.1, !i.2)),
      (he.occ_comm_s (bar_ne i)).eq, mul_assoc, h0, mul_zero, mul_zero]
  · left
    have n : ∀ b b' : Bool, (x, b) ≠ (i.1, b') :=
      fun b b' e => hx (by have := congrArg Prod.fst e; exact this)
    have n' : ∀ b : Bool, (x, b) ≠ i := fun b e => hx (by have := congrArg Prod.fst e; exact this)
    have q : ∀ b : Bool, Commute (occ c (x, b)) (put c i) := fun b =>
      (he.occ_comm_s (n' b)).mul_right ((Commute.one_right _).sub_right (he.occ_comm (n b _)))
    exact (q _).mul_left (q _)

theorem keep_star_put (i : Λ × Bool) :
    gutz c * star (put c i) * gutz c = star (put c i) * gutz c := by
  have e : star (put c i) = (1 - occ c (i.1, !i.2)) * c i := by
    rw [put, star_mul, star_star, star_sub, star_one, star_occ]
  rw [e]
  refine gutz_keep fun x => ?_
  have h0 : occ c (i.1, !i.2) * (1 - occ c (i.1, !i.2)) = 0 := by
    rw [mul_sub, mul_one, he.occ_idem, sub_self]
  by_cases hx : x = i.1
  · right
    rw [hx, he.double_eq, mul_assoc, ← mul_assoc (occ c (i.1, !i.2)), h0, zero_mul, mul_zero]
  · left
    have n : ∀ b b' : Bool, (x, b) ≠ (i.1, b') :=
      fun b b' e => hx (by have := congrArg Prod.fst e; exact this)
    have n' : ∀ b : Bool, (x, b) ≠ i := fun b e => hx (by have := congrArg Prod.fst e; exact this)
    have q : ∀ b : Bool, Commute (occ c (x, b)) ((1 - occ c (i.1, !i.2)) * c i) := fun b =>
      ((Commute.one_right _).sub_right (he.occ_comm (n b _))).mul_right (he.occ_comm_c (n' b))
    exact (q _).mul_left (q _)

theorem comm_gutz_put (i : Λ × Bool) : Commute (gutz c) (put c i) := by
  have := congrArg star (he.keep_star_put i)
  rw [star_mul, star_mul, star_mul, star_gutz, star_star, ← mul_assoc, he.keep_put] at this
  exact this.symm

/-- On the projected space creation is creation on empty sites. -/
theorem gutz_mul_star_eq (i : Λ × Bool) : gutz c * star (c i) = put c i * gutz c := by
  have e1 : occ c (i.1, true) * occ c (i.1, false) * star (c i) = star (c i) * occ c (i.1, !i.2) := by
    rw [he.double_eq, mul_assoc, (he.occ_comm_s (bar_ne i)).eq, ← mul_assoc, he.occ_mul_star]
  have e2 : star (c i) = put c i + star (c i) * occ c (i.1, !i.2) := by
    rw [put, mul_sub, mul_one, sub_add_cancel]
  rw [← he.gutz_mul_star, e2, mul_add, add_mul, he.keep_put, ← e1, ← mul_assoc, he.gutz_mul_double,
    zero_mul, zero_mul, add_zero]

theorem gutz_mul_raw (g : Λ → Λ → ℂ) : gutz c * rawCreator c g
    = ((√2)⁻¹ • ∑ p : Λ × Λ, g p.1 p.2 • pairPut c p.1 p.2) * gutz c := by
  rw [rawCreator, mul_smul_comm, smul_mul_assoc, ← Fintype.sum_prod_type'
    (f := fun x y => g x y • (star (c (x, true)) * star (c (y, false)))), mul_sum, sum_mul]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, he.gutz_mul_star_eq, mul_assoc,
    he.gutz_mul_star_eq, pairPut, mul_assoc]

theorem creator_eq (g : Λ → Λ → ℂ) : creator c g
    = ((√2)⁻¹ • ∑ p : Λ × Λ, g p.1 p.2 • pairPut c p.1 p.2) * gutz c := by
  rw [creator, he.gutz_mul_raw, mul_assoc, gutz_idem]

theorem creator_eq_gutz_mul (g : Λ → Λ → ℂ) : creator c g = gutz c * rawCreator c g := by
  rw [he.creator_eq, he.gutz_mul_raw]

theorem gutz_vac : gutz c vac = vac := by
  refine gutz_eq_self (mem_noDouble.mpr fun x => ?_)
  simp [occ, ContinuousLinearMap.mul_apply, he.vac_zero]

/-- **The state is the projected one**: the powers of the projected pair creator give the Gutzwiller
projection of the state with `k` pairs of the unprojected pair creator (the part with `2 k` electrons of the
paired state of Bardeen, Cooper and Schrieffer). -/
theorem pairState_creator (g : Λ → Λ → ℂ) (k : ℕ) :
    pairState (creator c g) vac k = gutz c (pairState (rawCreator c g) vac k) := by
  have h : ∀ n, (creator c g ^ n) vac = gutz c ((rawCreator c g ^ n) vac) := by
    intro n
    induction n with
    | zero => simp [he.gutz_vac]
    | succ n ih =>
      have e : creator c g * gutz c = gutz c * rawCreator c g := by
        rw [← he.creator_eq_gutz_mul, creator, mul_assoc, gutz_idem]
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, ← ContinuousLinearMap.mul_apply, e, pow_succ']
      rfl
  rw [pairState, pairState, h]
  exact ((gutz c).restrictScalars ℝ).map_smul _ _ |>.symm

/-- **The commutator of the projected pair operators** is bounded by the number of sites. -/
theorem norm_comm_creator_le {g : Λ → Λ → ℂ} {G : ℝ} (hr : ∀ x, ∑ y, ‖g x y‖ ≤ G)
    (hc : ∀ y, ∑ x, ‖g x y‖ ≤ G) :
    ‖star (creator c g) * creator c g - creator c g * star (creator c g)‖
      ≤ 2 * Fintype.card Λ * G ^ 2 := by
  set S : H →L[ℂ] H := (√2)⁻¹ • ∑ p : Λ × Λ, g p.1 p.2 • pairPut c p.1 p.2 with hS
  have h1 : Commute (gutz c) S := by
    refine Commute.smul_right (Commute.sum_right _ _ _ fun p _ => Commute.smul_right ?_ _) _
    exact (he.comm_gutz_put _).mul_right (he.comm_gutz_put _)
  have h2 : Commute (gutz c) (star S) := by
    have := h1.star_star
    rwa [star_gutz] at this
  have e : star (creator c g) * creator c g - creator c g * star (creator c g)
      = (star S * S - S * star S) * gutz c := by
    rw [he.creator_eq, ← hS, star_mul, star_gutz, h2.eq, sub_mul]
    congr 1
    · rw [mul_assoc, ← mul_assoc (gutz c) S, h1.eq, mul_assoc, gutz_idem, mul_assoc]
    · rw [mul_assoc, h2.symm.eq, ← mul_assoc (gutz c), gutz_idem, h2.eq, mul_assoc]
  rw [e]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) norm_gutz_le).trans
    (he.norm_comm_sum_le hr hc hS))

/-- **Long-range pair order from the growth of the weights**, for electrons on any finite set of `V` sites, at most
one on each site, and any complex pair function whose rows and columns have absolute sum at most `G`. -/
theorem pair_order_of_weights [Nonempty Λ] {g : Λ → Λ → ℂ} {G : ℝ} (hr : ∀ x, ∑ y, ‖g x y‖ ≤ G)
    (hc : ∀ y, ∑ x, ‖g x y‖ ≤ G) {k m : ℕ} (hm : 0 < m) (hmk : m ≤ k)
    (hk : pairState (creator c g) vac k ≠ 0) :
    (((k : ℝ) - m) / Fintype.card Λ) ^ 2 *
        (weight (creator c g) vac k / weight (creator c g) vac (k - m)) ^ ((1 : ℝ) / m)
      - 2 * G ^ 2 * (m / Fintype.card Λ)
    ≤ mean (creator c g * star (creator c g)) (pairState (creator c g) vac k)
        / (Fintype.card Λ : ℝ) ^ 2 := by
  have h := order_of_weights (he.norm_comm_creator_le hr hc) hm hmk hk
  have hV : (0 : ℝ) < Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h
  field_simp

theorem raw_add (g f : Λ → Λ → ℂ) :
    rawCreator c (fun x y => g x y + f x y) = rawCreator c g + rawCreator c f := by
  simp only [rawCreator, add_smul, sum_add_distrib, smul_add]

theorem raw_comm (g f : Λ → Λ → ℂ) : Commute (rawCreator c g) (rawCreator c f) := by
  have base : ∀ i j k l, Commute (star (c i) * star (c j)) (star (c k) * star (c l)) := by
    intro i j k l
    have q : ∀ k, Commute (star (c i) * star (c j)) (star (c k)) := by
      intro k
      change star (c i) * star (c j) * star (c k) = star (c k) * (star (c i) * star (c j))
      rw [mul_assoc, he.ss j k, mul_neg, ← mul_assoc, he.ss i k, neg_mul, neg_neg, mul_assoc]
    exact (q k).mul_right (q l)
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  refine Commute.sum_left _ _ _ fun x _ => Commute.sum_left _ _ _ fun y _ => Commute.smul_left ?_ _
  exact Commute.sum_right _ _ _ fun x' _ => Commute.sum_right _ _ _ fun y' _ =>
    Commute.smul_right (base _ _ _ _) _

theorem creator_comm (g f : Λ → Λ → ℂ) : Commute (creator c g) (creator c f) := by
  have e : ∀ g f : Λ → Λ → ℂ, creator c g * creator c f
      = gutz c * (rawCreator c g * rawCreator c f) := by
    intro g f
    rw [he.creator_eq_gutz_mul f, ← mul_assoc, creator, mul_assoc _ (gutz c) (gutz c), gutz_idem,
      ← creator, he.creator_eq_gutz_mul, mul_assoc]
  change creator c g * creator c f = creator c f * creator c g
  rw [e, e, (he.raw_comm g f).eq]

theorem norm_creator_le (f : Λ → Λ → ℂ) : ‖creator c f‖ ≤ (√2)⁻¹ * ∑ x, ∑ y, ‖f x y‖ := by
  have h1 : ‖rawCreator c f‖ ≤ (√2)⁻¹ * ∑ x, ∑ y, ‖f x y‖ := by
    rw [rawCreator, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => (norm_sum_le _ _).trans
      (sum_le_sum fun y _ => ?_))
    rw [norm_smul]
    refine mul_le_of_le_one_right (norm_nonneg _) ((norm_mul_le _ _).trans ?_)
    rw [norm_star, norm_star]
    exact mul_le_one₀ (he.norm_c_le _) (norm_nonneg _) (he.norm_c_le _)
  rw [he.creator_eq_gutz_mul]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) norm_gutz_le).trans h1)

/-- **Changing the pair function costs little.** Adding `f` to the pair function changes the logarithm of the
weighted sum over all pair numbers by at most `√2 exp (K / 2)` times the absolute sum of `f`. -/
theorem abs_log_partition_creator_sub_le (g f : Λ → Λ → ℂ) {h : ℕ → ℝ} {K : ℝ}
    (hh : ∀ k, h (k + 1) ≤ h k + K) (N : ℕ) :
    |Real.log (partition h N (creator c fun x y => g x y + f x y) vac)
        - Real.log (partition h N (creator c g) vac)|
      ≤ √2 * Real.exp (K / 2) * ∑ x, ∑ y, ‖f x y‖ := by
  have hv : vac ≠ 0 := by
    intro h0; have := he.vac_norm; rw [h0, norm_zero] at this; exact zero_ne_one this
  have e : creator c (fun x y => g x y + f x y) = creator c g + creator c f := by
    rw [creator, he.raw_add, mul_add, add_mul]; rfl
  rw [e]
  refine (abs_log_partition_sub_le (he.creator_comm g f) hh N hv).trans ?_
  have h2 : 2 * (√2)⁻¹ = √2 := by
    rw [← div_eq_mul_inv, Real.div_sqrt]
  calc 2 * Real.exp (K / 2) * ‖creator c f‖
      ≤ 2 * Real.exp (K / 2) * ((√2)⁻¹ * ∑ x, ∑ y, ‖f x y‖) := by
        gcongr; exact he.norm_creator_le f
    _ = (2 * (√2)⁻¹) * Real.exp (K / 2) * ∑ x, ∑ y, ‖f x y‖ := by ring
    _ = _ := by rw [h2]

end Electrons

end PairOrder
