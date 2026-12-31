/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Weights

/-!
# The bound for prescribed steps (Lemma F of the discrete proof)

`border_bound`: the matrix of the time step `k` with prescribed steps, in the norm of Hölder's inequality.  `weights_bound`: the product over
all time steps.  `discrete_bound`: with `two_curves` the trace is bounded by two independent walks.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder

namespace ZeroConductivity

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ] {N : ℕ}

/-- The weight of a step without the factor for the charge. -/
noncomputable def wh (e c : ℝ) (K : Λ → Λ → ℝ) : Stp N Λ → ℝ
  | (_, none) => 1
  | ((_, z, s), some (y, t)) => if y = z then (if t = s then 1 else 0) else e * K z y * (if t = s then 1 else c)

omit [Fintype Λ] in
theorem prod_wt (a e c : ℝ) (K : Λ → Λ → ℝ) (Γ : Finset (Stp N Λ)) :
    ∏ st ∈ Γ, wt a e c K st = a ^ (Γ.filter fun st => st.2 ≠ none).card * ∏ st ∈ Γ, wh e c K st := by
  classical
  have h : ∀ st : Stp N Λ, wt a e c K st = (if st.2 ≠ none then a else 1) * wh e c K st := by
    rintro ⟨⟨k, z, s⟩, _ | ⟨y, t⟩⟩
    · simp [wt, wh]
    · simp only [wt, wh, if_pos (Option.some_ne_none (y, t))]
      split_ifs <;> ring
  rw [prod_congr rfl fun st _ => h st, prod_mul_distrib, prod_ite, prod_const, prod_const_one, mul_one]

section Border
variable {g : Geo N Λ} {α ε : ℝ} {K : Λ → Λ → ℝ} {sx sy : Bool} {γ : Finset (Stp N Λ)} {k : ZMod N}

/-- Every step takes one half of the charge factor on the way in and one half on the way out. -/
theorem alpha_bound (h0 : 0 < α) (h1 : α ≤ 1) (hγ : ∀ st ∈ γ, ∀ st' ∈ γ, st.1 = st'.1 → st = st') {S T : Conf Λ}
    (hC : Cond g sx sy γ k S T) (hB : Border qc S T g k) :
    α ^ nch S * α ^ nch T ≤ (α ^ 2) ^ ((γ.filter fun st => st.1.1 = k).filter fun st => st.2 ≠ none).card := by
  classical
  set Γ := (γ.filter fun st => st.1.1 = k).filter fun st => st.2 ≠ none with hΓ
  have mem : ∀ st ∈ Γ, st ∈ γ ∧ st.1.1 = k ∧ ∃ t, st.2 = some t := fun st hst => by
    obtain ⟨a, b⟩ := mem_filter.1 hst
    obtain ⟨c, d⟩ := mem_filter.1 a
    exact ⟨c, d, Option.ne_none_iff_exists'.1 b⟩
  have ok : ∀ st ∈ Γ, ∀ t, st.2 = some t → OkB qc S T g k st.1.2.1 st.1.2.2 (some t) := fun st hst t ht => by
    obtain ⟨a, b, _⟩ := mem st hst
    rw [← ht]; exact hC.1 st a b
  have c1 : (Γ.image fun st => st.1.2).card = Γ.card := by
    refine card_image_of_injOn fun st hst st' hst' e => ?_
    obtain ⟨a, b, _⟩ := mem st hst
    obtain ⟨a', b', _⟩ := mem st' hst'
    exact hγ st a st' a' (Prod.ext (b.trans b'.symm) e)
  have c2 : (Γ.image fun st => st.2.getD st.1.2).card = Γ.card := by
    refine card_image_of_injOn fun st hst st' hst' e => ?_
    obtain ⟨a, b, t, ht⟩ := mem st hst
    obtain ⟨a', b', t', ht'⟩ := mem st' hst'
    simp only [ht, ht', Option.getD_some] at e
    subst e
    obtain ⟨e1, e2⟩ := hB.ok_inj (ok st hst _ ht) (ok st' hst' _ ht')
    exact hγ st a st' a' (Prod.ext (b.trans b'.symm) (Prod.ext e1 e2))
  have hp := ports_le S T (Γ.image fun st => st.1.2) (Γ.image fun st => st.2.getD st.1.2) ?_ ?_
  · rw [c1, c2] at hp
    rw [← pow_add, ← pow_mul]
    exact pow_le_pow_of_le_one h0.le h1 (by omega)
  · intro p hp
    obtain ⟨st, hst, rfl⟩ := mem_image.1 hp
    obtain ⟨_, _, t, ht⟩ := mem st hst
    rcases ok st hst t ht with ⟨_, _, h⟩ | ⟨_, h, _⟩
    · cases hs : st.1.2.2 <;> rw [hs] at h <;> [exact h.2; exact h.1]
    · cases hs : st.1.2.2 <;> rw [hs] at h <;> [exact h.2; exact h.1]
  · intro p hp
    obtain ⟨st, hst, rfl⟩ := mem_image.1 hp
    obtain ⟨_, _, t, ht⟩ := mem st hst
    simp only [ht, Option.getD_some]
    rcases ok st hst t ht with ⟨e1, e2, h⟩ | ⟨_, _, h⟩
    · rw [e1, e2]
      cases hs : st.1.2.2 <;> rw [hs] at h <;> [exact h.1; exact h.2]
    · cases hs : t.2 <;> rw [hs] at h <;> [exact h.1; exact h.2]

/-- The numbers in the bounds with Schur's test. -/
theorem num_bound (m : ℕ) {X C D d rh Z cd : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hd0 : 0 ≤ d) (hd : d ≤ D ^ 2) (hr : 0 ≤ rh ^ 2 ^ (m + 1 + 1) * Z) (hcd : cd ≤ rh ^ 2 ^ (m + 1 + 1) * Z)
    (hX : X ≤ (C ^ 2 * d) ^ 2 ^ (m + 1) * cd) : X ≤ (D * rh * C) ^ 2 ^ (m + 1 + 1) * Z := by
  have h1 : (C ^ 2 * d) ^ 2 ^ (m + 1) ≤ (D * C) ^ 2 ^ (m + 1 + 1) := by
    rw [pow_succ' 2 (m + 1), pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
  calc X ≤ (C ^ 2 * d) ^ 2 ^ (m + 1) * cd := hX
    _ ≤ (C ^ 2 * d) ^ 2 ^ (m + 1) * (rh ^ 2 ^ (m + 1 + 1) * Z) := mul_le_mul_of_nonneg_left hcd (by positivity)
    _ ≤ (D * C) ^ 2 ^ (m + 1 + 1) * (rh ^ 2 ^ (m + 1 + 1) * Z) := by
        exact mul_le_mul_of_nonneg_right h1 hr
    _ = _ := by rw [mul_right_comm D rh C, mul_pow (D * C) rh]; ring

variable (m : ℕ) {rh Z : ℝ}

theorem msk_le (h0 : 0 < α) (h1 : α ≤ 1) (hK : ∀ x, K x x = 0) (hγ : ∀ st ∈ γ, ∀ st' ∈ γ, st.1 = st'.1 → st = st')
    {X : Conf Λ → Conf Λ → ℝ} (hX0 : ∀ S T, 0 ≤ X S T)
    (hX : ∀ S T, Cond g sx sy γ k S T → Border qc S T g k → ‖YY g α ε K k S T‖ ≤ α ^ nch S * α ^ nch T * X S T) (S T : Conf Λ) :
    ‖msk g α ε K sx sy γ k S T‖ ≤ (α ^ 2) ^ ((γ.filter fun st => st.1.1 = k).filter fun st => st.2 ≠ none).card * X S T := by
  classical
  rw [msk, of_apply]
  by_cases h : Cond g sx sy γ k S T ∧ YY g α ε K k S T ≠ 0
  · have hB := YY_border g α ε hK h.2
    rw [if_pos h.1]
    exact (hX S T h.1 hB).trans (mul_le_mul_of_nonneg_right (alpha_bound h0 h1 hγ h.1 hB) (hX0 S T))
  · have : (if Cond g sx sy γ k S T then YY g α ε K k S T else 0) = 0 := by
      split_ifs with hc
      · by_contra hy; exact h ⟨hc, hy⟩
      · rfl
    rw [this, norm_zero]; exact mul_nonneg (by positivity) (hX0 S T)

theorem Edg_norm (h0 : 0 < α) (X : Matrix (Conf Λ) (Conf Λ) ℂ) (S T : Conf Λ) :
    ‖(Edg α * X * Edg α : Matrix (Conf Λ) (Conf Λ) ℂ) S T‖ = α ^ nch S * α ^ nch T * ‖X S T‖ := by
  rw [Edg_entry, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  ring

/-- **The bound for one time step.** -/
theorem border_bound (h0 : 0 < α) (h1 : α ≤ 1) (hε : 0 ≤ ε) (hK : ∀ x, K x x = 0) (hK0 : ∀ x y, 0 ≤ K x y) (hKs : ∀ x y, K x y = K y x)
    (hrh : 0 ≤ rh) (hZ : Z = Sm (m + 1) (Mst α ε K)) (hcd : (Fintype.card (Conf Λ) : ℝ) ≤ rh ^ 2 ^ (m + 1 + 1) * Z)
    (hγ : ∀ st ∈ γ, ∀ st' ∈ γ, st.1 = st'.1 → st = st') (hx : ∃ s, ((g.k1, g.x1, s), none) ∈ γ) (hy : ∃ s, ((g.k1, g.y1, s), none) ∈ γ) :
    Sm (m + 1) (msk g α ε K sx sy γ k) ≤ ((if k = g.k0 then Real.sqrt 2 * rh else 1) * (if k = g.k1 then Real.sqrt 2 * rh else 1)
      * ∏ st ∈ γ.filter fun st => st.1.1 = k, wt (α ^ 2) (ε * rh) (Real.sqrt 2) K st) ^ 2 ^ (m + 1 + 1) * Z := by
  classical
  have hZ0 : 0 ≤ Z := hZ ▸ Sm_nonneg _ _
  have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hW : 0 ≤ ∏ st ∈ γ.filter fun st => st.1.1 = k, wt (α ^ 2) (ε * rh) (Real.sqrt 2) K st :=
    prod_nonneg fun st _ => wt_nonneg (by positivity) (by positivity) h2 hK0 st
  by_cases hex : ∃ S T, msk g α ε K sx sy γ k S T ≠ 0
  swap
  · have e : msk g α ε K sx sy γ k = 0 := by
      ext S T; by_contra h; exact hex ⟨S, T, h⟩
    have e' : Sm (m + 1) (0 : Matrix (Conf Λ) (Conf Λ) ℂ) = 0 := by
      rw [Sm, mul_zero, zero_pow (by positivity), trace_zero, Complex.zero_re]
    rw [e, e']; positivity
  obtain ⟨S0, T0, hST⟩ := hex
  have hC0 : Cond g sx sy γ k S0 T0 := by
    by_contra h; exact hST (by rw [msk, of_apply, if_neg h])
  have hY0 : YY g α ε K k S0 T0 ≠ 0 := fun h => hST (by rw [msk, of_apply, h, ite_self])
  have hB0 := YY_border g α ε hK hY0
  set mm := ((γ.filter fun st => st.1.1 = k).filter fun st => st.2 ≠ none).card with hmm
  have ha : 0 ≤ (α ^ 2) ^ mm := by positivity
  -- a step that is not a hop has the weight `α²`, an end the weight `1`
  have stay : ∀ st ∈ γ.filter fun st => st.1.1 = k, (¬ ∃ t, st.2 = some t ∧ t.1 ≠ st.1.2.1) →
      wh (ε * rh) (Real.sqrt 2) K st = 1 ∧ ∀ t, st.2 = some t → t = st.1.2 := by
    intro st hst hno
    obtain ⟨a, b⟩ := mem_filter.1 hst
    have ho := hC0.1 st a b
    obtain ⟨⟨k', z, s⟩, _ | ⟨y, t⟩⟩ := st
    · exact ⟨rfl, fun t ht => by cases ht⟩
    · rcases ho with ⟨e1, e2, _⟩ | ⟨e1, _⟩
      · simp only at e1 e2
        subst e1 e2
        exact ⟨by simp [wh], fun t ht => (Option.some.inj ht).symm⟩
      · exact absurd ⟨_, rfl, e1⟩ hno
  by_cases hk0 : k = g.k0
  · have hk1 : k ≠ g.k1 := fun e => g.hk (hk0.symm.trans e)
    have nohop : ∀ st ∈ γ.filter fun st => st.1.1 = k, ¬ ∃ t, st.2 = some t ∧ t.1 ≠ st.1.2.1 := by
      rintro st hst ⟨t, ht, hne⟩
      obtain ⟨a, b⟩ := mem_filter.1 hst
      have ho := hC0.1 st a b
      rw [ht] at ho
      rcases ho with ⟨e, _⟩ | ⟨_, hi, _⟩
      · exact hne e
      · exact hB0.no_fall hk0 _ hi.fall
    rw [if_pos hk0, if_neg hk1, mul_one, prod_wt, prod_eq_one fun st hst => (stay st hst (nohop st hst)).1, mul_one]
    refine num_bound m ha h2 (d := (if (sx = false ∨ sy = false) then 1 else 2) * (if (sx = true ∨ sy = true) then 1 else 2))
      (by split_ifs <;> norm_num) (by rw [s2]; cases sx <;> cases sy <;> norm_num) (by positivity) hcd ?_
    refine Sm_pairs m ha (fun s S T => Rs g.x0 g.y0 s S T ∧ pOut qc S T g.x0 sx ∧ pOut qc S T g.y0 sy) ?_
      (fun s S S' T h h' => h.1.left_unique h'.1) (fun s S T T' h h' => h.1.right_unique h'.1) (sx = true ∨ sy = true)
      (sx = false ∨ sy = false) ?_ ?_
    · refine msk_le h0 h1 hK hγ (fun S T => sum_nonneg fun s _ => by split_ifs <;> norm_num) fun S T hC _ => ?_
      rw [YY, if_pos hk0, Edg_norm h0]
      refine mul_le_mul_of_nonneg_left ((pr_norm _ _ _ _).trans (sum_le_sum fun s _ => ?_)) (by positivity)
      have := hC.2 hk0
      split_ifs with h3 h4 <;> first | exact le_rfl | exact absurd ⟨h3, this⟩ h4 | norm_num
    · rintro (rfl | rfl) T s s' S S' ⟨a, b, c⟩ ⟨a', b', c'⟩
      · exact hasS_unique' b.1 a.has.2.1 a'.has.2.1
      · exact opp_inj (hasS_unique' c.1 a.has.2.2.2 a'.has.2.2.2)
    · rintro (rfl | rfl) S s s' T T' ⟨a, b, c⟩ ⟨a', b', c'⟩
      · exact hasS_unique b.2 a.has.1 a'.has.1
      · exact opp_inj (hasS_unique c.2 a.has.2.2.1 a'.has.2.2.1)
  by_cases hk1 : k = g.k1
  · have nohop : ∀ st ∈ γ.filter fun st => st.1.1 = k, ¬ ∃ t, st.2 = some t ∧ t.1 ≠ st.1.2.1 := by
      rintro st hst ⟨t, ht, hne⟩
      obtain ⟨a, b⟩ := mem_filter.1 hst
      have ho := hC0.1 st a b
      rw [ht] at ho
      rcases ho with ⟨e, _⟩ | ⟨_, _, ho⟩
      · exact hne e
      · exact hB0.no_rise hk1 _ ho.rise
    obtain ⟨s1, hs1⟩ := hx
    obtain ⟨s2', hs2⟩ := hy
    rw [if_neg hk0, if_pos hk1, one_mul, prod_wt, prod_eq_one fun st hst => (stay st hst (nohop st hst)).1, mul_one]
    refine num_bound m ha h2 (d := (if (s1 = true ∨ s2' = true) then 1 else 2) * (if (s1 = false ∨ s2' = false) then 1 else 2))
      (by split_ifs <;> norm_num) (by rw [s2]; cases s1 <;> cases s2' <;> norm_num) (by positivity) hcd ?_
    refine Sm_pairs m ha (fun s S T => Rs g.x1 g.y1 s T S ∧ pIn qc S T g.x1 s1 ∧ pIn qc S T g.y1 s2') ?_
      (fun s S S' T h h' => h.1.right_unique h'.1) (fun s S T T' h h' => h.1.left_unique h'.1) (s1 = false ∨ s2' = false)
      (s1 = true ∨ s2' = true) ?_ ?_
    · refine msk_le h0 h1 hK hγ (fun S T => sum_nonneg fun s _ => by split_ifs <;> norm_num) fun S T hC _ => ?_
      rw [YY, if_neg hk0, if_pos hk1, Edg_norm h0]
      refine mul_le_mul_of_nonneg_left ((prs_norm _ _ _ _).trans (sum_le_sum fun s _ => ?_)) (by positivity)
      have t1 := (hC.1 _ hs1 hk1.symm).2.2
      have t2 := (hC.1 _ hs2 hk1.symm).2.2
      split_ifs with h3 h4 <;> first | exact le_rfl | exact absurd ⟨h3, t1, t2⟩ h4 | norm_num
    · rintro (rfl | rfl) T s s' S S' ⟨a, b, c⟩ ⟨a', b', c'⟩
      · exact hasS_unique b.1 a.has.1 a'.has.1
      · exact opp_inj (hasS_unique c.1 a.has.2.2.1 a'.has.2.2.1)
    · rintro (rfl | rfl) S s s' T T' ⟨a, b, c⟩ ⟨a', b', c'⟩
      · exact hasS_unique' b.2 a.has.2.1 a'.has.2.1
      · exact opp_inj (hasS_unique' c.2 a.has.2.2.2 a'.has.2.2.2)
  rw [if_neg hk0, if_neg hk1, one_mul, one_mul]
  by_cases hop : ∃ st ∈ γ.filter fun st => st.1.1 = k, ∃ t, st.2 = some t ∧ t.1 ≠ st.1.2.1
  · obtain ⟨⟨⟨k', z, s⟩, o⟩, hst, ⟨y, t⟩, ho, hne⟩ := hop
    simp only at ho hne
    subst ho
    obtain ⟨hstγ, hk'⟩ := mem_filter.1 hst
    simp only at hk'
    subst hk'
    have use : ∀ S T, Cond g sx sy γ k' S T → pIn qc S T z s ∧ pOut qc S T y t := fun S T hC => by
      rcases hC.1 _ hstγ rfl with ⟨e, _⟩ | ⟨_, a, b⟩
      · exact absurd e hne
      · exact ⟨a, b⟩
    have one : ∀ st ∈ γ.filter fun st => st.1.1 = k', st ≠ ((k', z, s), some (y, t)) → wh (ε * rh) (Real.sqrt 2) K st = 1 := by
      intro st hst' hne'
      refine (stay st hst' ?_).1
      rintro ⟨t', ht', hn⟩
      obtain ⟨a, b⟩ := mem_filter.1 hst'
      have ho := hC0.1 st a b
      rw [ht'] at ho
      rcases ho with ⟨e, _⟩ | ⟨_, hi, _⟩
      · exact hn e
      · have hz := hB0.fall_unique hk1 hi.fall (use _ _ hC0).1.fall
        rw [hz] at hi
        exact hne' (hγ _ a _ hstγ (Prod.ext b (Prod.ext hz (hi.sign (use _ _ hC0).1))))
    have e1 : ∏ st ∈ γ.filter fun st => st.1.1 = k', wh (ε * rh) (Real.sqrt 2) K st
        = ε * rh * K z y * (if t = s then 1 else Real.sqrt 2) := by
      rw [prod_eq_single _ one (fun h => absurd hst h)]
      simp only [wh, if_neg hne]
    have hC : 0 ≤ (α ^ 2) ^ mm * (ε * K z y) := mul_nonneg ha (mul_nonneg hε (hK0 _ _))
    rw [prod_wt, e1, ← hmm, show (α ^ 2) ^ mm * (ε * rh * K z y * (if t = s then 1 else Real.sqrt 2))
      = (if t = s then 1 else Real.sqrt 2) * rh * ((α ^ 2) ^ mm * (ε * K z y)) by ring]
    refine num_bound m hC (by split_ifs <;> positivity)
      (d := (if (s = true ∨ t = false) then 1 else 2) * (if (s = false ∨ t = true) then 1 else 2))
      (by split_ifs <;> norm_num) (by cases s <;> cases t <;> norm_num) (by positivity) hcd ?_
    refine Sm_pairs m hC (fun r S T => Mv y z r S T ∧ pIn qc S T z s ∧ pOut qc S T y t) ?_
      (fun s S S' T h h' => h.1.left_unique h'.1) (fun s S T T' h h' => h.1.right_unique h'.1) (s = false ∨ t = true)
      (s = true ∨ t = false) ?_ ?_
    · intro S T
      rw [mul_assoc]
      refine msk_le (X := fun S T => ε * K z y * ∑ r : Spin, if Mv y z r S T ∧ pIn qc S T z s ∧ pOut qc S T y t then (1 : ℝ) else 0)
        h0 h1 hK hγ (fun S T => mul_nonneg (mul_nonneg hε (hK0 _ _)) (sum_nonneg fun s _ => by split_ifs <;> norm_num))
        (fun S T hC _ => ?_) S T
      obtain ⟨u1, u2⟩ := use S T hC
      have hSTn : S ≠ T := fun e => by have := u1.fall; rw [e] at this; omega
      rw [YY, if_neg hk0, if_neg hk1, Mst, Edg_norm h0]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Matrix.add_apply, one_apply_ne hSTn, zero_add, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hε, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((Kin_norm hK u2.rise u1.fall).trans ?_) hε
      rw [abs_of_nonneg (hK0 _ _), hKs y z]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => ?_) (hK0 _ _)
      split_ifs with h3 h4 <;> first | exact le_rfl | exact absurd ⟨h3, u1, u2⟩ h4 | norm_num
    · rintro (rfl | rfl) T r r' S S' ⟨a, b, c⟩ ⟨a', b', c'⟩
      · exact hasS_unique b.1 (a.has hne).2.2.2 (a'.has hne).2.2.2
      · exact hasS_unique' c.1 (a.has hne).2.1 (a'.has hne).2.1
    · rintro (rfl | rfl) S r r' T T' ⟨a, b, c⟩ ⟨a', b', c'⟩
      · exact hasS_unique' b.2 (a.has hne).2.2.1 (a'.has hne).2.2.1
      · exact hasS_unique c.2 (a.has hne).1 (a'.has hne).1
  · have st1 : ∀ st ∈ γ.filter fun st => st.1.1 = k, wh (ε * rh) (Real.sqrt 2) K st = 1 ∧ st.2 = some st.1.2 := fun st hst => by
      obtain ⟨a, b⟩ := stay st hst fun h => hop ⟨st, hst, h⟩
      refine ⟨a, ?_⟩
      obtain ⟨c, d⟩ := mem_filter.1 hst
      have ho := hC0.1 st c d
      cases hs : st.2 with
      | none => rw [hs] at ho; exact absurd ho.1 hk1
      | some t => rw [b t hs]
    rw [prod_wt, prod_eq_one fun st hst => (st1 st hst).1, mul_one]
    set B := (γ.filter fun st => st.1.1 = k).image fun st => st.1.2 with hB
    have e1 : B.card = mm := by
      rw [hmm, filter_true_of_mem fun st hst => by rw [(st1 st hst).2]; exact Option.some_ne_none _]
      refine card_image_of_injOn fun st hst st' hst' e => ?_
      obtain ⟨a, b⟩ := mem_filter.1 hst
      obtain ⟨a', b'⟩ := mem_filter.1 hst'
      exact hγ st a st' a' (Prod.ext (b.trans b'.symm) e)
    have e2 : msk g α ε K sx sy γ k = Dg (Has B) * Mst α ε K * Dg (Has B) := by
      ext S T
      have e3 : Cond g sx sy γ k S T ↔ Has B S ∧ Has B T := by
        have key : ∀ (z : Λ) (s : Bool), OkB qc S T g k z s (some (z, s)) ↔ qc S z = sgi s ∧ qc T z = sgi s := fun z s => by
          unfold OkB
          cases s <;> simp [pStay, sgi, and_comm]
        constructor
        · intro hC
          have : ∀ p ∈ B, qc S p.1 = sgi p.2 ∧ qc T p.1 = sgi p.2 := fun p hp => by
            obtain ⟨st, hst, rfl⟩ := mem_image.1 hp
            obtain ⟨a, b⟩ := mem_filter.1 hst
            have := hC.1 st a b
            rw [(st1 st hst).2] at this
            exact (key _ _).1 this
          exact ⟨fun p hp => (this p hp).1, fun p hp => (this p hp).2⟩
        · rintro ⟨a, b⟩
          refine ⟨fun st hst hk => ?_, fun h => absurd h hk0⟩
          have hm : st ∈ γ.filter fun st => st.1.1 = k := mem_filter.2 ⟨hst, hk⟩
          have hp : st.1.2 ∈ B := mem_image_of_mem (fun st : Stp N Λ => st.1.2) hm
          rw [(st1 st hm).2]
          exact (key _ _).2 ⟨a _ hp, b _ hp⟩
      rw [msk, of_apply, mul_Dg, Dg_mul, YY, if_neg hk0, if_neg hk1]
      by_cases c1 : Has B S <;> by_cases c2 : Has B T <;> simp [e3, c1, c2]
    rw [e2, ← hmm, ← e1, hZ]
    exact Sm_Has m ε hK B

end Border

/-- **The bound for prescribed steps.** -/
theorem weights_bound (m : ℕ) (g : Geo (2 ^ (m + 1 + 1)) Λ) {α ε rh Z : ℝ} {K : Λ → Λ → ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (hε : 0 ≤ ε)
    (hK : ∀ x, K x x = 0) (hK0 : ∀ x y, 0 ≤ K x y) (hKs : ∀ x y, K x y = K y x) (hrh : 0 ≤ rh) (hZ : Z = Sm (m + 1) (Mst α ε K))
    (hcd : (Fintype.card (Conf Λ) : ℝ) ≤ rh ^ 2 ^ (m + 1 + 1) * Z) (sx sy : Bool) (γ : Finset (Stp (2 ^ (m + 1 + 1)) Λ))
    (hγ : ∀ st ∈ γ, ∀ st' ∈ γ, st.1 = st'.1 → st = st') (hx : ∃ s, ((g.k1, g.x1, s), none) ∈ γ) (hy : ∃ s, ((g.k1, g.y1, s), none) ∈ γ) :
    ‖SS qc g (Wh g α ε K) sx sy γ‖ ≤ 2 * rh ^ 2 * Z * ∏ st ∈ γ, wt (α ^ 2) (ε * rh) (Real.sqrt 2) K st := by
  classical
  have hZ0 : 0 ≤ Z := hZ ▸ Sm_nonneg _ _
  have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hW : 0 ≤ ∏ st ∈ γ, wt (α ^ 2) (ε * rh) (Real.sqrt 2) K st :=
    prod_nonneg fun st _ => wt_nonneg (by positivity) (by positivity) h2 hK0 st
  rw [SS_msk]
  refine le_of_pow_le_pow_left₀ (n := 2 ^ (m + 1 + 1)) (by positivity) (by positivity) ?_
  refine (holder_paths (m + 1) (msk g α ε K sx sy γ)).trans ?_
  refine (prod_le_prod₀ (fun k _ => Sm_nonneg _ _) fun k _ => border_bound (k := k) (sx := sx) (sy := sy) m h0 h1 hε hK hK0 hKs hrh hZ
    hcd hγ hx hy).trans (le_of_eq ?_)
  rw [prod_mul_distrib, prod_const, card_univ, ZMod.card, prod_pow, prod_mul_distrib, prod_mul_distrib, prod_ite_eq', prod_ite_eq',
    if_pos (mem_univ _), if_pos (mem_univ _), prod_fiberwise, ← mul_pow]
  congr 1
  linear_combination (rh ^ 2 * Z * ∏ st ∈ γ, wt (α ^ 2) (ε * rh) (Real.sqrt 2) K st) * s2

/-- **Two independent walks bound the sum over all histories.** -/
theorem discrete_bound (m : ℕ) (g : Geo (2 ^ (m + 1 + 1)) Λ) {α ε rh Z : ℝ} {K : Λ → Λ → ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (hε : 0 ≤ ε)
    (hK : ∀ x, K x x = 0) (hK0 : ∀ x y, 0 ≤ K x y) (hKs : ∀ x y, K x y = K y x) (hrh : 0 ≤ rh) (hZ : Z = Sm (m + 1) (Mst α ε K))
    (hcd : (Fintype.card (Conf Λ) : ℝ) ≤ rh ^ 2 ^ (m + 1 + 1) * Z) :
    ‖∑ n, Wh g α ε K n‖ ≤ 2 * rh ^ 2 * Z * ∑ sx : Bool, ∑ sy : Bool,
      (G (wt (α ^ 2) (ε * rh) (Real.sqrt 2) K) g.k1 g.x1 (Fintype.card (Head (2 ^ (m + 1 + 1)) Λ) + 1) (nxt g.k0 (g.x0, sx))
          * G (wt (α ^ 2) (ε * rh) (Real.sqrt 2) K) g.k1 g.y1 (Fintype.card (Head (2 ^ (m + 1 + 1)) Λ) + 1) (nxt g.k0 (g.y0, sy))
        + G (wt (α ^ 2) (ε * rh) (Real.sqrt 2) K) g.k1 g.y1 (Fintype.card (Head (2 ^ (m + 1 + 1)) Λ) + 1) (nxt g.k0 (g.x0, sx))
          * G (wt (α ^ 2) (ε * rh) (Real.sqrt 2) K) g.k1 g.x1 (Fintype.card (Head (2 ^ (m + 1 + 1)) Λ) + 1) (nxt g.k0 (g.y0, sy))) := by
  have hZ0 : 0 ≤ Z := hZ ▸ Sm_nonneg _ _
  refine two_curves (q := qc) (g := g) (W := Wh g α ε K) (fun n hn k => ?_)
    (fun st => wt_nonneg (by positivity) (by positivity) (Real.sqrt_nonneg 2) hK0 st) (fun h => rfl) (by positivity)
    fun sx sy γ hγ hx hy => weights_bound m g h0 h1 hε hK hK0 hKs hrh hZ hcd sx sy γ hγ hx hy
  exact YY_border g α ε hK (prod_ne_zero_iff.1 hn k (mem_univ k))

end ZeroConductivity
