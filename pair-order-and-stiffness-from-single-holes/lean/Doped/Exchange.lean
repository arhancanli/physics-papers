import Doped.Bosons

/-!
# The exchange inequality

`u ≥ 0` is a normalised ground state of hard-core bosons, `τ` the exchange of the contents of two neighbouring sites. If a set of configurations
has a small weight under `u²`, so has its image under `τ` (`exch`), uniformly in the lattice and the number of bosons.
-/

open Finset BoseHubbard
open scoped ComplexConjugate InnerProductSpace Pointwise

namespace Doped
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- A real function on the configurations as a state. -/
noncomputable def rv (u : Finset Λ → ℝ) : Hc Λ := WithLp.toLp 2 fun S => (u S : ℂ)
theorem rv_ap (u : Finset Λ → ℝ) (S : Finset Λ) : rv u S = (u S : ℂ) := rfl

/-- The mean of one hop. -/
noncomputable def K (u : Finset Λ → ℝ) (x y : Λ) : ℝ := ∑ S : Finset Λ, if x ∈ S ∨ y ∈ S then 0 else u (insert x S) * u (insert y S)

theorem K_symm (u : Finset Λ → ℝ) (x y : Λ) : K u x y = K u y x :=
  sum_congr rfl fun S _ => by simp only [or_comm, mul_comm]

theorem en_rv (M : HB Λ) (u : Finset Λ → ℝ) : en M.H (rv u) = -∑ x, ∑ y, M.t x y * K u x y := by
  rw [en_HB]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [hc_inner, Complex.re_sum, K]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  rw [cB_ap, cB_ap, rv_ap, rv_ap]
  by_cases hx : x ∈ S
  · simp [hx]
  by_cases hy : y ∈ S
  · simp [hy]
  rw [if_neg hx, if_neg hy, if_neg (by tauto), Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- A nonnegative normalised ground state, as a real function. -/
structure Low (M : HB Λ) (N : ℕ) (u : Finset Λ → ℝ) : Prop where
  pos : ∀ S, 0 ≤ u S
  one : ∑ S, u S ^ 2 = 1
  supp : ∀ S, #S ≠ N → u S = 0
  low : en M.H (rv u) ≤ M.E N

theorem low_of_gs {M : HB Λ} {N : ℕ} {f : Hc Λ} (h : M.GS N f) : Low M N (fun S => (f S).re) ∧ f = rv fun S => (f S).re := by
  have e : f = rv fun S => (f S).re := hc_ext fun S => Complex.ext (by rw [rv_ap]; simp) (by rw [rv_ap]; simpa using (h.nonneg S).1)
  refine ⟨⟨fun S => (h.nonneg S).2, ?_, fun S hS => ?_, ?_⟩, e⟩
  · have h1 := EuclideanSpace.norm_sq_eq f
    rw [h.norm, one_pow] at h1
    rw [h1]
    refine sum_congr rfl fun S _ => ?_
    conv_rhs => rw [e, rv_ap, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · show (f S).re = 0
    rw [h.mem S hS]; rfl
  · rw [← e, en_eig h.eig, h.norm]; simp

theorem mem_sw (a b x : Λ) (S : Finset Λ) : x ∈ Equiv.swap a b • S ↔ Equiv.swap a b x ∈ S := by
  rw [← Finset.inv_smul_mem_iff, Equiv.swap_inv, Equiv.Perm.smul_def]

theorem sw_sw (a b : Λ) (S : Finset Λ) : Equiv.swap a b • Equiv.swap a b • S = S := by
  rw [← mul_smul, Equiv.swap_mul_self, one_smul]

theorem sw_fix {a b : Λ} {S : Finset Λ} (h : a ∈ S ↔ b ∈ S) : Equiv.swap a b • S = S := by
  ext x
  rw [mem_sw]
  by_cases ha : x = a
  · rw [ha, Equiv.swap_apply_left]; exact h.symm
  by_cases hb : x = b
  · rw [hb, Equiv.swap_apply_right]; exact h
  · rw [Equiv.swap_apply_of_ne_of_ne ha hb]

theorem sw_insert {a b : Λ} {S : Finset Λ} (ha : a ∉ S) (hb : b ∉ S) : Equiv.swap a b • insert a S = insert b S := by
  rw [Finset.smul_finset_insert, Equiv.Perm.smul_def, Equiv.swap_apply_left, sw_fix (iff_of_false ha hb)]

theorem sum_act (π : Equiv.Perm Λ) (g : Finset Λ → ℝ) : ∑ S, g (π • S) = ∑ S, g S := Equiv.sum_comp (MulAction.toPerm π) g

theorem K_act (u : Finset Λ → ℝ) (π : Equiv.Perm Λ) (x y : Λ) : K (fun S => u (π • S)) x y = K u (π x) (π y) := by
  rw [K, K]
  conv_rhs => rw [← Equiv.sum_comp (MulAction.toPerm π)]
  refine sum_congr rfl fun S _ => ?_
  have e : ∀ z, (π z ∈ π • S) = (z ∈ S) := fun z => propext (Finset.smul_mem_smul_finset_iff π)
  simp only [e, Finset.smul_finset_insert, Equiv.Perm.smul_def, MulAction.toPerm_apply]

/-- Half of the configurations in which exactly one of two sites is occupied. -/
theorem K_half (u : Finset Λ → ℝ) {a b : Λ} (hab : a ≠ b) :
    K u a b = ∑ S ∈ univ.filter (fun S : Finset Λ => a ∈ S ∧ b ∉ S), u S * u (Equiv.swap a b • S) := by
  rw [K, ← sum_filter_add_sum_filter_not univ fun S : Finset Λ => a ∈ S ∨ b ∈ S, sum_eq_zero fun S hS => if_pos (mem_filter.mp hS).2, zero_add]
  refine sum_nbij' (fun S => insert a S) (fun S => S.erase a) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    have h := (mem_filter.mp hS).2
    push_neg at h
    simp [h.2, hab.symm]
  · intro S hS
    have h := (mem_filter.mp hS).2
    simp [h.2]
  · intro S hS
    have h := (mem_filter.mp hS).2
    push_neg at h
    exact erase_insert h.1
  · intro S hS
    exact insert_erase (mem_filter.mp hS).2.1
  · intro S hS
    have h := (mem_filter.mp hS).2
    rw [if_neg h]
    push_neg at h
    rw [sw_insert h.1 h.2]

theorem sum_sw (u : Finset Λ → ℝ) {a b : Λ} (hab : a ≠ b) :
    ∑ S, u S * u (Equiv.swap a b • S) = 2 * K u a b + ∑ S ∈ univ.filter (fun S : Finset Λ => (a ∈ S ↔ b ∈ S)), u S ^ 2 := by
  have h1 := K_half u hab
  have h2 := K_half u hab.symm
  rw [K_symm] at h2
  rw [two_mul]; nth_rewrite 1 [h1]; rw [h2]
  rw [← sum_filter_add_sum_filter_not univ fun S : Finset Λ => (a ∈ S ↔ b ∈ S), add_comm]
  congr 1
  · rw [← sum_filter_add_sum_filter_not _ fun S : Finset Λ => a ∈ S, filter_filter, filter_filter]
    congr 1
    · exact sum_congr (filter_congr fun S _ => by tauto) fun _ _ => rfl
    · exact sum_congr (filter_congr fun S _ => by tauto) fun S _ => by rw [Equiv.swap_comm]
  · exact sum_congr rfl fun S hS => by rw [sw_fix (mem_filter.mp hS).2, sq]

theorem sqrt_cauchy {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    (1 - l) * (a * c) + l * (b * d) ≤ √((1 - l) * a ^ 2 + l * b ^ 2) * √((1 - l) * c ^ 2 + l * d ^ 2) := by
  have h2 : 0 ≤ 1 - l := by linarith
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [mul_nonneg (mul_nonneg h0 h2) (sq_nonneg (a * d - b * c))]

section Exchange
variable {M : HB Λ} (deg : ∀ x, ∑ y, M.t x y ≤ 6) {N : ℕ} (hN : N ≤ Fintype.card Λ) {u : Finset Λ → ℝ} (hu : Low M N u)
include hN hu deg

theorem exchange {a b : Λ} (hab : 1 ≤ M.t a b) {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) (A : Finset (Finset Λ)) :
    ∑ S ∈ A, u (Equiv.swap a b • S) ^ 2 ≤ 2 / s * (√(∑ S ∈ A, u S ^ 2) + 24 * s ^ 2) := by
  have hne : a ≠ b := fun h => by rw [h, M.diag] at hab; linarith
  set τ := Equiv.swap a b with hτ
  set l := s ^ 2 with hl
  have l0 : 0 ≤ l := sq_nonneg _
  have l1 : l ≤ 1 / 4 := by rw [hl]; nlinarith
  have l2 : 0 ≤ 1 - l := by linarith
  set q : Finset Λ → ℝ := fun S => √((1 - l) * u S ^ 2 + l * u (τ • S) ^ 2) with hq
  have q0 : ∀ S, 0 ≤ q S := fun S => Real.sqrt_nonneg _
  have qsq : ∀ S, q S ^ 2 = (1 - l) * u S ^ 2 + l * u (τ • S) ^ 2 := fun S => Real.sq_sqrt (by positivity)
  have K0 : ∀ x y, 0 ≤ K u x y := fun x y => sum_nonneg fun S _ => by
    split_ifs; exacts [le_rfl, mul_nonneg (hu.pos _) (hu.pos _)]
  have K1 : ∀ x y, K u x y ≤ 1 := fun x y => by
    have inj : ∀ z, ∑ S ∈ univ.filter (fun S : Finset Λ => z ∉ S), u (insert z S) ^ 2 ≤ 1 := fun z => by
      rw [← hu.one, ← sum_image (f := fun S => u S ^ 2) (g := fun S : Finset Λ => insert z S) (s := univ.filter fun S : Finset Λ => z ∉ S)]
      · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      · intro S hS S' hS' h
        have h1 := (mem_filter.mp hS).2
        have h2 := (mem_filter.mp hS').2
        rw [← erase_insert h1, ← erase_insert h2]; exact congrArg (fun T => erase T z) h
    have := add_le_add (inj x) (inj y)
    rw [sum_filter, sum_filter, ← sum_add_distrib] at this
    have h2 : 2 * K u x y ≤ 1 + 1 := by
      refine le_trans ?_ this
      rw [K, mul_sum]
      refine sum_le_sum fun S _ => ?_
      by_cases hx : x ∈ S
      · rw [if_pos (Or.inl hx), if_neg (not_not.mpr hx)]; split_ifs <;> simp [sq_nonneg]
      by_cases hy : y ∈ S
      · rw [if_pos (Or.inr hy), if_neg (not_not.mpr hy), if_pos hx]; simp [sq_nonneg]
      rw [if_neg (by tauto), if_pos hx, if_pos hy]
      nlinarith [sq_nonneg (u (insert x S) - u (insert y S))]
    linarith
  have Kq : ∀ x y, (1 - l) * K u x y + l * K u (τ x) (τ y) ≤ K q x y := fun x y => by
    rw [← K_act, K, K, K, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    split_ifs
    · simp
    · exact sqrt_cauchy (hu.pos _) (hu.pos _) (hu.pos _) (hu.pos _) l0 (by linarith)
  -- the trial state has no lower energy
  have var : ∑ x, ∑ y, M.t x y * K q x y ≤ ∑ x, ∑ y, M.t x y * K u x y := by
    have h1 := M.E_le hN (rv q) fun S hS => by
      have h2 : #(τ • S) ≠ N := by rwa [Finset.card_smul_finset]
      rw [rv_ap]; simp only [hq]; rw [hu.supp S hS, hu.supp _ h2]; simp
    have h2 : ‖rv q‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h3 : ∀ S, ‖rv q S‖ ^ 2 = (1 - l) * u S ^ 2 + l * u (τ • S) ^ 2 := fun S => by
        rw [rv_ap, Complex.norm_real, Real.norm_eq_abs, sq_abs, qsq]
      simp only [h3]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_act τ fun S => u S ^ 2, hu.one]; ring
    have h3 := hu.low
    rw [en_rv] at h1 h3
    rw [h2] at h1; linarith
  set D := K q a b - K u a b with hD
  have tne := M.nonneg
  have term : ∀ x y, (if x = a then (if y = b then D else 0) else 0) + (if x = b then (if y = a then D else 0) else 0)
      - l * ((if x = a then M.t x y else 0) + (if x = b then M.t x y else 0) + (if y = a then M.t x y else 0) + (if y = b then M.t x y else 0))
      ≤ M.t x y * K q x y - M.t x y * K u x y := fun x y => by
    have D0 : 0 ≤ D := by
      have := Kq a b
      rw [hτ, Equiv.swap_apply_left, Equiv.swap_apply_right, K_symm u b a] at this
      rw [hD]; linarith
    have h1 := Kq x y
    have h2 := K0 x y
    have h3 := K1 x y
    have h4 := K0 (τ x) (τ y)
    have h5 := tne x y
    have g1 : -(l * M.t x y) ≤ M.t x y * K q x y - M.t x y * K u x y := by
      have : -l ≤ K q x y - K u x y := by nlinarith [mul_nonneg l0 h4, mul_nonneg l0 (sub_nonneg.mpr h3)]
      nlinarith [mul_le_mul_of_nonneg_left this h5]
    have l5 : 0 ≤ l * M.t x y := mul_nonneg l0 h5
    by_cases xa : x = a
    · by_cases yb : y = b
      · subst xa yb
        rw [if_pos rfl, if_pos rfl, if_neg hne, if_pos rfl, if_neg hne, if_neg (Ne.symm hne), if_pos rfl]
        nlinarith [mul_le_mul_of_nonneg_right hab D0]
      · have xb : x ≠ b := fun h => hne (xa.symm.trans h)
        simp only [xa, yb, if_true, if_false] at *
        rw [if_neg hne]
        split_ifs <;> linarith
    · by_cases xb : x = b
      · by_cases ya : y = a
        · subst xb ya
          rw [if_neg hne.symm, if_pos rfl, if_pos rfl, if_neg hne.symm, if_pos rfl, if_pos rfl, if_neg hne]
          have h6 : 1 ≤ M.t x y := by rw [M.symm]; exact hab
          have h7 : K q x y - K u x y = D := by rw [hD, K_symm q, K_symm u]
          nlinarith [mul_le_mul_of_nonneg_right h6 D0]
        · rw [if_neg xa, if_pos xb, if_neg ya, if_neg xa, if_pos xb, if_neg ya]
          split_ifs <;> linarith
      · rw [if_neg xa, if_neg xb, if_neg xa, if_neg xb]
        by_cases ya : y = a
        · rw [if_pos ya]; split_ifs <;> linarith
        by_cases yb : y = b
        · rw [if_neg ya, if_pos yb]; linarith
        rw [if_neg ya, if_neg yb]
        rw [hτ, Equiv.swap_apply_of_ne_of_ne xa xb, Equiv.swap_apply_of_ne_of_ne ya yb] at h1
        nlinarith [mul_le_mul_of_nonneg_left (show K u x y ≤ K q x y by linarith) h5]
  have D1 : D ≤ 12 * l := by
    have h1 := sum_le_sum fun x (_ : x ∈ univ) => sum_le_sum fun y (_ : y ∈ univ) => term x y
    have h2 : ∑ x, ∑ y, (M.t x y * K q x y - M.t x y * K u x y) ≤ 0 := by
      simp only [sum_sub_distrib]; linarith
    have deg' : ∀ y, ∑ x, M.t x y ≤ 6 := fun y => by simpa only [M.symm _ y] using deg y
    have h3 : ∑ x, ∑ y, ((if x = a then (if y = b then D else 0) else 0) + (if x = b then (if y = a then D else 0) else 0)
      - l * ((if x = a then M.t x y else 0) + (if x = b then M.t x y else 0) + (if y = a then M.t x y else 0) + (if y = b then M.t x y else 0)))
      = D + D - l * (∑ y, M.t a y + ∑ y, M.t b y + ∑ x, M.t x a + ∑ x, M.t x b) := by
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
      have c1 : ∀ z (g : Λ → Λ → ℝ), ∑ x, ∑ y, (if x = z then g x y else 0) = ∑ y, g z y := fun z g => by
        rw [sum_comm]; exact sum_congr rfl fun y _ => by rw [sum_ite_eq' univ z fun x => g x y, if_pos (mem_univ _)]
      have c2 : ∀ z (g : Λ → Λ → ℝ), ∑ x, ∑ y, (if y = z then g x y else 0) = ∑ x, g x z := fun z g =>
        sum_congr rfl fun x _ => by rw [sum_ite_eq' univ z fun y => g x y, if_pos (mem_univ _)]
      rw [c1 a fun _ y => if y = b then D else 0, c1 b fun _ y => if y = a then D else 0, c1, c1, c2, c2, sum_ite_eq', sum_ite_eq',
        if_pos (mem_univ _), if_pos (mem_univ _)]
    rw [h3] at h1
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (deg a) (deg b)) (deg' a)) (deg' b)) l0]
  have cau : ∀ S, u S * u (τ • S) ≤ q S * q (τ • S) := fun S => by
    have := sqrt_cauchy (hu.pos S) (hu.pos (τ • S)) (hu.pos (τ • S)) (hu.pos (τ • τ • S)) l0 (by linarith)
    have e : τ • τ • S = S := sw_sw a b S
    simp only [hq]
    rw [e] at this ⊢
    nlinarith
  have D2 : ∑ S, (q S * q (τ • S) - u S * u (τ • S)) ≤ 24 * l := by
    rw [sum_sub_distrib, sum_sw q hne, sum_sw u hne]
    have : ∑ S ∈ univ.filter (fun S : Finset Λ => (a ∈ S ↔ b ∈ S)), q S ^ 2 = ∑ S ∈ univ.filter (fun S : Finset Λ => (a ∈ S ↔ b ∈ S)), u S ^ 2 :=
      sum_congr rfl fun S hS => by rw [qsq, hτ, sw_fix (mem_filter.mp hS).2]; ring
    rw [this]; linarith
  have low : ∀ S, s / 2 * u (τ • S) ^ 2 ≤ q S * q (τ • S) := fun S => by
    have e : τ • τ • S = S := sw_sw a b S
    have h1 : l * u (τ • S) ^ 2 ≤ q S ^ 2 := by rw [qsq]; nlinarith [mul_nonneg l2 (sq_nonneg (u S))]
    have h2 : (1 - l) * u (τ • S) ^ 2 ≤ q (τ • S) ^ 2 := by rw [qsq, e]; nlinarith [mul_nonneg l0 (sq_nonneg (u S))]
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (q0 _) (q0 _)) |>.2
    have h3 := mul_le_mul h1 h2 (mul_nonneg l2 (sq_nonneg _)) (sq_nonneg _)
    have h4 : (s / 2 * u (τ • S) ^ 2) ^ 2 ≤ l * u (τ • S) ^ 2 * ((1 - l) * u (τ • S) ^ 2) := by
      have : (s / 2 * u (τ • S) ^ 2) ^ 2 = l / 4 * (u (τ • S) ^ 2) ^ 2 := by rw [hl]; ring
      rw [this]
      have h5 : l / 4 ≤ l * (1 - l) := by nlinarith
      calc l / 4 * (u (τ • S) ^ 2) ^ 2 ≤ l * (1 - l) * (u (τ • S) ^ 2) ^ 2 := mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
        _ = _ := by ring
    calc _ ≤ _ := h4
      _ ≤ _ := h3
      _ = _ := by ring
  have f1 : s / 2 * ∑ S ∈ A, u (τ • S) ^ 2 ≤ ∑ S ∈ A, q S * q (τ • S) := by rw [mul_sum]; exact sum_le_sum fun S _ => low S
  have f2 : ∑ S ∈ A, (q S * q (τ • S) - u S * u (τ • S)) ≤ 24 * l :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ => sub_nonneg.mpr (cau S)).trans D2
  have f3 : ∑ S ∈ A, u S * u (τ • S) ≤ √(∑ S ∈ A, u S ^ 2) := by
    refine Real.le_sqrt_of_sq_le ((sum_mul_sq_le_sq_mul_sq A _ _).trans ?_)
    have : ∑ S ∈ A, u (τ • S) ^ 2 ≤ 1 := by
      rw [← hu.one, ← sum_act τ fun S => u S ^ 2]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    nlinarith [sum_nonneg fun S (_ : S ∈ A) => sq_nonneg (u S)]
  rw [sum_sub_distrib] at f2
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  linarith
end Exchange

end Doped
