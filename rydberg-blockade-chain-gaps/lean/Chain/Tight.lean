import Chain.Model
import Chain.Mass

/-! Uniform control near `0` of the spectra of the operators along the ring. -/

namespace Chain

open Matrix Finset Filter Topology

/-- The step matrix of one atom. -/
noncomputable def step1 (c h t : ℝ) : Matrix Bool Bool ℝ := fun p q => tau c h t p q

theorem step1_row {c h t : ℝ} (h0 : 0 ≤ h) (t0 : 0 ≤ t) (p : Bool) :
    ∑ q, step1 c h t p q ≤ Real.exp (t * (|c| + h)) := by
  have e1 : ∑ q, step1 c h t p q = (if p = true then Real.exp (t * c) else 1) * (1 + t * h) := by
    cases p <;> simp [step1, tau, Fintype.sum_bool] <;> ring
  have e2 : (if p = true then Real.exp (t * c) else 1) ≤ Real.exp (t * |c|) := by
    split_ifs
    · exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_abs_self c) t0)
    · exact Real.one_le_exp (by positivity)
  have e3 : 1 + t * h ≤ Real.exp (t * h) := by linarith [Real.add_one_le_exp (t * h)]
  have e4 : Real.exp (t * (|c| + h)) = Real.exp (t * |c|) * Real.exp (t * h) := by rw [← Real.exp_add, mul_add]
  rw [e1, e4]
  exact mul_le_mul e2 e3 (by positivity) (Real.exp_pos _).le

theorem step1_pow_nonneg {c h t : ℝ} (h0 : 0 ≤ h) (t0 : 0 ≤ t) (k : ℕ) : ∀ p q, 0 ≤ (step1 c h t ^ k) p q := by
  induction k with
  | zero => intro p q; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    intro p q; rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun j _ => mul_nonneg (ih p j) (tau_nonneg h0 t0 _ _)

theorem step1_pow_row {c h t : ℝ} (h0 : 0 ≤ h) (t0 : 0 ≤ t) (k : ℕ) :
    ∀ p, ∑ q, (step1 c h t ^ k) p q ≤ Real.exp (t * (|c| + h)) ^ k := by
  induction k with
  | zero => intro p; simp [Matrix.one_apply]
  | succ k ih =>
    intro p
    have e : ∑ q, (step1 c h t ^ (k + 1)) p q = ∑ j, (step1 c h t ^ k) p j * ∑ q, step1 c h t j q := by
      simp only [pow_succ, Matrix.mul_apply, mul_sum]; exact sum_comm
    rw [e, pow_succ]
    calc _ ≤ ∑ j, (step1 c h t ^ k) p j * Real.exp (t * (|c| + h)) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (step1_row h0 t0 j) (step1_pow_nonneg h0 t0 k p j)
      _ = (∑ j, (step1 c h t ^ k) p j) * Real.exp (t * (|c| + h)) := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (ih p) (Real.exp_pos _).le

/-- The bound of all total masses, for every number of time steps. -/
noncomputable def mass (c h : ℝ) : ℝ := 2 * Real.exp (|c| + h)

theorem wt_sum_le (m : ℕ) {c h : ℝ} (h0 : 0 ≤ h) :
    ∑ p, wt m c h (1 / ((m : ℝ) + 1)) p ≤ mass c h := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have t0 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
  have e := trace_pow_cycle (step1 c h (1 / ((m : ℝ) + 1))) m
  have e' : ∑ p, wt m c h (1 / ((m : ℝ) + 1)) p = trace (step1 c h (1 / ((m : ℝ) + 1)) ^ (m + 1)) := e.symm
  rw [e']
  calc _ ≤ ∑ p, ∑ q, (step1 c h (1 / ((m : ℝ) + 1)) ^ (m + 1)) p q :=
        sum_le_sum fun p _ => single_le_sum (f := fun q => (step1 c h (1 / ((m : ℝ) + 1)) ^ (m + 1)) p q)
          (fun q _ => step1_pow_nonneg h0 t0 _ p q) (mem_univ p)
    _ ≤ ∑ _p : Bool, Real.exp (1 / ((m : ℝ) + 1) * (|c| + h)) ^ (m + 1) :=
        sum_le_sum fun p _ => step1_pow_row h0 t0 _ p
    _ = mass c h := by
        rw [← Real.exp_nat_mul, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
        unfold mass; push_cast; congr 2; field_simp

/-- The mass of histories that flip in the time step `i` is at most `t h` times the total bound. -/
theorem wt_flip_le (m : ℕ) {c h : ℝ} (h0 : 0 ≤ h) (i : Fin (m + 1)) :
    ∑ p, wt m c h (1 / ((m : ℝ) + 1)) p * (if p i ≠ p (i + 1) then 1 else 0) ≤ 1 / ((m : ℝ) + 1) * h * mass c h := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set t := 1 / ((m : ℝ) + 1) with ht
  have t0 : 0 ≤ t := by positivity
  -- turn the history so that `i` becomes the last step
  let ρ : (Fin (m + 1) → Bool) ≃ (Fin (m + 1) → Bool) := (Equiv.addRight (Fin.last m - i)).arrowCongr (Equiv.refl _)
  have hρ : ∀ p x, ρ p x = p (x - (Fin.last m - i)) := fun p x => by
    show p ((Equiv.addRight (Fin.last m - i)).symm x) = _
    rw [Equiv.addRight_symm, Equiv.coe_addRight, sub_eq_add_neg x]
  have hw : ∀ p, wt m c h t (ρ p) = wt m c h t p := fun p => by
    unfold wt
    simp only [hρ]
    rw [← (Equiv.subRight (Fin.last m - i)).prod_comp fun x => tau c h t (p x) (p (x + 1))]
    exact prod_congr rfl fun x _ => by simp only [Equiv.subRight_apply]; rw [sub_add_eq_add_sub]
  have e1 : ∑ p, wt m c h t p * (if p i ≠ p (i + 1) then (1 : ℝ) else 0) =
      ∑ p, wt m c h t p * (if p (Fin.last m) ≠ p 0 then (1 : ℝ) else 0) := by
    rw [← ρ.sum_comp fun p => wt m c h t p * (if p (Fin.last m) ≠ p 0 then (1 : ℝ) else 0)]
    refine sum_congr rfl fun p _ => ?_
    have a1 : Fin.last m - (Fin.last m - i) = i := by abel
    have a2 : (0 : Fin (m + 1)) - (Fin.last m - i) = i + 1 := by
      have : (0 : Fin (m + 1)) = Fin.last m + 1 := (Fin.last_add_one m).symm
      rw [this]; abel
    rw [hw, hρ, hρ, a1, a2]
  have e2 : ∀ p : Fin (m + 1) → Bool, wt m c h t p * (if p (Fin.last m) ≠ p 0 then (1 : ℝ) else 0) =
      (∏ j : Fin m, step1 c h t (p j.castSucc) (p j.succ)) *
        (tau c h t (p (Fin.last m)) (p 0) * if p (Fin.last m) ≠ p 0 then (1 : ℝ) else 0) := fun p => by
    unfold wt
    rw [prod_cycle m fun x y => tau c h t (p x) (p y)]; rw [mul_assoc]; rfl
  rw [e1, sum_congr rfl fun p _ => e2 p,
    sum_paths (step1 c h t) m fun a b => tau c h t b a * if b ≠ a then (1 : ℝ) else 0]
  have e3 : ∀ a b : Bool, tau c h t b a * (if b ≠ a then (1 : ℝ) else 0) ≤ t * h * Real.exp (t * (|c| + h)) := fun a b => by
    by_cases hab : b = a
    · rw [if_neg (not_not.2 hab), mul_zero]; positivity
    · rw [if_pos hab, mul_one]
      unfold tau
      rw [if_neg hab, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      split_ifs
      · refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ t0); linarith [le_abs_self c]
      · exact Real.one_le_exp (by positivity)
  calc _ ≤ ∑ a, ∑ b, (step1 c h t ^ m) a b * (t * h * Real.exp (t * (|c| + h))) :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (e3 a b) (step1_pow_nonneg h0 t0 m a b)
    _ = (∑ a, ∑ b, (step1 c h t ^ m) a b) * (t * h * Real.exp (t * (|c| + h))) := by simp only [sum_mul]
    _ ≤ (∑ _a : Bool, Real.exp (t * (|c| + h)) ^ m) * (t * h * Real.exp (t * (|c| + h))) :=
        mul_le_mul_of_nonneg_right (sum_le_sum fun a _ => step1_pow_row h0 t0 m a) (by positivity)
    _ = t * h * (2 * Real.exp (t * (|c| + h)) ^ (m + 1)) := by
        rw [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, pow_succ]; push_cast; ring
    _ = t * h * mass c h := by
        rw [← Real.exp_nat_mul]; unfold mass
        have : ((m + 1 : ℕ) : ℝ) * (t * (|c| + h)) = |c| + h := by rw [ht]; push_cast; field_simp
        rw [this]

/-! ### Blocks of time steps -/

/-- The history is not constant in block `i` (blocks of length `l`). -/
def Mixed {m : ℕ} (l : ℕ) (p : Fin (m + 1) → Bool) (i : ℕ) : Prop :=
  ∃ x : Fin m, x.val / l = i ∧ p x.castSucc ≠ p x.succ

theorem mixed_of_ne {m l i : ℕ} (p : Fin (m + 1) → Bool) {a b : Fin (m + 1)} (hab : a ≤ b) (ha : a.val / l = i)
    (hb : b.val / l = i) (hne : p a ≠ p b) : Mixed l p i := by
  by_contra hc
  have key : ∀ k (hk : a.val + k < m + 1), a.val + k ≤ b.val → p ⟨a.val + k, hk⟩ = p a := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro hk hkb
      rw [← ih (by omega) (by omega)]
      by_contra h
      refine hc ⟨⟨a.val + k, by omega⟩, ?_, fun h' => h ?_⟩
      · refine le_antisymm ?_ ?_
        · rw [← hb]; exact Nat.div_le_div_right (by simp only; omega)
        · rw [← ha]; exact Nat.div_le_div_right (by simp only; omega)
      · exact h'.symm
  have hle : a.val ≤ b.val := hab
  have := key (b.val - a.val) (by omega) (by omega)
  refine hne (this.symm.trans ?_)
  congr 1; ext; simp only; omega

theorem mixed_of_ne' {m l i : ℕ} (p : Fin (m + 1) → Bool) {a b : Fin (m + 1)} (ha : a.val / l = i)
    (hb : b.val / l = i) (hne : p a ≠ p b) : Mixed l p i := by
  rcases le_total a b with h | h
  · exact mixed_of_ne p h ha hb hne
  · exact mixed_of_ne p h hb ha (Ne.symm hne)

open Classical in
/-- Which blocks a history touches. -/
noncomputable def cls {m : ℕ} (l R : ℕ) (p : Fin (m + 1) → Bool) : Fin R → Bool := fun i =>
  decide (∃ x : Fin (m + 1), x.val / l = i ∧ p x = true)

open Classical in
theorem kernel_error {m l R : ℕ} (hR : ∀ x : Fin (m + 1), x.val / l < R) (p q : Fin (m + 1) → Bool) :
    ((if Fits p q then (1 : ℝ) else 0) - if (∀ i, ¬ (cls l R p i = true ∧ cls l R q i = true)) then 1 else 0) ^ 2 ≤
      ∑ i : Fin R, (if Mixed l p i then (1 : ℝ) else 0) * if Mixed l q i then 1 else 0 := by
  have hnn : 0 ≤ ∑ i : Fin R, (if Mixed l p i then (1 : ℝ) else 0) * if Mixed l q i then 1 else 0 :=
    sum_nonneg fun i _ => by split_ifs <;> norm_num
  by_cases h1 : ∀ i, ¬ (cls l R p i = true ∧ cls l R q i = true)
  · have h2 : Fits p q := fun x hx => h1 ⟨x.val / l, hR x⟩
      ⟨decide_eq_true ⟨x, rfl, hx.1⟩, decide_eq_true ⟨x, rfl, hx.2⟩⟩
    rw [if_pos h1, if_pos h2]; simpa using hnn
  · rw [if_neg h1]
    by_cases h2 : Fits p q
    · rw [if_pos h2]
      push Not at h1
      obtain ⟨i, hp, hq⟩ := h1
      obtain ⟨a, ha, hpa⟩ := of_decide_eq_true hp
      obtain ⟨b, hb, hqb⟩ := of_decide_eq_true hq
      have hpb : p b ≠ true := fun h => h2 b ⟨h, hqb⟩
      have hqa : q a ≠ true := fun h => h2 a ⟨hpa, h⟩
      have m1 : Mixed l p i := mixed_of_ne' p ha hb (fun h => hpb (h ▸ hpa))
      have m2 : Mixed l q i := mixed_of_ne' q ha hb (fun h => hqa (h.trans hqb))
      have := single_le_sum (f := fun i : Fin R => (if Mixed l p i then (1 : ℝ) else 0) * if Mixed l q i then 1 else 0)
        (fun i _ => by split_ifs <;> norm_num) (mem_univ i)
      simp only [if_pos m1, if_pos m2] at this
      norm_num at this ⊢; exact this
    · rw [if_neg h2]; simpa using hnn

open Classical in
theorem wt_mixed_le (m l : ℕ) (hl : 0 < l) {c h : ℝ} (h0 : 0 ≤ h) (i : ℕ) :
    ∑ p, wt m c h (1 / ((m : ℝ) + 1)) p * (if Mixed l p i then 1 else 0) ≤ l * (1 / ((m : ℝ) + 1) * h * mass c h) := by
  have t0 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
  set B : Finset (Fin m) := univ.filter fun x => x.val / l = i with hB
  have hcard : B.card ≤ l := by
    have : B.card ≤ (Finset.Ico (l * i) (l * i + l)).card := by
      refine card_le_card_of_injOn (fun x => x.val) (fun x hx => ?_) fun x _ y _ hxy => Fin.ext hxy
      have hx' : x.val / l = i := (mem_filter.1 hx).2
      have h1 := Nat.div_add_mod x.val l
      have h2 := Nat.mod_lt x.val hl
      rw [hx'] at h1
      simp only [coe_Ico, Set.mem_Ico]; omega
    simpa using this
  have h1 : ∀ p : Fin (m + 1) → Bool, (if Mixed l p i then (1 : ℝ) else 0) ≤
      ∑ x ∈ B, if p x.castSucc ≠ p (x.castSucc + 1) then 1 else 0 := fun p => by
    have hnn : ∀ x ∈ B, (0 : ℝ) ≤ if p x.castSucc ≠ p (x.castSucc + 1) then 1 else 0 := fun x _ => by split_ifs <;> norm_num
    split_ifs with hM
    · obtain ⟨x, hx, hne⟩ := hM
      have := single_le_sum hnn (show x ∈ B from mem_filter.2 ⟨mem_univ _, hx⟩)
      rw [Fin.coeSucc_eq_succ, if_pos hne] at this
      exact this
    · exact sum_nonneg hnn
  have hM0 : 0 ≤ mass c h := by unfold mass; positivity
  calc _ ≤ ∑ p, wt m c h (1 / ((m : ℝ) + 1)) p * ∑ x ∈ B, (if p x.castSucc ≠ p (x.castSucc + 1) then (1 : ℝ) else 0) :=
        sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h1 p) (wt_nonneg h0 t0 p)
    _ = ∑ x ∈ B, ∑ p, wt m c h (1 / ((m : ℝ) + 1)) p * (if p x.castSucc ≠ p (x.castSucc + 1) then (1 : ℝ) else 0) := by
        simp only [mul_sum]; exact sum_comm
    _ ≤ ∑ _x ∈ B, 1 / ((m : ℝ) + 1) * h * mass c h := sum_le_sum fun x _ => wt_flip_le m h0 x.castSucc
    _ = B.card * (1 / ((m : ℝ) + 1) * h * mass c h) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

open Classical in
/-- Uniform control near `0`: for every `η` there is an `ε` that works for all large numbers of time steps. -/
theorem ker_tight (c : ℝ) {h : ℝ} (h0 : 0 ≤ h) {η : ℝ} (hη : 0 < η) : ∃ ε, 0 < ε ∧ ∀ᶠ m : ℕ in atTop,
    ∑ i, (if |(ker_symm m c h (1 / ((m : ℝ) + 1))).eigenvalues i| ≤ ε then
      (ker_symm m c h (1 / ((m : ℝ) + 1))).eigenvalues i ^ 2 else 0) ≤ η := by
  have hM0 : 0 < mass c h := by unfold mass; positivity
  obtain ⟨R, hR⟩ := exists_nat_gt (8 * (h * mass c h) ^ 2 / η)
  have hq0 : 0 ≤ 8 * (h * mass c h) ^ 2 / η := by positivity
  have R0 : (0 : ℝ) < R := hq0.trans_lt hR
  have R0' : 0 < R := by exact_mod_cast R0
  rw [div_lt_iff₀ hη] at hR
  set ε := η / (4 * ((2 : ℝ) ^ R * mass c h)) with hε
  have ε0 : 0 < ε := by positivity
  refine ⟨ε, ε0, ?_⟩
  filter_upwards [eventually_ge_atTop R] with m hm
  set t := 1 / ((m : ℝ) + 1) with ht
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have t0 : 0 ≤ t := by positivity
  set l := (m + 1) / R + 1 with hl
  have l0 : 0 < l := Nat.succ_pos _
  have hblock : ∀ x : Fin (m + 1), x.val / l < R := fun x => by
    rw [Nat.div_lt_iff_lt_mul l0]
    have h1 := Nat.div_add_mod (m + 1) R
    have h2 := Nat.mod_lt (m + 1) R0'
    have h3 := x.2
    calc x.val < m + 1 := h3
      _ ≤ R * l := by rw [hl, Nat.mul_add, Nat.mul_one]; omega
  have hlt : (l : ℝ) * t ≤ 2 / R := by
    have h1 : ((m + 1) / R : ℕ) ≤ ((m + 1 : ℕ) : ℝ) / R := Nat.cast_div_le
    have h2 : (l : ℝ) ≤ ((m : ℝ) + 1) / R + 1 := by rw [hl]; push_cast at h1 ⊢; linarith
    have h3 : (1 : ℝ) ≤ ((m : ℝ) + 1) / R := by
      rw [le_div_iff₀ R0, one_mul]
      have : (R : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    calc (l : ℝ) * t ≤ (2 * (((m : ℝ) + 1) / R)) * t := mul_le_mul_of_nonneg_right (by linarith) t0
      _ = 2 / R := by rw [ht]; field_simp
  have hmix : ∀ i : ℕ, ∑ p, wt m c h t p * (if Mixed l p i then (1 : ℝ) else 0) ≤ 2 / R * (h * mass c h) := fun i =>
    (wt_mixed_le m l l0 h0 i).trans (by
      calc (l : ℝ) * (1 / ((m : ℝ) + 1) * h * mass c h) = (l * t) * (h * mass c h) := by rw [ht]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hlt (by positivity))
  have hmix0 : ∀ i : ℕ, 0 ≤ ∑ p, wt m c h t p * (if Mixed l p i then (1 : ℝ) else 0) := fun i =>
    sum_nonneg fun p _ => mul_nonneg (wt_nonneg h0 t0 p) (by split_ifs <;> norm_num)
  have herr : ∑ p, ∑ q, wt m c h t p * wt m c h t q * ((if Fits p q then (1 : ℝ) else 0) -
      if (∀ i, ¬ (cls l R p i = true ∧ cls l R q i = true)) then 1 else 0) ^ 2 ≤ η / 2 := by
    calc _ ≤ ∑ p, ∑ q, wt m c h t p * wt m c h t q * ∑ i : Fin R, (if Mixed l p i then (1 : ℝ) else 0) *
            if Mixed l q i then 1 else 0 :=
          sum_le_sum fun p _ => sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (kernel_error hblock p q)
            (mul_nonneg (wt_nonneg h0 t0 p) (wt_nonneg h0 t0 q))
      _ = ∑ i : Fin R, (∑ p, wt m c h t p * (if Mixed l p i then (1 : ℝ) else 0)) *
            ∑ q, wt m c h t q * (if Mixed l q i then (1 : ℝ) else 0) := by
          calc _ = ∑ p, ∑ q, ∑ i : Fin R, (wt m c h t p * (if Mixed l p i then (1 : ℝ) else 0)) * (wt m c h t q * (if Mixed l q i then (1 : ℝ) else 0)) :=
                sum_congr rfl fun p _ => sum_congr rfl fun q _ => by
                  rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
            _ = ∑ p, ∑ i : Fin R, ∑ q, (wt m c h t p * (if Mixed l p i then (1 : ℝ) else 0)) * (wt m c h t q * (if Mixed l q i then (1 : ℝ) else 0)) :=
                sum_congr rfl fun p _ => sum_comm
            _ = ∑ i : Fin R, ∑ p, ∑ q, (wt m c h t p * (if Mixed l p i then (1 : ℝ) else 0)) * (wt m c h t q * (if Mixed l q i then (1 : ℝ) else 0)) := sum_comm
            _ = _ := sum_congr rfl fun i _ => (Finset.sum_mul_sum _ _ _ _).symm
      _ ≤ ∑ _i : Fin R, (2 / R * (h * mass c h)) * (2 / R * (h * mass c h)) :=
          sum_le_sum fun i _ => mul_le_mul (hmix i) (hmix i) (hmix0 i) (by positivity)
      _ = 4 * (h * mass c h) ^ 2 / R := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; ring
      _ ≤ η / 2 := by rw [div_le_iff₀ R0]; linarith
  have main := small_mass (J := Fin R → Bool) (wt_nonneg h0 t0) (fun p q => if Fits p q then (1 : ℝ) else 0)
    (ker_symm m c h t) (fun p q => rfl) (cls l R)
    (fun i j => if (∀ x, ¬ (i x = true ∧ j x = true)) then 1 else 0) (fun i j => by split_ifs <;> norm_num) herr
    (wt_sum_le m h0) ε0.le
  refine main.trans ?_
  have hcard : ((Fintype.card (Fin R → Bool) : ℕ) : ℝ) = 2 ^ R := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  rw [hcard]
  have : 2 * ε * (2 ^ R * mass c h) = η / 2 := by rw [hε]; field_simp; ring
  linarith

end Chain
