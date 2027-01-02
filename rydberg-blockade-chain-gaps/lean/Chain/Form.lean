import Chain.Peierls

/-! The flip term bounded by the diagonal, and the partition functions of the rings of 2, 3 and 4 atoms. -/

namespace Chain

open Matrix Finset

/-- Weight of a pair of words in `2xy ≥ -(g x² + y²/g)`, `x` on the word with fewer excited atoms. -/
noncomputable def wgt {n : ℕ} (g : ℝ) (s s' : Word n) : ℝ :=
  if hammingDist s.1 s'.1 = 1 then (if ups s.1 < ups s'.1 then g else g⁻¹) else 0

theorem ham_form (n : ℕ) (Δ : ℝ) {g : ℝ} (g0 : 0 < g)
    (hne : ∀ s s' : Word n, hammingDist s.1 s'.1 = 1 → ups s.1 ≠ ups s'.1) (x : Word n → ℝ) :
    ∑ s, (-Δ * ups s.1 - 1 / 2 * ∑ s', wgt g s s') * x s ^ 2 ≤ ∑ s, ∑ s', x s * ham n Δ 1 s s' * x s' := by
  have term : ∀ s s' : Word n, (if s = s' then -Δ * ups s.1 * x s ^ 2 else 0) -
      1 / 4 * (wgt g s s' * x s ^ 2 + wgt g s' s * x s' ^ 2) ≤ x s * ham n Δ 1 s s' * x s' := fun s s' => by
    unfold wgt ham
    by_cases e : s = s'
    · subst e; rw [if_pos rfl, if_pos rfl, hammingDist_self, if_neg (by norm_num)]; apply le_of_eq; ring
    · have e' : s.1 ≠ s'.1 := fun h => e (Subtype.ext h)
      rw [if_neg e, if_neg e', hammingDist_comm s'.1 s.1]
      by_cases h1 : hammingDist s.1 s'.1 = 1
      · rw [if_pos h1, if_pos h1, if_pos h1]
        have hg : g * g⁻¹ = 1 := mul_inv_cancel₀ g0.ne'
        have gi : 0 < g⁻¹ := inv_pos.2 g0
        rcases lt_or_gt_of_ne (hne s s' h1) with h | h
        · rw [if_pos h, if_neg (not_lt.2 h.le)]
          have := mul_nonneg g0.le (sq_nonneg (x s + g⁻¹ * x s'))
          have e3 : g * (x s + g⁻¹ * x s') ^ 2 = g * x s ^ 2 + 2 * (g * g⁻¹) * (x s * x s') + (g * g⁻¹) * g⁻¹ * x s' ^ 2 := by ring
          rw [e3, hg] at this; linarith
        · rw [if_neg (not_lt.2 h.le), if_pos h]
          have := mul_nonneg g0.le (sq_nonneg (x s' + g⁻¹ * x s))
          have e3 : g * (x s' + g⁻¹ * x s) ^ 2 = g * x s' ^ 2 + 2 * (g * g⁻¹) * (x s * x s') + (g * g⁻¹) * g⁻¹ * x s ^ 2 := by ring
          rw [e3, hg] at this; linarith
      · rw [if_neg h1, if_neg h1, if_neg h1]; apply le_of_eq; ring
  refine le_trans (le_of_eq ?_) (sum_le_sum fun s _ => sum_le_sum fun s' _ => term s s')
  have a1 : ∑ s, ∑ s', wgt g s' s * x s' ^ 2 = ∑ s, ∑ s', wgt g s s' * x s ^ 2 := sum_comm
  simp only [sum_sub_distrib, ← mul_sum, sum_add_distrib, a1, Finset.sum_ite_eq, mem_univ, if_true]
  have a2 : ∀ s : Word n, (-Δ * ups s.1 - 1 / 2 * ∑ s', wgt g s s') * x s ^ 2 =
      -Δ * ups s.1 * x s ^ 2 - 1 / 2 * ∑ s', wgt g s s' * x s ^ 2 := fun s => by rw [← sum_mul]; ring
  rw [sum_congr rfl fun s _ => a2 s, sum_sub_distrib, ← mul_sum]; ring

/-- For each word: the atoms that can be excited, those that can be brought down, and no flip without a change of
the number of excited atoms. -/
def Degrees (n : ℕ) : Prop :=
  (∀ s s' : Word n, hammingDist s.1 s'.1 = 1 → ups s.1 ≠ ups s'.1) ∧
  ∀ s : Word n, (univ.filter fun s' : Word n => hammingDist s.1 s'.1 = 1 ∧ ups s.1 < ups s'.1).card + 2 * ups s.1 ≤ n + 1 ∧
    (univ.filter fun s' : Word n => hammingDist s.1 s'.1 = 1 ∧ ¬ ups s.1 < ups s'.1).card ≤ ups s.1

instance (n : ℕ) : Decidable (Degrees n) := inferInstanceAs (Decidable (_ ∧ _))

theorem degrees_two : Degrees 1 := by decide +kernel
theorem degrees_three : Degrees 2 := by decide +kernel
theorem degrees_four : Degrees 3 := by decide +kernel

theorem ups_two : (univ : Finset (Word 1)).val.map (fun s => ups s.1) = {0, 1, 1} := by decide +kernel
theorem ups_three : (univ : Finset (Word 2)).val.map (fun s => ups s.1) = {0, 1, 1, 1} := by decide +kernel
theorem ups_four : (univ : Finset (Word 3)).val.map (fun s => ups s.1) = {0, 1, 1, 1, 1, 2, 2} := by decide +kernel

theorem sum_ups {n : ℕ} {l : Multiset ℕ} (h : (univ : Finset (Word n)).val.map (fun s => ups s.1) = l) (f : ℕ → ℝ) :
    ∑ s : Word n, f (ups s.1) = (l.map f).sum := by
  rw [← h, Multiset.map_map]; rfl

theorem wgt_sum_le {n : ℕ} (hd : Degrees n) {g : ℝ} (g0 : 0 < g) (s : Word n) :
    ∑ s', wgt g s s' ≤ g * ((n : ℝ) + 1 - 2 * ups s.1) + g⁻¹ * ups s.1 := by
  have e : ∀ s', wgt g s s' = (if hammingDist s.1 s'.1 = 1 ∧ ups s.1 < ups s'.1 then g else 0) +
      if hammingDist s.1 s'.1 = 1 ∧ ¬ ups s.1 < ups s'.1 then g⁻¹ else 0 := fun s' => by
    unfold wgt
    by_cases h1 : hammingDist s.1 s'.1 = 1 <;> by_cases h2 : ups s.1 < ups s'.1 <;> simp [h1, h2]
  rw [sum_congr rfl fun s' _ => e s', sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, mul_comm _ g, mul_comm _ g⁻¹]
  obtain ⟨h1, h2⟩ := hd.2 s
  have h1' : ((univ.filter fun s' : Word n => hammingDist s.1 s'.1 = 1 ∧ ups s.1 < ups s'.1).card : ℝ) + 2 * ups s.1 ≤
      (n : ℝ) + 1 := by exact_mod_cast h1
  have h2' : ((univ.filter fun s' : Word n => hammingDist s.1 s'.1 = 1 ∧ ¬ ups s.1 < ups s'.1).card : ℝ) ≤ ups s.1 := by
    exact_mod_cast h2
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) g0.le)
    (mul_le_mul_of_nonneg_left h2' (inv_pos.2 g0).le)

/-- Upper bound of the partition function of a short ring, `u` = number of excited atoms. -/
theorem Z_upper {n : ℕ} (hd : Degrees n) {l : Multiset ℕ}
    (h : (univ : Finset (Word n)).val.map (fun s => ups s.1) = l) {Δ b : ℝ} (hΔ : 0 < Δ) (hb : 0 ≤ b) :
    ∑ i, Real.exp (-b * (ham_symm n Δ 1).eigenvalues i) ≤
      (l.map fun u : ℕ => Real.exp (b * (Δ * u + Δ / 8 * ((n : ℝ) + 1 - 2 * u) + 2 * u / Δ))).sum := by
  have g0 : 0 < Δ / 4 := by positivity
  rw [← sum_ups h]
  refine (peierls_upper (ham_symm n Δ 1) hb _ (ham_form n Δ g0 hd.1)).trans (sum_le_sum fun s _ => ?_)
  refine Real.exp_le_exp.2 ?_
  have h1 := wgt_sum_le hd g0 s
  have e : (Δ / 4)⁻¹ = 4 / Δ := inv_div _ _
  rw [e] at h1
  have h2 : -(-Δ * ups s.1 - 1 / 2 * ∑ s', wgt (Δ / 4) s s') ≤
      Δ * ups s.1 + Δ / 8 * ((n : ℝ) + 1 - 2 * ups s.1) + 2 * ups s.1 / Δ := by
    have : 2 * (ups s.1 : ℝ) / Δ = 1 / 2 * (4 / Δ * ups s.1) := by ring
    rw [this]; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hb
  linarith

theorem Z_lower {n : ℕ} {l : Multiset ℕ} (h : (univ : Finset (Word n)).val.map (fun s => ups s.1) = l) (Δ b : ℝ) :
    (l.map fun u : ℕ => Real.exp (b * (Δ * u))).sum ≤ ∑ i, Real.exp (-b * (ham_symm n Δ 1).eigenvalues i) := by
  rw [← sum_ups h]
  refine le_trans (le_of_eq (sum_congr rfl fun s _ => ?_)) (peierls_lower (ham_symm n Δ 1) b)
  congr 1; unfold ham; rw [if_pos rfl]; ring

/-- `Z ≥ 1`: the empty word has the energy `0`. -/
theorem Z_one_le (n : ℕ) (Δ b : ℝ) : 1 ≤ ∑ i, Real.exp (-b * (ham_symm n Δ 1).eigenvalues i) := by
  refine le_trans ?_ (peierls_lower (ham_symm n Δ 1) b)
  let s₀ : Word n := ⟨fun _ => false, fun _ h => by simp at h⟩
  have h := single_le_sum (f := fun s : Word n => Real.exp (-b * ham n Δ 1 s s)) (fun s _ => (Real.exp_pos _).le) (mem_univ s₀)
  refine le_trans (le_of_eq ?_) h
  have hu : ups s₀.1 = 0 := by simp [ups, s₀]
  have : ham n Δ 1 s₀ s₀ = 0 := by unfold ham; rw [if_pos rfl, hu]; simp
  simp only [this, mul_zero, Real.exp_zero]

end Chain
