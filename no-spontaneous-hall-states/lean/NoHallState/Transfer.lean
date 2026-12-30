/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.Source

/-!
# From the pressure to the equilibrium states of the infinite lattice

`transfer`: if a periodic source for `ζ (∑_s c*_{xs} c_{ys} - δ_xy)` + adjoint raises `log Tr e^{-βH}` only by `o(l) |V|`, then this operator has
mean zero in every periodic equilibrium state.  Only the variational principle in finite sets and the definition of equilibrium are used.
-/

open Matrix Finset Filter Topology
open NormedSpace (exp)
open scoped ComplexConjugate ComplexOrder Kronecker

namespace NoHallState

variable {d n : ℕ}

/-- The source `∑_k (ζ ∑_s c*_{x+pk,s} c_{y+pk,s} + adjoint)` in `V`, minus its value for one electron at every site. -/
noncomputable def JV (p : ℕ) (ζ : ℂ) (x y : Site d n) (V : Finset (Site d n)) : Matrix (Conf V) (Conf V) ℂ :=
  Q (res V (src p ζ x y) ⊗ₖ 1) - trace (res V (src p ζ x y)) • 1

theorem JV_herm (p : ℕ) (ζ : ℂ) (x y : Site d n) (V : Finset (Site d n)) : (JV p ζ x y V).IsHermitian := by
  refine (Q_herm (kron_herm (src_herm p ζ x y V) conjTranspose_one)).sub ?_
  rw [IsHermitian, conjTranspose_smul, conjTranspose_one, ← trace_conjTranspose, (src_herm p ζ x y V).eq]

/-- `∑_s ⟨c*_{xs} c_{ys}⟩ - δ_xy`. -/
noncomputable def LState.dev (ω : LState d n) (x y : Site d n) : ℂ := ω.bond x y - if x = y then 1 else 0

theorem LState.dev_symm (ω : LState d n) (x y : Site d n) : ω.dev y x = conj (ω.dev x y) := by
  rw [LState.dev, LState.dev, map_sub, ω.bond_symm x y, apply_ite conj, map_one, map_zero]
  congr 1; exact if_congr eq_comm rfl rfl

theorem LState.dev_shift (ω : LState d n) {k : Fin d → ℤ} (h : ∀ w, ω.mean (shiftWord k w) = ω.mean w) (x y : Site d n) :
    ω.dev (shift k x) (shift k y) = ω.dev x y := by
  rw [LState.dev, LState.dev, ω.bond_shift h]
  congr 1; exact if_congr (shift_inj k).eq_iff rfl rfl

open Classical in
/-- The number of translates of `(x, y)` in `V`. -/
noncomputable def cnt (p : ℕ) (x y : Site d n) (V : Finset (Site d n)) : ℕ := ((V ×ˢ V).filter fun q => Orb p x y q.1 q.2).card

theorem cnt_symm (p : ℕ) (x y : Site d n) (V : Finset (Site d n)) : cnt p y x V = cnt p x y V := by
  classical
  refine card_bij' (fun q _ => q.swap) (fun q _ => q.swap) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro q hq; rw [mem_filter, mem_product] at hq ⊢; exact ⟨hq.1.symm, Orb.swap.1 hq.2⟩
  · intro q hq; rw [mem_filter, mem_product] at hq ⊢; exact ⟨hq.1.symm, Orb.swap.1 hq.2⟩

/-- The mean of the source. -/
theorem mean_JV (ω : LState d n) {p : ℕ} (hper : ∀ (k : Fin d → ℤ) (w : List (Letter d n)), ω.mean (shiftWord ((p : ℤ) • k) w) = ω.mean w)
    (ζ : ℂ) (x y : Site d n) (V : Finset (Site d n)) :
    trace (ω.ρ V * JV p ζ x y V) = ((cnt p x y V * (2 * (ζ * ω.dev x y).re) : ℝ) : ℂ) := by
  classical
  have e1 : trace (ω.ρ V * JV p ζ x y V) = ∑ u ∈ V, ∑ v ∈ V, src p ζ x y u v * ω.dev u v := by
    rw [JV, Matrix.mul_sub, trace_sub, ω.mean_Q, Matrix.mul_smul, trace_smul, Matrix.mul_one, ω.tr, smul_eq_mul, mul_one]
    have : trace (res V (src p ζ x y)) = ∑ u ∈ V, ∑ v ∈ V, src p ζ x y u v * (if u = v then 1 else 0) := by
      rw [trace, ← sum_coe_sort V]
      refine sum_congr rfl fun u _ => ?_
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, u.2, if_true]; rfl
    rw [this, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun v _ => by rw [LState.dev]; ring
  have e2 : ∀ (x y : Site d n) (z : ℂ), ∑ u ∈ V, ∑ v ∈ V, (if Orb p x y u v then z else 0) * ω.dev u v = cnt p x y V * (z * ω.dev x y) := by
    intro x y z
    rw [← sum_product', cnt]
    simp only [ite_mul, zero_mul]
    rw [← sum_filter, sum_congr rfl (g := fun _ => z * ω.dev x y), sum_const, nsmul_eq_mul]
    rintro ⟨u, v⟩ h
    obtain ⟨k, h1, h2⟩ := (mem_filter.1 h).2
    dsimp only at h1 h2 ⊢
    rw [h1, h2, ω.dev_shift (hper k)]
  rw [e1]
  simp only [src, add_mul, sum_add_distrib]
  rw [e2, e2, cnt_symm, ω.dev_symm x y, ← mul_add, ← map_mul, Complex.add_conj]
  push_cast; ring

/-- There are many translates in a large cube. -/
theorem cnt_large {p : ℕ} (hp : 0 < p) (x y : Site d n) (j : ℕ) :
    (box d n (p * j + max (nm x.cell) (nm y.cell))).card ≤ (p + 2 * max (nm x.cell) (nm y.cell) + 1) ^ d * n
      * cnt p x y (box d n (p * j + max (nm x.cell) (nm y.cell))) := by
  classical
  set D := max (nm x.cell) (nm y.cell) with hD
  have hsm : ∀ k ∈ cube d j, nm ((p : ℤ) • k) ≤ p * j := by
    intro k hk
    rw [nm_le]; intro i
    rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (nm_le.1 (mem_cube.1 hk) i)
  have h1 : (cube d j).card ≤ cnt p x y (box d n (p * j + D)) := by
    refine card_le_card_of_injOn (fun k => (shift ((p : ℤ) • k) x, shift ((p : ℤ) • k) y)) (fun k hk => ?_) fun k _ k' _ h => ?_
    · have hk' := hsm k hk
      refine mem_filter.2 ⟨mem_product.2 ⟨mem_box.2 ?_, mem_box.2 ?_⟩, k, rfl, rfl⟩
      · have := nm_add x.cell ((p : ℤ) • k); have := le_max_left (nm x.cell) (nm y.cell); simp only [shift]; omega
      · have := nm_add y.cell ((p : ℤ) • k); have := le_max_right (nm x.cell) (nm y.cell); simp only [shift]; omega
    · have h2 := congrArg (fun q => (Prod.fst q).cell) h
      simp only [shift] at h2
      have h3 := add_left_cancel h2
      ext i
      have h4 := congrFun h3 i
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h4
      exact mul_left_cancel₀ (by exact_mod_cast hp.ne') h4
  rw [card_cube] at h1
  rw [card_box]
  have h5 : 2 * (p * j + D) + 1 ≤ (p + 2 * D + 1) * (2 * j + 1) := by nlinarith [Nat.zero_le (p + 2 * D * (2 * j)), Nat.zero_le (D * j)]
  calc (2 * (p * j + D) + 1) ^ d * n ≤ ((p + 2 * D + 1) * (2 * j + 1)) ^ d * n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h5 d)
    _ = (p + 2 * D + 1) ^ d * n * (2 * j + 1) ^ d := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ h1

/-- **The transfer to equilibrium states.** -/
theorem transfer {H : ∀ V : Finset (Site d n), Matrix (Conf V) (Conf V) ℂ} (hH : ∀ V, (H V).IsHermitian) {β : ℝ} (hβ : 0 < β) {ω : LState d n}
    {p : ℕ} (hp : 0 < p) (hper : ∀ (k : Fin d → ℤ) (w : List (Letter d n)), ω.mean (shiftWord ((p : ℤ) • k) w) = ω.mean w)
    (he : IsEquilibrium H β ω) (ζ : ℂ) (x y : Site d n)
    (hb : ∀ η : ℝ, 0 < η → ∃ l₁ : ℝ, 0 < l₁ ∧ ∀ l : ℝ, |l| ≤ l₁ → ∀ V : Finset (Site d n),
      Real.log (Zp (-((β : ℂ) • (H V + (l : ℂ) • JV p ζ x y V)))) ≤ Real.log (Zp (-((β : ℂ) • H V))) + η * |l| * V.card) :
    (ζ * ω.dev x y).re = 0 := by
  by_contra hv
  set v : ℝ := 2 * (ζ * ω.dev x y).re with hvdef
  have hv0 : v ≠ 0 := mul_ne_zero two_ne_zero hv
  have hva : 0 < |v| := abs_pos.2 hv0
  set D := max (nm x.cell) (nm y.cell) with hD
  set C : ℝ := (((p + 2 * D + 1) ^ d * n : ℕ) : ℝ) with hC
  have hn : 0 < n := x.orb.pos
  have hC0 : 0 < C := by rw [hC]; exact_mod_cast Nat.mul_pos (pow_pos (by omega) d) hn
  obtain ⟨l₁, hl₁, hbd⟩ := hb (β * |v| / (2 * C)) (by positivity)
  -- the sign of the source
  obtain ⟨l, hl, hlv⟩ : ∃ l : ℝ, |l| = l₁ ∧ -(l * v) = l₁ * |v| := by
    rcases lt_or_gt_of_ne hv0 with h | h
    · exact ⟨l₁, abs_of_pos hl₁, by rw [abs_of_neg h]; ring⟩
    · exact ⟨-l₁, by rw [abs_neg, abs_of_pos hl₁], by rw [abs_of_pos h]; ring⟩
  set B : ℕ → Finset (Site d n) := fun j => box d n (p * j + D) with hB
  have hcard : ∀ j, (0 : ℝ) < (B j).card := by
    intro j; rw [hB]; simp only [card_box]; exact_mod_cast Nat.mul_pos (pow_pos (by omega) d) hn
  set a : ℕ → ℝ := fun j => (β * (trace (ω.ρ (B j) * H (B j))).re - entropy (ω.pos (B j)).1 + Real.log (Zp (-((β : ℂ) • H (B j))))) / (B j).card with ha
  have hlim : Tendsto a atTop (𝓝 0) := by
    have : Tendsto (fun j : ℕ => p * j + D) atTop atTop := tendsto_atTop_mono (fun j => by
      have := Nat.le_mul_of_pos_left j hp
      change j ≤ p * j + D; omega) tendsto_id
    exact he.comp this
  have key : ∀ j, β * l₁ * |v| / (2 * C) ≤ a j := by
    intro j
    have g := gibbs_variational (ω.pos (B j)) (ω.tr (B j)) (K := -((β : ℂ) • (H (B j) + (l : ℂ) • JV p ζ x y (B j))))
      (IsHermitian.neg (IsHermitian.smul ((hH _).add (IsHermitian.smul (JV_herm p ζ x y _) (Complex.conj_ofReal l))) (Complex.conj_ofReal β)))
    have e : (trace (ω.ρ (B j) * -((β : ℂ) • (H (B j) + (l : ℂ) • JV p ζ x y (B j))))).re
        = -(β * (trace (ω.ρ (B j) * H (B j))).re) + β * (l₁ * |v|) * cnt p x y (B j) := by
      rw [Matrix.mul_neg, trace_neg, Matrix.mul_smul, trace_smul, Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, mean_JV ω hper,
        smul_eq_mul, smul_eq_mul, ← Complex.ofReal_mul, Complex.neg_re, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, ← hvdef, ← hlv]
      ring
    have h1 := hbd l hl.le (B j)
    rw [hl] at h1
    rw [e] at g
    have h2 : ((B j).card : ℝ) ≤ C * cnt p x y (B j) := by rw [hC]; exact_mod_cast cnt_large hp x y j
    have h3 : ((B j).card : ℝ) / C ≤ cnt p x y (B j) := by rw [div_le_iff₀ hC0]; linarith
    have h4 : β * (l₁ * |v|) * (((B j).card : ℝ) / C) ≤ β * (l₁ * |v|) * cnt p x y (B j) := mul_le_mul_of_nonneg_left h3 (by positivity)
    rw [ha, le_div_iff₀ (hcard j)]
    have h5 : β * |v| / (2 * C) * l₁ * (B j).card = β * (l₁ * |v|) * (((B j).card : ℝ) / C) - β * l₁ * |v| / (2 * C) * (B j).card := by
      field_simp; ring
    linarith
  have := ge_of_tendsto' hlim key
  have : 0 < β * l₁ * |v| / (2 * C) := by positivity
  linarith

end NoHallState
