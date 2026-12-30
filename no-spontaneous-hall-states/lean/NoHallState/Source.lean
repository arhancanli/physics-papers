/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.Lattice

/-!
# A periodic source for a bond spin on the infinite lattice

`src p ζ x y u v`: the coefficients of `∑_k (ζ c*_{x+pk} c_{y+pk} + conj ζ c*_{y+pk} c_{x+pk})`.
`mw`: in dimension one and two, a source of strength `l` for the third component of the bond spins raises `log Tr e^{-βH}` by at most
`η |l| |V|` if `|l| ≤ l₁(η)`, for every finite set `V` of sites and every interaction that commutes with the rotations.
-/

open Matrix Finset
open NormedSpace (exp)
open scoped ComplexConjugate Kronecker

namespace NoHallState

variable {d n : ℕ}

/-- `(u, v)` is a translate of `(x, y)` by a vector of `p ℤ^d`. -/
def Orb (p : ℕ) (x y u v : Site d n) : Prop := ∃ k : Fin d → ℤ, u = shift ((p : ℤ) • k) x ∧ v = shift ((p : ℤ) • k) y

theorem Orb.swap {p : ℕ} {x y u v : Site d n} : Orb p x y u v ↔ Orb p y x v u := exists_congr fun _ => and_comm

theorem Orb.unique {p : ℕ} {x y u v v' : Site d n} (h : Orb p x y u v) (h' : Orb p x y u v') : v = v' := by
  obtain ⟨k, h1, rfl⟩ := h
  obtain ⟨k', h2, rfl⟩ := h'
  have h3 := congrArg Site.cell (h1.symm.trans h2)
  simp only [shift] at h3 ⊢
  rw [add_left_cancel h3]

theorem Orb.diff {p : ℕ} {x y u v : Site d n} (h : Orb p x y u v) : v.cell - u.cell = y.cell - x.cell := by
  obtain ⟨k, rfl, rfl⟩ := h; simp [shift]

open Classical in
/-- The coefficients of the source. -/
noncomputable def src (p : ℕ) (ζ : ℂ) (x y u v : Site d n) : ℂ := (if Orb p x y u v then ζ else 0) + (if Orb p y x u v then conj ζ else 0)

theorem src_conj (p : ℕ) (ζ : ℂ) (x y u v : Site d n) : conj (src p ζ x y u v) = src p ζ x y v u := by
  classical
  rw [src, src, map_add, apply_ite conj, apply_ite conj, map_zero, Complex.conj_conj, add_comm]
  congr 1
  · exact if_congr Orb.swap rfl rfl
  · exact if_congr Orb.swap rfl rfl

theorem src_norm_symm (p : ℕ) (ζ : ℂ) (x y u v : Site d n) : ‖src p ζ x y u v‖ = ‖src p ζ x y v u‖ := by
  rw [← src_conj, RCLike.norm_conj]

theorem src_herm (p : ℕ) (ζ : ℂ) (x y : Site d n) (V : Finset (Site d n)) : (res V (src p ζ x y)).IsHermitian := by
  ext u v; rw [conjTranspose_apply, res, of_apply, of_apply]; exact src_conj p ζ x y v u

theorem src_near {p : ℕ} {ζ : ℂ} {x y u v : Site d n} (h : src p ζ x y u v ≠ 0) : nm (v.cell - u.cell) ≤ nm (y.cell - x.cell) := by
  classical
  by_cases h1 : Orb p x y u v
  · rw [h1.diff]
  · by_cases h2 : Orb p y x u v
    · rw [h2.diff, ← nm_neg, neg_sub]
    · exact absurd (by rw [src, if_neg h1, if_neg h2, add_zero]) h

theorem orb_row (p : ℕ) (c : ℝ) (hc : 0 ≤ c) (x y u : Site d n) (V : Finset (Site d n)) [DecidablePred fun v => Orb p x y u v] :
    ∑ v ∈ V, (if Orb p x y u v then c else 0) ≤ c := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have : (V.filter fun v => Orb p x y u v).card ≤ 1 := card_le_one.2 fun a ha b hb => (mem_filter.1 ha).2.unique (mem_filter.1 hb).2
  calc _ ≤ (1 : ℝ) * c := mul_le_mul_of_nonneg_right (by exact_mod_cast this) hc
    _ = c := one_mul c

theorem src_row (p : ℕ) (ζ : ℂ) (x y u : Site d n) (V : Finset (Site d n)) : ∑ v ∈ V, ‖src p ζ x y u v‖ ≤ 2 * ‖ζ‖ := by
  classical
  have h : ∀ v, ‖src p ζ x y u v‖ ≤ (if Orb p x y u v then ‖ζ‖ else 0) + (if Orb p y x u v then ‖ζ‖ else 0) := by
    intro v; rw [src]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> split_ifs <;> simp
  refine (sum_le_sum fun v _ => h v).trans ?_
  rw [sum_add_distrib, two_mul]
  exact add_le_add (orb_row p _ (norm_nonneg _) x y u V) (orb_row p _ (norm_nonneg _) y x u V)

/-! ### Costs -/

/-- The hopping amplitudes are bounded. -/
theorem LatticeModel.t_bdd (M : LatticeModel d n) : ∃ τ : ℝ, 0 ≤ τ ∧ ∀ x y, |M.t x y| ≤ τ := by
  refine ⟨∑ q ∈ (univ : Finset (Fin n)) ×ˢ ((univ : Finset (Fin n)) ×ˢ cube d M.range), |M.t ⟨0, q.1⟩ ⟨q.2.2, q.2.1⟩|,
    sum_nonneg fun _ _ => abs_nonneg _, fun x y => ?_⟩
  by_cases h : M.range < nm (y.cell - x.cell)
  · rw [M.t_range x y h, abs_zero]; exact sum_nonneg fun _ _ => abs_nonneg _
  · have e : M.t x y = M.t ⟨0, x.orb⟩ ⟨y.cell - x.cell, y.orb⟩ := by
      rw [← M.t_periodic x.cell ⟨0, x.orb⟩]; simp [shift]
    rw [e]
    exact single_le_sum (f := fun q : Fin n × Fin n × (Fin d → ℤ) => |M.t ⟨0, q.1⟩ ⟨q.2.2, q.2.1⟩|) (fun _ _ => abs_nonneg _)
      (a := (x.orb, y.orb, y.cell - x.cell)) (by simp [mem_cube]; omega)

/-- Sums over sites of a function of the cell. -/
theorem sum_cell_le (V : Finset (Site d n)) (G : (Fin d → ℤ) → ℝ) (hG : ∀ z, 0 ≤ G z) :
    ∑ x ∈ V, G x.cell ≤ n * ∑ z ∈ V.image Site.cell, G z := by
  have h1 : V ⊆ ((V.image Site.cell) ×ˢ (univ : Finset (Fin n))).map (siteEquiv d n).symm.toEmbedding := by
    intro x hx; rw [mem_map_equiv, Equiv.symm_symm, mem_product]
    exact ⟨mem_image_of_mem _ hx, mem_univ _⟩
  refine (sum_le_sum_of_subset_of_nonneg h1 fun x _ _ => hG _).trans (le_of_eq ?_)
  rw [sum_map, sum_product, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp [siteEquiv]

/-- The profile, centred at the cell `c`. -/
def ctr (ψ : (Fin d → ℤ) → ℝ) (c : Fin d → ℤ) (x : Site d n) : ℝ := ψ (x.cell - c)

theorem hop_cost (M : LatticeModel d n) {τ : ℝ} (hτ : ∀ x y, |M.t x y| ≤ τ) {ψ : (Fin d → ℤ) → ℝ} {ε : ℝ}
    (hψ : ∀ e, nm e ≤ M.range → ∀ F : Finset (Fin d → ℤ), ∑ z ∈ F, (ψ (z + e) - ψ z) ^ 2 ≤ ε) (c : Fin d → ℤ) (V : Finset (Site d n)) :
    ∑ x ∈ V, ∑ y ∈ V, |M.t x y| * (ctr ψ c x - ctr ψ c y) ^ 2 ≤ (box d n M.range).card * (τ * (n * ε)) := by
  have hτ0 : ∀ x : Site d n, 0 ≤ τ := fun x => (abs_nonneg _).trans (hτ x x)
  have h1 : ∀ x ∈ V, ∑ y ∈ V, |M.t x y| * (ctr ψ c x - ctr ψ c y) ^ 2
      ≤ ∑ w ∈ box d n M.range, τ * (ψ (x.cell - c + w.cell) - ψ (x.cell - c)) ^ 2 := by
    intro x _
    set B := (box d n M.range).map ⟨shift x.cell, shift_inj x.cell⟩ with hB
    have h2 : ∑ y ∈ V, |M.t x y| * (ctr ψ c x - ctr ψ c y) ^ 2 ≤ ∑ y ∈ B, |M.t x y| * (ctr ψ c x - ctr ψ c y) ^ 2 := by
      rw [← sum_filter_add_sum_filter_not V (· ∈ B)]
      have h3 : ∑ y ∈ V.filter (fun y => ¬ y ∈ B), |M.t x y| * (ctr ψ c x - ctr ψ c y) ^ 2 = 0 := by
        refine sum_eq_zero fun y hy => ?_
        rw [M.t_range x y, abs_zero, zero_mul]
        by_contra hc
        refine (mem_filter.1 hy).2 (mem_map.2 ⟨⟨y.cell - x.cell, y.orb⟩, mem_box.2 (not_lt.1 hc), ?_⟩)
        simp [shift]
      rw [h3, add_zero]
      exact sum_le_sum_of_subset_of_nonneg (fun y hy => (mem_filter.1 hy).2) fun _ _ _ => by positivity
    refine h2.trans ?_
    rw [hB, sum_map]
    refine sum_le_sum fun w _ => ?_
    refine mul_le_mul (hτ _ _) (le_of_eq ?_) (sq_nonneg _) (hτ0 x)
    simp only [ctr, shift, Function.Embedding.coeFn_mk]
    rw [show w.cell + x.cell - c = x.cell - c + w.cell by abel]; ring
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm]
  have h4 : ∀ w ∈ box d n M.range, ∑ x ∈ V, τ * (ψ (x.cell - c + w.cell) - ψ (x.cell - c)) ^ 2 ≤ τ * (n * ε) := by
    intro w hw
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hτ0 w)
    refine (sum_cell_le V (fun z => (ψ (z - c + w.cell) - ψ (z - c)) ^ 2) fun _ => sq_nonneg _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
    have h5 := hψ w.cell (mem_box.1 hw) ((V.image Site.cell).map (addRightEmbedding (-c)))
    rw [sum_map] at h5
    simpa only [addRightEmbedding_apply, ← sub_eq_add_neg] using h5
  refine (sum_le_sum h4).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul]

theorem src_cost (p : ℕ) (ζ : ℂ) (x y : Site d n) {ψ : (Fin d → ℤ) → ℝ} {B : ℝ} (hψ : ∀ F : Finset (Fin d → ℤ), ∑ z ∈ F, ψ z ^ 2 ≤ B)
    (c : Fin d → ℤ) (V : Finset (Site d n)) :
    ∑ u ∈ V, ∑ v ∈ V, ‖src p ζ x y u v‖ * (ctr ψ c u + ctr ψ c v) ^ 2 ≤ 8 * ‖ζ‖ * (n * B) := by
  have h1 : ∑ u ∈ V, ctr ψ c u ^ 2 ≤ n * B := by
    refine (sum_cell_le V (fun z => ψ (z - c) ^ 2) fun _ => sq_nonneg _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
    have h5 := hψ ((V.image Site.cell).map (addRightEmbedding (-c)))
    rw [sum_map] at h5
    simpa only [addRightEmbedding_apply, ← sub_eq_add_neg] using h5
  have h2 : ∑ u ∈ V, ∑ v ∈ V, ‖src p ζ x y u v‖ * ctr ψ c u ^ 2 ≤ 2 * ‖ζ‖ * (n * B) := by
    calc _ = ∑ u ∈ V, (∑ v ∈ V, ‖src p ζ x y u v‖) * ctr ψ c u ^ 2 := sum_congr rfl fun u _ => (sum_mul _ _ _).symm
      _ ≤ ∑ u ∈ V, (2 * ‖ζ‖) * ctr ψ c u ^ 2 := sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (src_row p ζ x y u V) (sq_nonneg _)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : ∑ u ∈ V, ∑ v ∈ V, ‖src p ζ x y u v‖ * ctr ψ c v ^ 2 ≤ 2 * ‖ζ‖ * (n * B) := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) h2
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [src_norm_symm]
  calc _ ≤ ∑ u ∈ V, ∑ v ∈ V, (2 * (‖src p ζ x y u v‖ * ctr ψ c u ^ 2) + 2 * (‖src p ζ x y u v‖ * ctr ψ c v ^ 2)) := by
        refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
        have : (ctr ψ c u + ctr ψ c v) ^ 2 ≤ 2 * ctr ψ c u ^ 2 + 2 * ctr ψ c v ^ 2 := by nlinarith [sq_nonneg (ctr ψ c u - ctr ψ c v)]
        nlinarith [mul_le_mul_of_nonneg_left this (norm_nonneg (src p ζ x y u v))]
    _ = 2 * ∑ u ∈ V, ∑ v ∈ V, ‖src p ζ x y u v‖ * ctr ψ c u ^ 2 + 2 * ∑ u ∈ V, ∑ v ∈ V, ‖src p ζ x y u v‖ * ctr ψ c v ^ 2 := by
        simp only [sum_add_distrib, mul_sum]
    _ ≤ _ := by linarith

/-- The hopping matrix of `V`. -/
def LatticeModel.tV (M : LatticeModel d n) (V : Finset (Site d n)) : Matrix V V ℂ := res V fun x y => (M.t x y : ℂ)

theorem LatticeModel.tV_herm (M : LatticeModel d n) (V : Finset (Site d n)) : (M.tV V).IsHermitian := by
  ext x y; rw [conjTranspose_apply, tV, res, of_apply, of_apply, Complex.star_def, Complex.conj_ofReal, M.t_symm]

/-- **No spontaneous bond spin in dimension one and two**, in the form of a bound for the pressure, uniform in the finite set `V`. -/
theorem mw (hd : d ≤ 2) (M : LatticeModel d n) {β : ℝ} (hβ : 0 < β) (p : ℕ) (ζ : ℂ) (x y : Site d n) {η : ℝ} (hη : 0 < η) :
    ∃ l₁ : ℝ, 0 < l₁ ∧ ∀ l : ℝ, |l| ≤ l₁ → ∀ (V : Finset (Site d n)) (F : Matrix (Conf V) (Conf V) ℂ), F.IsHermitian →
      (∀ ψ : V → ℝ, F * rot ψ = rot ψ * F) →
      Real.log (Zp (-((β : ℂ) • (Q (M.tV V ⊗ₖ 1) + F + (l : ℂ) • Q (res V (src p ζ x y) ⊗ₖ σ3)))))
        ≤ Real.log (Zp (-((β : ℂ) • (Q (M.tV V ⊗ₖ 1) + F)))) + η * |l| * V.card := by
  obtain ⟨τ, hτ0, hτ⟩ := M.t_bdd
  -- the constants
  set A : ℝ := 2 * β * ‖ζ‖ + 1 with hA
  have hA0 : 0 < A := by positivity
  set δ : ℝ := (η / A) ^ 2 / (2 * β) with hδ
  have hδ0 : 0 < δ := by positivity
  set C₁ : ℝ := (box d n M.range).card * (τ * n) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  obtain ⟨ψ, B, hB, h1, h2, h3⟩ := exists_profile hd (nm (y.cell - x.cell)) M.range (ε := δ / (2 * (C₁ + 1))) (by positivity)
  set C₂ : ℝ := 8 * ‖ζ‖ * (n * B) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨δ / (2 * (C₂ + 1)), by positivity, fun l hl V F hF hc => ?_⟩
  have key := source_bound (t := M.tV V) (m := (l : ℂ) • res V (src p ζ x y)) (M.tV_herm V)
    (IsHermitian.smul (src_herm p ζ x y V) (Complex.conj_ofReal l)) hF hβ.le hc (δ := δ) (fun u v huv => ?_)
  · rw [smul_kronecker, Q_smul] at key
    refine key.trans (add_le_add_right ?_ _)
    have e1 : Real.sqrt (2 * β * δ) = η / A := by
      rw [hδ, show 2 * β * ((η / A) ^ 2 / (2 * β)) = (η / A) ^ 2 by field_simp]
      exact Real.sqrt_sq (by positivity)
    have e2 : ∑ u, ∑ v, ‖((l : ℂ) • res V (src p ζ x y)) u v‖ ≤ |l| * (2 * ‖ζ‖) * V.card := by
      have : ∀ u : V, ∑ v, ‖((l : ℂ) • res V (src p ζ x y)) u v‖ ≤ |l| * (2 * ‖ζ‖) := by
        intro u
        simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have := src_row p ζ x y u V
        rwa [← sum_coe_sort V] at this
      refine (sum_le_sum fun u _ => this u).trans (le_of_eq ?_)
      rw [sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
    rw [e1]
    have e3 : 2 * β * ‖ζ‖ * (η / A) ≤ η := by
      rw [← mul_div_assoc, div_le_iff₀ hA0, hA]; nlinarith [hη.le]
    calc β * (∑ u, ∑ v, ‖((l : ℂ) • res V (src p ζ x y)) u v‖) * (η / A) ≤ β * (|l| * (2 * ‖ζ‖) * V.card) * (η / A) := by gcongr
      _ = (2 * β * ‖ζ‖ * (η / A)) * (|l| * V.card) := by ring
      _ ≤ η * (|l| * V.card) := mul_le_mul_of_nonneg_right e3 (by positivity)
      _ = _ := by ring
  · have hne : src p ζ x y u v ≠ 0 := by
      intro h0; apply huv; rw [Matrix.smul_apply, res, of_apply, h0, smul_zero]
    refine ⟨fun w => ctr ψ (u : Site d n).cell (w : Site d n), ?_, ?_, ?_⟩
    · simp only [ctr, sub_self]; exact h1 0 (by simp [nm])
    · exact h1 _ (src_near hne)
    · have c1 := hop_cost M hτ h2 (u : Site d n).cell V
      have c2 := src_cost p ζ x y h3 (u : Site d n).cell V
      rw [← sum_coe_sort V] at c1 c2
      have r1 : ∑ x : V, ∑ y : V, ‖M.tV V x y‖ * (ctr ψ (u : Site d n).cell (x : Site d n) - ctr ψ (u : Site d n).cell (y : Site d n)) ^ 2 ≤ δ / 2 := by
        refine le_trans (le_of_eq ?_) (c1.trans ?_)
        · refine sum_congr rfl fun a _ => ?_
          rw [← sum_coe_sort V]
          exact sum_congr rfl fun b _ => by rw [LatticeModel.tV, res, of_apply, Complex.norm_real, Real.norm_eq_abs]
        · rw [show (box d n M.range).card * (τ * (n * (δ / (2 * (C₁ + 1))))) = C₁ / (C₁ + 1) * (δ / 2) by rw [hC₁]; field_simp]
          exact mul_le_of_le_one_left (by positivity) (by rw [div_le_one (by positivity)]; linarith)
      have r2 : ∑ a : V, ∑ b : V, ‖((l : ℂ) • res V (src p ζ x y)) a b‖ * (ctr ψ (u : Site d n).cell (a : Site d n) + ctr ψ (u : Site d n).cell (b : Site d n)) ^ 2 ≤ δ / 2 := by
        have r3 : ∑ a : V, ∑ b : V, ‖((l : ℂ) • res V (src p ζ x y)) a b‖ * (ctr ψ (u : Site d n).cell (a : Site d n) + ctr ψ (u : Site d n).cell (b : Site d n)) ^ 2
            = |l| * ∑ a : V, ∑ b ∈ V, ‖src p ζ x y a b‖ * (ctr ψ (u : Site d n).cell (a : Site d n) + ctr ψ (u : Site d n).cell (b : Site d n)) ^ 2 := by
          rw [mul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [← sum_coe_sort V, mul_sum]
          exact sum_congr rfl fun b _ => by rw [Matrix.smul_apply, res, of_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        rw [r3]
        calc _ ≤ (δ / (2 * (C₂ + 1))) * C₂ := mul_le_mul hl c2 (by positivity) (by positivity)
          _ = C₂ / (C₂ + 1) * (δ / 2) := by field_simp
          _ ≤ _ := mul_le_of_le_one_left (by positivity) (by rw [div_le_one (by positivity)]; linarith)
      rw [cost]; linarith

end NoHallState
