import PairOrder.Nodal.Waves

/-!
# A field of singlets has a definite share of its norm away from the two node lines

`field_le`: if `f y` is, for every site `y`, a singlet of the extra spin and an electron at `y`, then
`∑ ‖f y‖² ≤ 4 · 10¹⁶ ∑ (cos p₁ - cos p₂)² ‖f_p‖²`. The grid lemma is used on the sites `y + i (1, 1) + j (1, -1)`.
-/

open Finset Complex

namespace PairOrder.Nodal

attribute [local instance low] InnerProductSpace.complexToReal

variable {L : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {c : Site L × Bool → H →L[ℂ] H} {vac : H}

omit [CompleteSpace H] in
/-- The plane wave at the place `y + i (1, 1) + j (1, -1)`. -/
theorem wave_phase (hL : 0 < L) (q y : Site L) (i j : ℕ) :
    wave q y * (phA q ^ i * phB q ^ j) = (L : ℂ)⁻¹ * exp (((mom₁ q * (((y.1 : ℕ) + i + j : ℤ) : ℝ)
      + mom₂ q * (((y.2 : ℕ) + i - j : ℤ) : ℝ) : ℝ) : ℂ) * I) := by
  rw [wave, phA, phB, ← exp_nat_mul, ← exp_nat_mul, mul_assoc, ← exp_add, ← exp_add]
  congr 2; push_cast; ring

/-- **A field of singlets lives away from the node lines.** -/
theorem field_le (he : Electrons c vac) (hL : 2000 ≤ L) (χ : Site L → H) :
    ∑ y, ‖sgl c y (χ y)‖ ^ 2 ≤ 4 * 10 ^ 16 *
      ∑ q, (Real.cos (mom₁ q) - Real.cos (mom₂ q)) ^ 2 * ‖hat (fun y => sgl c y (χ y)) q‖ ^ 2 := by
  have L0 : 0 < L := by omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 1000 := ⟨_, rfl⟩
  have n0 : 0 < n := by omega
  have nR : (n : ℝ) = 1000 := by rw [hn]; norm_num
  set f : Site L → Two H := fun y => sgl c y (χ y) with hf
  let T : Site L → (Site L → ℂ) →ₗ[ℂ] Two H := fun y =>
    { toFun := fun μ => ∑ q, wave q y • μ q • hat f q
      map_add' := fun μ ν => by simp only [Pi.add_apply, add_smul, smul_add, sum_add_distrib]
      map_smul' := fun a μ => by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_sum]
        exact sum_congr rfl fun q _ => by rw [smul_eq_mul, mul_smul, smul_comm (wave q y) a] }
  let A : ℕ → Site L → ℂ := fun i q => phA q ^ i
  let B : ℕ → Site L → ℂ := fun j q => phB q ^ j
  have Tn : ∀ μ : Site L → ℂ, ∑ y, ‖T y μ‖ ^ 2 = ∑ q, ‖μ q‖ ^ 2 * ‖hat f q‖ ^ 2 := fun μ => by
    have := parseval' L0 (fun q => μ q • hat f q)
    refine this.trans (sum_congr rfl fun q _ => by rw [norm_smul, mul_pow])
  -- the field at the places of the grid
  have W : ∀ (y : Site L) (i j : Fin n), ∃ (x : Site L) (a : ℂ), (L : ℤ) ∣ ((y.1 : ℕ) + (i : ℕ) + (j : ℕ) : ℤ) - (x.1 : ℕ) ∧
      (L : ℤ) ∣ ((y.2 : ℕ) + (i : ℕ) - (j : ℕ) : ℤ) - (x.2 : ℕ) ∧ T y (A i * B j) = sgl c x (a • χ x) := by
    intro y i j
    obtain ⟨x, a, h1, h2, h3⟩ := wave_wrap L0 ((y.1 : ℕ) + (i : ℕ) + (j : ℕ) : ℤ) ((y.2 : ℕ) + (i : ℕ) - (j : ℕ) : ℤ)
    refine ⟨x, a, h1, h2, ?_⟩
    have e1 : T y (A i * B j) = ∑ q, a • wave q x • hat f q := by
      refine sum_congr rfl fun q _ => ?_
      change wave q y • (phA q ^ (i : ℕ) * phB q ^ (j : ℕ)) • hat f q = _
      rw [smul_smul, smul_smul, wave_phase L0, h3]
    rw [e1, ← smul_sum, inversion L0]
    ext b; cases b
    · change a • (-put c (x, true) (χ x)) = -put c (x, true) (a • χ x); rw [map_smul, smul_neg]
    · change a • put c (x, false) (χ x) = put c (x, false) (a • χ x); rw [map_smul]
  choose X a hX1 hX2 hX3 using W
  have inj : ∀ y i j i' j', (i', j') ≠ (i, j) → X y i' j' ≠ X y i j := by
    intro y i j i' j' hne h
    have d1 := dvd_sub (hX1 y i' j') (hX1 y i j)
    have d2 := dvd_sub (hX2 y i' j') (hX2 y i j)
    rw [h] at d1 d2
    have b1 := i.2; have b2 := j.2; have b3 := i'.2; have b4 := j'.2
    have z1 := Int.eq_zero_of_abs_lt_dvd d1 (by rw [abs_lt]; constructor <;> omega)
    have z2 := Int.eq_zero_of_abs_lt_dvd d2 (by rw [abs_lt]; constructor <;> omega)
    apply hne; ext <;> simp only <;> omega
  let η : Site L → Fin n → Fin n → Two H := fun y i j => T y (A i * B j)
  let r : Site L → Fin n → Two H := fun y i => (n : ℝ)⁻¹ • ∑ j, η y i j
  let g : Site L → Fin n → Two H := fun y j => (n : ℝ)⁻¹ • ∑ i, η y i j
  let m : Site L → Two H := fun y => (n : ℝ)⁻¹ • ∑ i, r y i
  let e : Site L → Fin n → Fin n → Two H := fun y i j => η y i j - r y i - (g y j - m y)
  have G : ∀ y, ∑ i, ∑ j, ‖η y i j‖ ^ 2 ≤ 10 ^ 4 * ∑ i, ∑ j, ‖e y i j‖ ^ 2 := by
    intro y
    refine grid (K₁ := H) (K₂ := Four H) (n := (n : ℝ)) (by simp) (by rw [nR]) (fun i j => singOp c (X y i j))
      (fun i j => occOp c (X y i j)) (fun i j v => singOp_le he _ v) (fun i j v => occOp_le he _ v) (η y) ?_ ?_
      (r := r y) (g := g y) (d := fun j => g y j - m y) (m := m y) (e := e y) (fun _ => rfl) (fun _ => rfl) rfl
      (fun _ => rfl) (fun _ _ => rfl)
    · intro i j v
      change inner ℝ v (T y (A i * B j)) ≤ _ * ‖T y (A i * B j)‖
      rw [hX3]; exact sgl_overlap he _ _ _
    · intro i j i' j' hne
      change ‖singOp c (X y i j) (T y (A i' * B j'))‖ ^ 2 = 1 / 4 * ‖occOp c (X y i j) (T y (A i' * B j'))‖ ^ 2
      rw [hX3]; exact sgl_other he (inj y i j i' j' hne) _
  -- the error in Fourier space
  let μ : Fin n → Fin n → Site L → ℂ := fun i j q =>
    (phA q ^ (i : ℕ) - (n : ℂ)⁻¹ * ∑ i' : Fin n, phA q ^ (i' : ℕ)) * (phB q ^ (j : ℕ) - (n : ℂ)⁻¹ * ∑ j' : Fin n, phB q ^ (j' : ℕ))
  have E : ∀ y i j, e y i j = T y (μ i j) := by
    intro y i j
    have rc : ∀ v : Two H, (n : ℝ)⁻¹ • v = (n : ℂ)⁻¹ • v := fun v => by
      rw [← Complex.coe_smul]; congr 1; push_cast; rfl
    simp only [e, r, g, m, η, rc, ← map_sum, ← map_smul, ← map_sub]
    congr 1
    funext q
    simp only [μ, A, B, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, smul_eq_mul, ← mul_sum, ← sum_mul]
    ring
  have N1 : ∑ y, ∑ i, ∑ j, ‖η y i j‖ ^ 2 = (n : ℝ) ^ 2 * ∑ y, ‖f y‖ ^ 2 := by
    have s : ∀ i j : Fin n, ∑ y, ‖η y i j‖ ^ 2 = ∑ y, ‖f y‖ ^ 2 := by
      intro i j
      rw [← parseval L0 f]
      refine (Tn _).trans (sum_congr rfl fun q _ => ?_)
      have : ‖(A i * B j) q‖ = 1 := by
        change ‖phA q ^ (i : ℕ) * phB q ^ (j : ℕ)‖ = 1
        rw [norm_mul, norm_pow, norm_pow, norm_phA, norm_phB, one_pow, one_pow, one_mul]
      rw [this, one_pow, one_mul]
    rw [sum_comm]
    have : ∀ i, ∑ y, ∑ j, ‖η y i j‖ ^ 2 = n * ∑ y, ‖f y‖ ^ 2 := fun i => by
      rw [sum_comm]; simp only [s, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have N2 : ∑ y, ∑ i, ∑ j, ‖e y i j‖ ^ 2 ≤ (n : ℝ) ^ 2 * (4 * n ^ 4 *
      ∑ q, (Real.cos (mom₁ q) - Real.cos (mom₂ q)) ^ 2 * ‖hat f q‖ ^ 2) := by
    have s : ∀ i j : Fin n, ∑ y, ‖e y i j‖ ^ 2 ≤ 4 * n ^ 4 *
        ∑ q, (Real.cos (mom₁ q) - Real.cos (mom₂ q)) ^ 2 * ‖hat f q‖ ^ 2 := by
      intro i j
      simp only [E]
      rw [Tn, mul_sum]
      refine sum_le_sum fun q _ => ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have b1 := pow_sub_mean_le n0 (norm_phA q) i
      have b2 := pow_sub_mean_le n0 (norm_phB q) j
      have b3 : ‖μ i j q‖ ≤ n ^ 2 * (2 * |Real.cos (mom₁ q) - Real.cos (mom₂ q)|) := by
        rw [← norm_ph_mul, norm_mul]
        calc _ ≤ (n * ‖phA q - 1‖) * (n * ‖phB q - 1‖) := by gcongr
          _ = _ := by ring
      calc ‖μ i j q‖ ^ 2 ≤ (n ^ 2 * (2 * |Real.cos (mom₁ q) - Real.cos (mom₂ q)|)) ^ 2 := by gcongr
        _ = 4 * n ^ 4 * |Real.cos (mom₁ q) - Real.cos (mom₂ q)| ^ 2 := by ring
        _ = _ := by rw [sq_abs]
    rw [sum_comm]
    have t : ∀ i, ∑ y, ∑ j, ‖e y i j‖ ^ 2 ≤ n * (4 * n ^ 4 *
        ∑ q, (Real.cos (mom₁ q) - Real.cos (mom₂ q)) ^ 2 * ‖hat f q‖ ^ 2) := fun i => by
      rw [sum_comm]
      refine (sum_le_sum fun j _ => s i j).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (sum_le_sum fun i _ => t i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have F := sum_le_sum fun y (_ : y ∈ univ) => G y
  rw [← mul_sum, N1] at F
  have F2 := F.trans (mul_le_mul_of_nonneg_left N2 (by norm_num))
  rw [nR] at F2
  linarith

end PairOrder.Nodal
