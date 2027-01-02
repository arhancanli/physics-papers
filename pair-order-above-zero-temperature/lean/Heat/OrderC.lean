import Heat.OrderA

/-!
# The energy from below and the probability of an edge without a sign

`row_bound`: a symmetric matrix with nonnegative entries and row sums at most `ρ` is at most `ρ` in every thermal mean. `gg_diag`: for `M = 5`, `2 ⟨S¹ S¹⟩ ≤ 17/2`.
`zone_lower`: the partition function of the fields `c_b = ε_x ε_y`, by a product state (Peierls and Bogoliubov). `fiber`: at most two `ε` give the same field.
`em_ge`: `12 s em ≥ (3/2) s M² - (2 M + 5) log 2 - log((w₁ + w₀)/w₁) - (log 2)/V`.
-/

open Finset Matrix

namespace Heat

/-! ### Row sums -/
section Rows
theorem row_bound {m : Type} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ} (hA : A.IsHermitian) (W : Matrix m m ℝ) (h0 : ∀ i j, 0 ≤ W i j) (hs : ∀ i j, W i j = W j i) {ρ : ℝ}
    (hr : ∀ i, ∑ j, W i j ≤ ρ) : ((W.map fun r : ℝ => (r : ℂ)) * NormedSpace.exp A).trace.re ≤ ρ * (NormedSpace.exp A).trace.re := by
  set B := NormedSpace.exp ((2 : ℂ)⁻¹ • A) with hB
  have hh : ((2 : ℂ)⁻¹ • A).IsHermitian := by unfold Matrix.IsHermitian; rw [conjTranspose_smul, hA.eq]; congr 1; simp
  have hBh : Bᴴ = B := (Matrix.IsHermitian.exp hh).eq
  have e : NormedSpace.exp A = B * Bᴴ := by
    rw [hBh, hB, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]; norm_num
  have tr1 : (NormedSpace.exp A).trace.re = ∑ k, ∑ i, Complex.normSq (B i k) := by
    rw [e, sum_comm]; unfold Matrix.trace; rw [Complex.re_sum]; refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]; refine sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply]; change (B i k * starRingEnd ℂ (B i k)).re = _
    rw [Complex.mul_conj, Complex.ofReal_re]
  have tr2 : ((W.map fun r : ℝ => (r : ℂ)) * NormedSpace.exp A).trace.re = ∑ k, ∑ i, ∑ j, W i j * (B j k * starRingEnd ℂ (B i k)).re := by
    rw [e]; unfold Matrix.trace; rw [Complex.re_sum, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, sum_comm]; refine sum_congr rfl fun j _ => ?_
    rw [Matrix.map_apply, Complex.re_ofReal_mul, Matrix.mul_apply, Complex.re_sum, mul_sum]; rfl
  rw [tr1, tr2, mul_sum]; refine sum_le_sum fun k _ => ?_
  have h1 : ∀ i j, W i j * (B j k * starRingEnd ℂ (B i k)).re ≤ W i j * (Complex.normSq (B i k) / 2) + W j i * (Complex.normSq (B j k) / 2) := by
    intro i j
    rw [hs j i, ← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (h0 i j)
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply, Complex.normSq_apply]
    nlinarith [sq_nonneg ((B i k).re - (B j k).re), sq_nonneg ((B i k).im - (B j k).im)]
  calc _ ≤ ∑ i, ∑ j, (W i j * (Complex.normSq (B i k) / 2) + W j i * (Complex.normSq (B j k) / 2)) := sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j
    _ = ∑ i, (∑ j, W i j) * Complex.normSq (B i k) := by
        simp only [sum_add_distrib]; rw [sum_comm (f := fun i j => W j i * (Complex.normSq (B j k) / 2)), ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib, sum_mul]; exact sum_congr rfl fun j _ => by ring
    _ ≤ _ := by rw [mul_sum]; exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hr i) (Complex.normSq_nonneg _)

variable {M : ℕ}
/-- `S⁺` with real entries. -/
def Pr (M : ℕ) : Matrix (Sp M) (Sp M) ℝ := fun a b => ∑ i, if (∀ j, j ≠ i → a j = b j) ∧ (a i = true ∧ b i = false) then 1 else 0
/-- The number of up, and of down spins. -/
def cu (a : Sp M) : ℕ := #(univ.filter fun i => a i = true)
/-- The number of down spins. -/
def cd (a : Sp M) : ℕ := #(univ.filter fun i => a i = false)
theorem cu_cd (a : Sp M) : cu a + cd a = M := by
  unfold cu cd
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin M))) (fun i => a i = true)
  rw [card_univ, Fintype.card_fin] at this; simpa using this

theorem Pr_up : (Pr M).map (fun r : ℝ => (r : ℂ)) = ∑ i, site i (flm false) := by
  ext a b; rw [Matrix.map_apply, Matrix.sum_apply]; unfold Pr; push_cast
  refine sum_congr rfl fun i _ => ?_
  unfold flm; rw [site_ind]; split_ifs <;> simp_all
theorem Pr_dn : (Pr M)ᵀ.map (fun r : ℝ => (r : ℂ)) = ∑ i, site i (flm true) := by
  ext a b; rw [Matrix.map_apply, transpose_apply, Matrix.sum_apply]; unfold Pr; push_cast
  refine sum_congr rfl fun i _ => ?_
  unfold flm; rw [site_ind]
  have hiff : ((∀ j, j ≠ i → b j = a j) ∧ (b i = true ∧ a i = false)) ↔ ((∀ y, y ≠ i → a y = b y) ∧ (a i = !true ∧ b i = true)) := by
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨fun j hj => (h1 j hj).symm, by simpa using h3, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨fun j hj => (h1 j hj).symm, h3, by simpa using h2⟩
  by_cases h : (∀ j, j ≠ i → b j = a j) ∧ (b i = true ∧ a i = false)
  · rw [if_pos h, if_pos (hiff.1 h), Complex.ofReal_one]
  · rw [if_neg h, if_neg fun q => h (hiff.2 q), Complex.ofReal_zero]

/-- Sums against one row. -/
theorem flip_sum (a : Sp M) (i : Fin M) (e : Bool) (F : Sp M → ℝ) : ∑ b : Sp M, (if (∀ j, j ≠ i → a j = b j) ∧ (a i = e ∧ b i = !e) then (1 : ℝ) else 0) * F b
    = if a i = e then F (Function.update a i (!e)) else 0 := by
  by_cases h : a i = e
  · rw [if_pos h, sum_eq_single (Function.update a i (!e))]
    · rw [if_pos ⟨fun j hj => (Function.update_of_ne hj _ _).symm, h, Function.update_self _ _ _⟩, one_mul]
    · intro b _ hb; rw [if_neg, zero_mul]; rintro ⟨h1, -, h3⟩; apply hb; funext j
      by_cases hj : j = i
      · subst hj; rw [h3, Function.update_self]
      · rw [Function.update_of_ne hj, h1 j hj]
    · simp
  · rw [if_neg h]; exact sum_eq_zero fun b _ => by rw [if_neg fun h' => h h'.2.1, zero_mul]

theorem Pr_row (a : Sp M) (F : Sp M → ℝ) : ∑ b, Pr M a b * F b = ∑ i, if a i = true then F (Function.update a i false) else 0 := by
  unfold Pr; simp only [sum_mul]; rw [sum_comm]; exact sum_congr rfl fun i _ => flip_sum a i true F
theorem PrT_row (a : Sp M) (F : Sp M → ℝ) : ∑ b, (Pr M)ᵀ a b * F b = ∑ i, if a i = false then F (Function.update a i true) else 0 := by
  have : ∀ b, (Pr M)ᵀ a b = ∑ i, if (∀ j, j ≠ i → a j = b j) ∧ (a i = false ∧ b i = !false) then (1 : ℝ) else 0 := by
    intro b; rw [transpose_apply]; unfold Pr; refine sum_congr rfl fun i _ => ?_
    have hiff : ((∀ j, j ≠ i → b j = a j) ∧ (b i = true ∧ a i = false)) ↔ ((∀ j, j ≠ i → a j = b j) ∧ (a i = false ∧ b i = !false)) := by
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨fun j hj => (h1 j hj).symm, h3, h2⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨fun j hj => (h1 j hj).symm, h3, h2⟩
    by_cases h : (∀ j, j ≠ i → b j = a j) ∧ (b i = true ∧ a i = false)
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg fun q => h (hiff.2 q)]
  simp only [this, sum_mul]; rw [sum_comm]; exact sum_congr rfl fun i _ => flip_sum a i false F

theorem cd_update (a : Sp M) (i : Fin M) (h : a i = true) : cd (Function.update a i false) = cd a + 1 := by
  unfold cd
  have : univ.filter (fun j => Function.update a i false j = false) = insert i (univ.filter fun j => a j = false) := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [this, card_insert_of_notMem (by simp [h])]
theorem cu_update (a : Sp M) (i : Fin M) (h : a i = false) : cu (Function.update a i true) = cu a + 1 := by
  unfold cu
  have : univ.filter (fun j => Function.update a i true j = true) = insert i (univ.filter fun j => a j = true) := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [this, card_insert_of_notMem (by simp [h])]

/-- `S⁺ S⁻ + S⁻ S⁺` with real entries. -/
def Wr (M : ℕ) : Matrix (Sp M) (Sp M) ℝ := Pr M * (Pr M)ᵀ + (Pr M)ᵀ * Pr M

theorem Pr_nonneg (a b : Sp M) : 0 ≤ Pr M a b := sum_nonneg fun i _ => by split_ifs <;> norm_num
theorem Wr_nonneg (a b : Sp M) : 0 ≤ Wr M a b := by
  unfold Wr; rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  exact add_nonneg (sum_nonneg fun k _ => mul_nonneg (Pr_nonneg _ _) (Pr_nonneg _ _)) (sum_nonneg fun k _ => mul_nonneg (Pr_nonneg _ _) (Pr_nonneg _ _))
theorem Wr_symm (a b : Sp M) : Wr M a b = Wr M b a := by
  have : (Wr M)ᵀ = Wr M := by unfold Wr; rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose]
  exact (congrFun (congrFun this b) a)
theorem Wr_row (a : Sp M) : ∑ b, Wr M a b = cu a * (cd a + 1) + cd a * (cu a + 1) := by
  have r1 : ∀ c : Sp M, ∑ b, Pr M c b = cu c := by
    intro c; have := Pr_row c fun _ => 1; simp only [mul_one] at this; rw [this]; unfold cu; rw [card_filter]; push_cast; rfl
  have r2 : ∀ c : Sp M, ∑ b, (Pr M)ᵀ c b = cd c := by
    intro c; have := PrT_row c fun _ => 1; simp only [mul_one] at this; rw [this]; unfold cd; rw [card_filter]; push_cast; rfl
  have m : ∀ (A B : Matrix (Sp M) (Sp M) ℝ), ∑ b, (A * B) a b = ∑ c, A a c * ∑ b, B c b := by
    intro A B; simp only [Matrix.mul_apply]; rw [sum_comm]; exact sum_congr rfl fun c _ => (mul_sum _ _ _).symm
  unfold Wr; simp only [Matrix.add_apply, sum_add_distrib, m, r1, r2]
  rw [Pr_row a fun c => (cd c : ℝ), PrT_row a fun c => (cu c : ℝ)]
  congr 1
  · have : ∀ i, (if a i = true then ((cd (Function.update a i false) : ℕ) : ℝ) else 0) = (if a i = true then (1 : ℝ) else 0) * (cd a + 1) := by
      intro i; split_ifs with h
      · rw [cd_update a i h]; push_cast; ring
      · ring
    simp only [this, ← sum_mul]; congr 1; unfold cu; rw [card_filter]; push_cast; rfl
  · have : ∀ i, (if a i = false then ((cu (Function.update a i true) : ℕ) : ℝ) else 0) = (if a i = false then (1 : ℝ) else 0) * (cu a + 1) := by
      intro i; split_ifs with h
      · rw [cu_update a i h]; push_cast; ring
      · ring
    simp only [this, ← sum_mul]; congr 1; unfold cd; rw [card_filter]; push_cast; rfl
theorem Wr_five (a : Sp 5) : ∑ b, Wr 5 a b ≤ 17 := by
  rw [Wr_row]; have h := cu_cd a
  generalize cu a = u at *; generalize cd a = d at *
  obtain rfl : d = 5 - u := by omega
  have hu : u ≤ 5 := by omega
  interval_cases u <;> norm_num

/-- **One site**, five orbitals. -/
theorem gg_diag {L : ℕ} [NeZero L] (β lam : ℝ) (g : Vertex L → Bool) (c : Bond 3 L → SignType) (x : Vertex L) : 2 * gg (M := 5) β lam g c x x ≤ 17 / 2 := by
  have hZ := Zone_pos' (M := 5) β lam g c
  set E := EE (M := 5) (β * lam) g c with hE
  have h1 : (site x (spin₁ 5) * (site x (spin₁ 5) * E)).trace.re * 4 = (site x ((Wr 5).map fun r : ℝ => (r : ℂ)) * E).trace.re := by
    have e1 : ((Wr 5).map fun r : ℝ => (r : ℂ)) = (2 : ℂ) • (spin₁ 5 * spin₁ 5 + spin₂ 5 * spin₂ 5) := by
      have m : ∀ A B : Matrix (Sp 5) (Sp 5) ℝ, (A * B).map (fun r : ℝ => (r : ℂ)) = A.map (fun r : ℝ => (r : ℂ)) * B.map fun r : ℝ => (r : ℂ) := fun A B => Matrix.map_mul (f := Complex.ofRealHom)
      have a : ∀ A B : Matrix (Sp 5) (Sp 5) ℝ, (A + B).map (fun r : ℝ => (r : ℂ)) = A.map (fun r : ℝ => (r : ℂ)) + B.map fun r : ℝ => (r : ℂ) := fun A B => by ext i j; simp
      unfold Wr; rw [a, m, m, Pr_up, Pr_dn, raise_sum, lower_sum]
      have key : (spin₁ 5 + Complex.I • spin₂ 5) * (spin₁ 5 - Complex.I • spin₂ 5) + (spin₁ 5 - Complex.I • spin₂ 5) * (spin₁ 5 + Complex.I • spin₂ 5)
          = (2 : ℂ) • (spin₁ 5 * spin₁ 5) - ((2 : ℂ) * (Complex.I * Complex.I)) • (spin₂ 5 * spin₂ 5) := by
        simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]; module
      rw [key, Complex.I_mul_I]; module
    rw [e1, site_smul, site_add, ← site_mulA, ← site_mulA, Matrix.smul_mul, add_mul, trace_smul, trace_add, mul_assoc, mul_assoc, two_eq_one, smul_eq_mul]
    simp; ring
  have h2 : (site x ((Wr 5).map fun r : ℝ => (r : ℂ)) * E).trace.re ≤ 17 * E.trace.re := by
    have e2 : site x ((Wr 5).map fun r : ℝ => (r : ℂ)) = (Matrix.of fun η ζ : Vertex L → Sp 5 => if ∀ y, y ≠ x → η y = ζ y then Wr 5 (η x) (ζ x) else 0).map fun r : ℝ => (r : ℂ) := by
      ext η ζ; rw [Matrix.map_apply, Matrix.of_apply]; unfold site; split_ifs <;> simp
    rw [e2, hE]; unfold EE
    refine row_bound (Ah_herm (M := 5) (β * lam) g c) _ (fun η ζ => ?_) (fun η ζ => ?_) fun η => ?_
    · rw [Matrix.of_apply]; split_ifs; exacts [Wr_nonneg _ _, le_rfl]
    · rw [Matrix.of_apply, Matrix.of_apply, Wr_symm (η x)]; exact if_congr ⟨fun h y hy => (h y hy).symm, fun h y hy => (h y hy).symm⟩ rfl rfl
    · refine le_trans (le_of_eq ?_) (Wr_five (η x))
      have h := site_sum x ((Matrix.of fun b _ : Sp 5 => ((Wr 5 (η x) b : ℝ) : ℂ))) η fun _ => (1 : ℂ)
      have h' : ((∑ ζ : Vertex L → Sp 5, if ∀ y, y ≠ x → η y = ζ y then Wr 5 (η x) (ζ x) else 0 : ℝ) : ℂ) = ((∑ b, Wr 5 (η x) b : ℝ) : ℂ) := by
        push_cast; simp only [smul_eq_mul, mul_one, Matrix.of_apply] at h; rw [← h]
        refine sum_congr rfl fun ζ _ => ?_
        unfold site
        by_cases hc : ∀ y, y ≠ x → η y = ζ y
        · rw [if_pos hc, if_pos fun y hy => (hc y hy).symm]; rfl
        · rw [if_neg hc, if_neg fun h => hc fun y hy => (h y hy).symm]; simp
      simp only [Matrix.of_apply]; exact Complex.ofReal_injective h'
  have hon : on g x * on g x ≤ 1 := by rw [on_sq]; unfold on; split_ifs <;> norm_num
  have h3 : 0 ≤ (site x (spin₁ 5) * (site x (spin₁ 5) * E)).trace.re ∨ (site x (spin₁ 5) * (site x (spin₁ 5) * E)).trace.re ≤ 0 := le_total _ _
  have hz : Zone (spin₁ 5) (spin₂ 5) β lam g c = E.trace.re := rfl
  unfold gg; rw [mul_div_assoc', div_le_iff₀ hZ, hz]
  rw [hz] at hZ
  rcases h3 with h3 | h3
  · nlinarith [mul_le_mul_of_nonneg_right hon h3]
  · have : on g x * on g x * (site x (spin₁ 5) * (site x (spin₁ 5) * E)).trace.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) h3
    nlinarith

end Rows
end Heat
