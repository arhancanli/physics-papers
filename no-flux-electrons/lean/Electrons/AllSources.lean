/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.SmallSources
import Electrons.ImaginaryTime

/-!
# The operator inequality (op) for ALL complex sources

* `letter_time`: `‖e^{tH_A} a_{x,j} e^{-tH_A}‖ ≤ M` for `|t| ≤ ℓ`, uniform in the volume and the field, for small hopping;
* `Dw_norm`: `‖D_x‖ ≤ M lam`;
* `op_all`: the same for all complex `h` (Theorem 5.3 of the paper, with an arbitrary weight `r`).  A bond with `|h_β| > 1` gives a term `≤ 4 M lam |h_β| ≤ κ/2 |h_β|²`: here a lower
  bound `κ₀` of `κ` enters.
-/

open Matrix Finset GD MeasureTheory Filter Topology
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section terms
variable {Λ A σ : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A] [LinearOrder A] [Fintype σ] (ω : σ → A → ℝ)

theorem Loc.add {Z : Finset Λ} {F F' : Mat (Λ ×ₗ A)} (h : Loc Z F) (h' : Loc Z F') : Loc Z (F + F') := by rw [← sub_neg_eq_add]; exact h.sub h'.neg

theorem orb_loc (x : Λ) (τ : σ) : LocO {x} (orb ω x τ : Mat (Λ ×ₗ A)) := LocO.sum _ fun α => (LocO_a x α).smul _

theorem orb_adj (x : Λ) (τ : σ) : (orb ω x τ : Mat (Λ ×ₗ A))ᴴ = ∑ α, (ω τ α : ℂ) • (cB x α)ᴴ := by
  unfold orb; rw [conjTranspose_sum]
  exact sum_congr rfl fun α _ => by rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]

theorem pair_loc {Z : Finset Λ} {x y : Λ} (hx : x ∈ Z) (hy : y ∈ Z) (τ : σ) : Loc Z ((orb ω x τ : Mat (Λ ×ₗ A))ᴴ * orb ω y τ) := by
  refine ⟨fun G hG => ?_, ?_⟩
  · refine Commute.mul_left ?_ ?_
    · rw [orb_adj]; exact Commute.sum_left _ _ _ fun α _ => (hG x hx α).2.smul_left _
    · unfold orb; exact Commute.sum_left _ _ _ fun α _ => (hG y hy α).1.smul_left _
  · refine comm_of_anti ?_ ?_
    · rw [orb_adj, sum_mul, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun α _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, ← smul_neg]; congr 1
      show (a _)ᴴ * P = -(P * (a _)ᴴ); rw [P_aH, neg_neg]
    · unfold orb; rw [sum_mul, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun α _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, ← smul_neg]; congr 1
      show a _ * P = -(P * a _); rw [P_a, neg_neg]

variable {ω} {q : ℝ} (hq : ∀ j, ∑ α, |ω j α| ≤ q)
include hq
theorem orb_norm (x : Λ) (τ : σ) : ‖(orb ω x τ : Mat (Λ ×ₗ A))‖ ≤ q := by
  unfold orb
  refine ((norm_sum_le _ _).trans (sum_le_sum fun α _ => ?_)).trans (hq τ)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (a_norm _)

theorem Kb_norm (hq0 : 0 ≤ q) {lam : ℝ} (hl : 0 ≤ lam) (x y : Λ) {s : ℝ} (hs : |s| ≤ 1) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖(Kb ω (fun _ => lam) x y s u : Mat (Λ ×ₗ A))‖ ≤ 2 * Fintype.card σ * q ^ 2 * lam := by
  have h1 : ‖(hB ω (fun _ => lam) x y : Mat (Λ ×ₗ A))‖ ≤ Fintype.card σ * (lam * q ^ 2) := by
    unfold hB
    calc _ ≤ ∑ _τ : σ, lam * q ^ 2 := (norm_sum_le _ _).trans (sum_le_sum fun τ _ => by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl, sq]
          refine mul_le_mul_of_nonneg_left ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ?_ (orb_norm hq y τ) (norm_nonneg _) hq0)) hl
          rw [Matrix.l2_opNorm_conjTranspose]; exact orb_norm hq x τ)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have h2 : ‖u • (hB ω (fun _ => lam) x y : Mat (Λ ×ₗ A))‖ ≤ Fintype.card σ * (lam * q ^ 2) := by rw [norm_smul, hu, one_mul]; exact h1
  unfold Kb
  rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc _ ≤ 1 * (Fintype.card σ * (lam * q ^ 2) + Fintype.card σ * (lam * q ^ 2)) :=
        mul_le_mul hs ((norm_add_le _ _).trans (add_le_add h2 (by rw [Matrix.l2_opNorm_conjTranspose]; exact h2))) (norm_nonneg _) zero_le_one
    _ = _ := by ring
omit hq

theorem Kb_loc (lam : ℝ) (x y : Λ) (s : ℝ) (u : ℂ) : Loc {x, y} (Kb ω (fun _ => lam) x y s u : Mat (Λ ×ₗ A)) := by
  have hx : x ∈ ({x, y} : Finset Λ) := mem_insert_self _ _
  have hy : y ∈ ({x, y} : Finset Λ) := mem_insert_of_mem (mem_singleton_self _)
  have h1 : Loc {x, y} (hB ω (fun _ => lam) x y : Mat (Λ ×ₗ A)) := Loc.sum _ fun τ => (pair_loc ω hx hy τ).smul _
  have h2 : Loc {x, y} (hB ω (fun _ => lam) x y : Mat (Λ ×ₗ A))ᴴ := by
    rw [hB_H]; exact Loc.sum _ fun τ => (pair_loc ω hy hx τ).smul _
  unfold Kb
  rw [conjTranspose_smul]
  exact (((h1.smul _).add (h2.smul _)).smul _).neg
end terms

section torus
variable {A₀ J : Type} [Fintype A₀] [LinearOrder A₀] [Fintype J] [LinearOrder J]

/-- **Letters at imaginary times are bounded, uniformly in the volume and the field.** -/
theorem letter_time (d : ℕ) (κ : FreeAlgebra ℝ (A₀ × A₀)) (ω : J → A₀ → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) : ∃ lam₁ : ℝ, 0 < lam₁ ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₁ →
    ∀ (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] (𝒜 : Bnd L → ℝ) (x : Blk L) (j : J) (t : ℝ), |t| ≤ ℓ → ‖At (HA κ ω (fun _ => lam) 𝒜) t (orb ω x j)‖ ≤ M := by
  obtain ⟨k, k0, hk⟩ := blk_bdd κ
  obtain ⟨q, q0, hq⟩ : ∃ q : ℝ, 0 ≤ q ∧ ∀ j, ∑ α, |ω j α| ≤ q :=
    ⟨∑ j, ∑ α, |ω j α|, sum_nonneg fun j _ => sum_nonneg fun α _ => abs_nonneg _, fun j =>
      single_le_sum (f := fun j => ∑ α, |ω j α|) (fun j _ => sum_nonneg fun α _ => abs_nonneg _) (mem_univ j)⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ, Θ = 2 * (k + 1) * ℓ := ⟨_, rfl⟩
  have Θ0 : 0 ≤ Θ := by rw [hΘ]; positivity
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : ℝ, g₀ = 2 * d * (2 * Fintype.card J * q ^ 2 * Real.exp Θ) + 1 := ⟨_, rfl⟩
  have g00 : 0 < g₀ := by rw [hg₀]; positivity
  refine ⟨1 / g₀, div_pos one_pos g00, q * Real.exp Θ, by positivity, fun lam l0 l1 L _ 𝒜 x j t ht => ?_⟩
  have lg : lam * g₀ ≤ 1 := (le_div_iff₀ g00).1 l1
  -- the terms of the Hamiltonian
  let Y : Blk L ⊕ Bnd L → Finset (Blk L) := Sum.elim (fun B => {B}) fun β => {β.1, shift β.1 β.2}
  let y : Blk L ⊕ Bnd L → Mat (Blk L ×ₗ A₀) := Sum.elim (fun B => blk (cB B) κ) fun β => Kb ω (fun _ => lam) β.1 (shift β.1 β.2) (sT β) (dat 𝒜 0 β).1
  have hH : ∑ i, y i = HA κ ω (fun _ => lam) 𝒜 := by rw [Fintype.sum_sum_type, add_comm, ← HA_Hb κ ω lam 𝒜 0]; rfl
  have hy : ∀ i, Loc (Y i) (y i) := by rintro (B | β); exacts [blk_loc B κ, Kb_loc lam _ _ _ _]
  have hν : ∀ z, ∑ i, (if z ∈ Y i then ‖y i‖ * Real.exp (Θ * (((Y i).card : ℝ) - 1)) else 0) ≤ k + 1 := fun z => by
    rw [Fintype.sum_sum_type]
    refine add_le_add ?_ ?_
    · calc _ ≤ ∑ B : Blk L, (if z = B then k else 0) := sum_le_sum fun B _ => by
            show (if z ∈ ({B} : Finset (Blk L)) then ‖(blk (cB B) κ : Mat (Blk L ×ₗ A₀))‖ * Real.exp (Θ * ((({B} : Finset (Blk L)).card : ℝ) - 1)) else 0) ≤ _
            by_cases h : z = B
            · rw [if_pos (mem_singleton.2 h), if_pos h, card_singleton, Nat.cast_one, sub_self, mul_zero, Real.exp_zero, mul_one]; exact hk _ B
            · rw [if_neg fun h' => h (mem_singleton.1 h'), if_neg h]
        _ = k := by rw [sum_ite_eq, if_pos (mem_univ _)]
    · set M1 := 2 * (Fintype.card J : ℝ) * q ^ 2 * lam * Real.exp Θ with hM1
      have M10 : 0 ≤ M1 := by positivity
      calc _ ≤ ∑ β : Bnd L, (nn β z : ℝ) * M1 := sum_le_sum fun β _ => by
            show (if z ∈ ({β.1, shift β.1 β.2} : Finset (Blk L)) then ‖(Kb ω (fun _ => lam) β.1 (shift β.1 β.2) (sT β) (dat 𝒜 0 β).1 : Mat (Blk L ×ₗ A₀))‖
              * Real.exp (Θ * ((({β.1, shift β.1 β.2} : Finset (Blk L)).card : ℝ) - 1)) else 0) ≤ _
            by_cases h : z ∈ ({β.1, shift β.1 β.2} : Finset (Blk L))
            · rw [if_pos h]
              have n1 : 1 ≤ nn β z := by
                unfold nn
                rcases mem_insert.1 h with e | e
                · rw [if_pos e.symm]; omega
                · rw [if_pos (mem_singleton.1 e).symm]; omega
              have n2 : (1 : ℝ) ≤ nn β z := by exact_mod_cast n1
              have c1 : ((({β.1, shift β.1 β.2} : Finset (Blk L)).card : ℝ) - 1) ≤ 1 := by
                have : ((({β.1, shift β.1 β.2} : Finset (Blk L)).card : ℕ) : ℝ) ≤ 2 := by exact_mod_cast card_le_two
                linarith
              have e1 := Kb_norm (Λ := Blk L) hq q0 l0.le β.1 (shift β.1 β.2) (abs_le_one_iff_mul_self_le_one.2 (le_of_eq (sT_sq β))) (dat_norm 𝒜 0 β)
              calc _ ≤ (2 * Fintype.card J * q ^ 2 * lam) * Real.exp Θ :=
                    mul_le_mul e1 (Real.exp_le_exp.2 (mul_le_of_le_one_right Θ0 c1)) (Real.exp_pos _).le (by positivity)
                _ ≤ _ := le_mul_of_one_le_left M10 n2
            · rw [if_neg h]; exact mul_nonneg (Nat.cast_nonneg _) M10
        _ = lam * (2 * d * (2 * Fintype.card J * q ^ 2 * Real.exp Θ)) := by
            rw [← sum_mul, ← Nat.cast_sum, sum_nn_b, hM1]; push_cast; ring
        _ ≤ lam * g₀ := by rw [hg₀]; exact mul_le_mul_of_nonneg_left (by linarith) l0.le
        _ ≤ 1 := lg
  have k1 : 0 ≤ k + 1 := by linarith
  have bd : ∀ s : ℝ, 0 < s → s ≤ ℓ → QO (2 * (k + 1) * s) (orb ω x j : Mat (Blk L ×ₗ A₀)) (q * Real.exp Θ) := fun s s0 s1 => by
    obtain ⟨κ', i1, Z, t', h1, h2, h3⟩ := QO_one (orb_loc (Λ := Blk L) ω x j) (2 * (k + 1) * s)
    refine ⟨κ', i1, Z, t', h1, h2, h3.trans (mul_le_mul (orb_norm hq x j) ?_ (Real.exp_pos _).le q0)⟩
    rw [card_singleton, Nat.cast_one, mul_one, hΘ]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left s1 (by linarith))
  rcases lt_trichotomy t 0 with h | h | h
  · -- negative times: the Hamiltonian `-H`
    have t1 : 0 < -t := by linarith
    have t2 : -t ≤ ℓ := by rwa [abs_of_neg h] at ht
    have h3 := time_bound (Y := Y) (y := fun i => -y i) (fun i => (hy i).neg) k1 (fun z => by simp only [norm_neg]; exact hν z) t1
      (by rw [hΘ]; exact mul_le_mul_of_nonneg_left t2 (by linarith)) (bd _ t1 t2)
    rw [sum_neg_distrib, hH] at h3
    have e : ∀ s : ℝ, ee (-HA (L := L) κ ω (fun _ => lam) 𝒜) (-s) = ee (HA κ ω (fun _ => lam) 𝒜) s := fun s => by unfold ee; rw [Complex.ofReal_neg, smul_neg, neg_smul, neg_neg]
    have e2 : At (-HA (L := L) κ ω (fun _ => lam) 𝒜) (-t) (orb ω x j) = At (HA κ ω (fun _ => lam) 𝒜) t (orb ω x j) := by unfold At; rw [e, e]
    rwa [e2] at h3
  · rw [h]; unfold At; rw [neg_zero, ee_zero, one_mul, mul_one]
    exact (orb_norm hq x j).trans (le_mul_of_one_le_right q0 (Real.one_le_exp Θ0))
  · have t2 : t ≤ ℓ := by rwa [abs_of_pos h] at ht
    have h3 := time_bound hy k1 hν h (by rw [hΘ]; exact mul_le_mul_of_nonneg_left t2 (by linarith)) (bd _ h t2)
    rwa [hH] at h3

theorem tri_lt_top (ℓ : ℝ) : volume (Tri ℓ) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono ?_) ((isCompact_Icc (a := -(ℓ / 2)) (b := ℓ / 2)).prod (isCompact_Icc (a := -(ℓ / 2)) (b := ℓ / 2))).measure_lt_top
  rintro p ⟨h1, h2, h3⟩
  exact ⟨⟨(h1.trans h2).le, h3.le⟩, ⟨h1.le, (h2.trans h3).le⟩⟩

/-- **`‖D_x‖ ≤ M lam`, uniformly in the volume and the field.** -/
theorem Dw_norm (d : ℕ) (κ : FreeAlgebra ℝ (A₀ × A₀)) (ω : J → A₀ → ℝ) {ℓ ρ₀ : ℝ} (hℓ : 0 < ℓ) (hρ₀ : 0 ≤ ρ₀) : ∃ lam₁ : ℝ, 0 < lam₁ ∧ ∃ M : ℝ, 0 ≤ M ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₁ → ∀ r : J → J → ℝ → ℝ, (∀ i j, ∀ u ∈ Set.Icc (-ℓ) ℓ, |r i j u| ≤ ρ₀) →
    ∀ (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] (𝒜 : Bnd L → ℝ) (x : Blk L), ‖Dw (HA κ ω (fun _ => lam) 𝒜) ℓ lam r (orb ω x)‖ ≤ M * lam := by
  obtain ⟨lam₁, h0, M, hM, h1⟩ := letter_time d κ ω hℓ
  refine ⟨lam₁, h0, Fintype.card J * (Fintype.card J * (ρ₀ * (M * M) * volume.real (Tri ℓ))), by positivity, fun lam l0 l1 r hr L _ 𝒜 x => ?_⟩
  unfold Dw
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos l0, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ l0.le
  have key : ∀ i j, ‖∫ p in Tri ℓ, r i j (p.1 - p.2) • (At (HA κ ω (fun _ => lam) 𝒜) p.1 (orb ω x i) * At (HA κ ω (fun _ => lam) 𝒜) p.2 (orb ω x j))‖ ≤ ρ₀ * (M * M) * volume.real (Tri ℓ) := fun i j => by
    refine norm_setIntegral_le_of_norm_le_const (tri_lt_top ℓ) fun p hp => ?_
    obtain ⟨a1, a2, a3⟩ := hp
    rw [norm_smul]
    refine mul_le_mul (hr i j _ ⟨by linarith, by linarith⟩) ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (h1 lam l0 l1 L 𝒜 x i p.1 ?_) (h1 lam l0 l1 L 𝒜 x j p.2 ?_) (norm_nonneg _) hM)) (norm_nonneg _) hρ₀
    · exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact abs_le.2 ⟨by linarith, by linarith⟩
  calc _ ≤ ∑ _i : J, ∑ _j : J, ρ₀ * (M * M) * volume.real (Tri ℓ) := (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun j _ => key i j))
    _ = _ := by rw [sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]

/-- `κ = ∑_{ij} ∬ r_ij(t - t')² dt dt'`. -/
def kap (ℓ : ℝ) (r : J → J → ℝ → ℝ) : ℝ := ∑ i, ∑ j, ∫ p in Sq ℓ, r i j (p.1 - p.2) ^ 2

/-- The term of one bond, `2 Re h̄ (D_x - e^{iA} D_y)`. -/
def bt {n : Type} (h : ℂ) (X : Matrix n n ℂ) : Matrix n n ℂ := conj h • X + h • Xᴴ

theorem bt_le {n : Type} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} {M c : ℝ} (hX : ‖X‖ ≤ M) (hc : 2 * M ≤ c) {h : ℂ} (h1 : 1 ≤ ‖h‖) : bt h X ≤ ((c * Complex.normSq h : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hX
  refine le_norm ?_ ?_
  · unfold bt IsHermitian
    rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_conjTranspose, RCLike.star_def, Complex.conj_conj, add_comm]
  · unfold bt
    have h2 : ‖conj h • X + h • Xᴴ‖ ≤ ‖h‖ * M + ‖h‖ * M := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_left hX (norm_nonneg _)
      · rw [norm_smul, Matrix.l2_opNorm_conjTranspose]; exact mul_le_mul_of_nonneg_left hX (norm_nonneg _)
    rw [Complex.normSq_eq_norm_sq]
    have h3 : ‖h‖ ≤ ‖h‖ ^ 2 := by nlinarith
    calc _ ≤ 2 * M * ‖h‖ := by linarith
      _ ≤ c * ‖h‖ ^ 2 := mul_le_mul hc h3 (norm_nonneg _) (by linarith)

/-- **The operator inequality (op) of the paper, all sources.** -/
theorem op_all [Nonempty A₀] (d : ℕ) {κ : FreeAlgebra ℝ (A₀ × A₀)} (hκ : Herm κ) {R : Matrix A₀ A₀ ℝ} (hR : R * Rᵀ = 1) (hph : PHsym R κ)
    {ω : J → A₀ → ℝ} (hω : ∀ j β, ∑ α, ω j α * R α β = ω j β) {ℓ ρ₀ κ₀ : ℝ} (hℓ : 0 < ℓ) (hρ₀ : 0 ≤ ρ₀) (hκ₀ : 0 < κ₀) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
      ∀ r : J → J → ℝ → ℝ, (∀ i j, Continuous (r i j)) → (∀ i j u, r j i u = -r i j u) → (∀ i j u, r i j (-u) = r i j u) → (∀ i j, ∀ u ∈ Set.Icc (-ℓ) ℓ, |r i j u| ≤ ρ₀) →
      κ₀ ≤ kap ℓ r →
      ∀ (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] (𝒜 : Bnd L → ℝ) (h : Bnd L → ℂ),
      ∀ E : ℝ, (E : ℂ) • (1 : Mat (Blk L ×ₗ A₀)) ≤ HA κ ω (fun _ => lam) 0 →
      ∑ β, bt (h β) (Dw (HA κ ω (fun _ => lam) 𝒜) ℓ lam r (orb ω β.1) - Complex.exp (Complex.I * 𝒜 β) • Dw (HA κ ω (fun _ => lam) 𝒜) ℓ lam r (orb ω (shift β.1 β.2)))
        ≤ ((-(ℓ * E) + (kap ℓ r / 2 + C * lam ^ 2) * ∑ β, Complex.normSq (h β) : ℝ) : ℂ) • (1 : Mat (Blk L ×ₗ A₀)) + (ℓ : ℂ) • HA κ ω (fun _ => lam) 𝒜 := by
  obtain ⟨lam₀, h0, C, hC, hT⟩ := op_paper (J := J) d hκ hR hph hω hℓ hρ₀
  obtain ⟨lam₁, h1, M, hM, hD⟩ := Dw_norm (J := J) d κ ω hℓ hρ₀
  have hM8 : 0 < 8 * M + 1 := by linarith
  refine ⟨min lam₀ (min lam₁ (κ₀ / (8 * M + 1))), lt_min h0 (lt_min h1 (div_pos hκ₀ hM8)), C, hC, fun lam l0 l1 r hr ha he hb hk L _ 𝒜 h E hE => ?_⟩
  have g0 := l1.trans (min_le_left _ _)
  have g1 := (l1.trans (min_le_right _ _)).trans (min_le_left _ _)
  have g2 : lam * (8 * M + 1) ≤ κ₀ := (le_div_iff₀ hM8).1 ((l1.trans (min_le_right _ _)).trans (min_le_right _ _))
  set X : Bnd L → Mat (Blk L ×ₗ A₀) := fun β => Dw (HA κ ω (fun _ => lam) 𝒜) ℓ lam r (orb ω β.1) - Complex.exp (Complex.I * 𝒜 β) • Dw (HA κ ω (fun _ => lam) 𝒜) ℓ lam r (orb ω (shift β.1 β.2)) with hX
  have hXn : ∀ β, ‖X β‖ ≤ 2 * (M * lam) := fun β => by
    have e : ‖Complex.exp (Complex.I * 𝒜 β)‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    calc _ ≤ ‖Dw (HA κ ω (fun _ => lam) 𝒜) ℓ lam r (orb ω β.1)‖ + ‖Complex.exp (Complex.I * 𝒜 β) • Dw (HA κ ω (fun _ => lam) 𝒜) ℓ lam r (orb ω (shift β.1 β.2))‖ := norm_sub_le _ _
      _ ≤ M * lam + M * lam := add_le_add (hD lam l0 g1 r hb L 𝒜 _) (by rw [norm_smul, e, one_mul]; exact hD lam l0 g1 r hb L 𝒜 _)
      _ = _ := by ring
  set c := kap ℓ r / 2 + C * lam ^ 2 with hc
  have hc4 : 2 * (2 * (M * lam)) ≤ c := by
    have : 0 ≤ C * lam ^ 2 := by positivity
    rw [hc]; nlinarith
  let h' : Bnd L → ℂ := fun β => if ‖h β‖ ≤ 1 then h β else 0
  have hh' : ∀ β, ‖h' β‖ ≤ 1 := fun β => by
    show ‖if _ then _ else _‖ ≤ 1
    split_ifs with e
    · exact e
    · rw [norm_zero]; exact zero_le_one
  have k1 := hT lam l0 g0 r hr ha he hb L 𝒜 h' hh' E hE
  -- bond by bond
  have k2 : ∀ β, bt (h β) (X β) ≤ bt (h' β) (X β) + ((c * (Complex.normSq (h β) - Complex.normSq (h' β)) : ℝ) : ℂ) • (1 : Mat (Blk L ×ₗ A₀)) := fun β => by
    by_cases e : ‖h β‖ ≤ 1
    · have : h' β = h β := if_pos e
      rw [this, sub_self, mul_zero, Complex.ofReal_zero, zero_smul, add_zero]
    · have : h' β = 0 := if_neg e
      rw [this, map_zero, sub_zero]
      have z : bt (0 : ℂ) (X β) = 0 := by unfold bt; rw [map_zero, zero_smul, zero_smul, add_zero]
      rw [z, zero_add]
      exact bt_le (hXn β) hc4 (not_le.1 e).le
  have k3 := (sum_le_sum fun β (_ : β ∈ univ) => k2 β)
  rw [sum_add_distrib] at k3
  refine k3.trans ((add_le_add_left k1 _).trans (le_of_eq ?_))
  rw [← sum_smul, ← Complex.ofReal_sum, ← mul_sum, sum_sub_distrib, add_right_comm, ← add_smul, ← Complex.ofReal_add]
  congr 3
  show -(ℓ * E) + c * ∑ β, Complex.normSq (h' β) + c * (∑ β, Complex.normSq (h β) - ∑ β, Complex.normSq (h' β)) = _
  ring
end torus
end EF
