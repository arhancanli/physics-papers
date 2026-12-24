/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.TimeIntegral

/-!
# The operator inequality (op) of the paper, for the Hamiltonian itself

`op_paper`: for every allowed block there are `lam₀ > 0` and `C` such that for all `0 < lam ≤ lam₀`, all sizes of the torus, ALL gauge fields `𝒜` and all sources
with `|h_β| ≤ 1`
`ℓ (H_A - E) ≥ ∑_β [ 2 Re h̄_β (D_x - e^{iA_β} D_y) - (κ/2 + C lam²) |h_β|² ]`, `E` any lower bound of the Hamiltonian WITHOUT field,
`H_A = ∑_x κ_x - lam ∑_β s_β ∑_j (e^{iA/2} a*_{x,j} a_{y,j} + h.c.)`,
`D_x = lam ∑_{ij} ∬_{-ℓ/2 < t' < t < ℓ/2} r_ij(t - t') a_{x,i}(t) a_{x,j}(t') dt' dt`, `a(t) = e^{tH_A} a e^{-tH_A}`, `κ = ∑_{ij} ∬ r_ij(t - t')² dt dt'`.
For `r` the correlation function of the block this is Theorem 5.3 of the paper with `|h_β| ≤ 1`; here `r` is arbitrary.
-/

open Matrix Finset GD MeasureTheory Filter Topology
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section low
variable {n : Type} [Fintype n] [DecidableEq n]
/-- The norm of `e^{-ℓH}` for a Hamiltonian with the lower bound `E`. -/
theorem exp_low {H : Matrix n n ℂ} (hH : H.IsHermitian) {E ℓ : ℝ} (hℓ : 0 < ℓ) (hE : (E : ℂ) • (1 : Matrix n n ℂ) ≤ H) : ‖ee H (-ℓ)‖ ≤ Real.exp (-(ℓ * E)) := by
  set P : Matrix n n ℂ := (ℓ : ℂ) • (H - (E : ℂ) • 1) with hP
  have hP0 : 0 ≤ P := by
    have h1 := (Matrix.le_iff.1 hE).smul (a := (ℓ : ℂ)) (Complex.zero_le_real.2 hℓ.le)
    exact Matrix.nonneg_iff_posSemidef.2 h1
  have hPs : IsSelfAdjoint P := IsSelfAdjoint.of_nonneg hP0
  have h1 : NormedSpace.exp (-P) ≤ 1 := by
    rw [← CFC.real_exp_eq_normedSpace_exp (a := -P) hPs.neg]
    refine cfc_le_one _ _ fun x hx => Real.exp_le_one_iff.2 ?_
    rw [← spectrum.neg_eq] at hx
    have := spectrum_nonneg_of_nonneg hP0 (Set.mem_neg.1 hx)
    linarith
  have h2 : ‖NormedSpace.exp (-P)‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (exp_strict (X := -P) hPs.neg).nonneg).2 h1
  have h3 : ee H (-ℓ) = (Real.exp (-(ℓ * E)) : ℂ) • NormedSpace.exp (-P) := by
    have e1 : ((-ℓ : ℝ) : ℂ) • H = ((-(ℓ * E) : ℝ) : ℂ) • (1 : Matrix n n ℂ) + -P := by
      rw [hP, smul_sub, smul_smul]; push_cast; rw [neg_smul, neg_smul]; abel
    have e2 : NormedSpace.exp (((-(ℓ * E) : ℝ) : ℂ) • (1 : Matrix n n ℂ)) = (Real.exp (-(ℓ * E)) : ℂ) • (1 : Matrix n n ℂ) := by
      have h4 := NormedSpace.algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := Matrix n n ℂ) ((-(ℓ * E) : ℝ) : ℂ)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp] at h4
      exact h4.symm
    unfold ee
    rw [e1, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _), e2, smul_mul_assoc, one_mul]
  rw [h3, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le h2
end low

section weights
variable {J : Type} [Fintype J] {ℓ : ℝ} (hℓ : 0 < ℓ) {r : J → J → ℝ → ℝ}
include hℓ
omit [Fintype J] in
theorem rN_arg (N : ℕ) (k l : Fin (N + 1) × J) : ((k.1.val : ℝ) - l.1.val) * (ℓ / ((N : ℝ) + 1)) ∈ Set.Icc (-ℓ) ℓ := by
  have h2 := dl_pos hℓ N
  have a1 : (k.1.val : ℝ) ≤ N + 1 := by exact_mod_cast k.1.2.le
  have a2 : (l.1.val : ℝ) ≤ N + 1 := by exact_mod_cast l.1.2.le
  have a3 : (0 : ℝ) ≤ k.1.val := Nat.cast_nonneg _
  have a4 : (0 : ℝ) ≤ l.1.val := Nat.cast_nonneg _
  have b1 := mul_le_mul_of_nonneg_right (show (k.1.val : ℝ) - l.1.val ≤ N + 1 by linarith) h2.le
  have b2 := mul_le_mul_of_nonneg_right (show -((N : ℝ) + 1) ≤ (k.1.val : ℝ) - l.1.val by linarith) h2.le
  rw [dl_mul hℓ] at b1
  rw [neg_mul, dl_mul hℓ] at b2
  exact ⟨b2, b1⟩

variable (hr : ∀ i j, Continuous (r i j)) (he : ∀ i j u, r i j (-u) = r i j u)
include hr he
omit [Fintype J] in
theorem ker_one (i j : J) : Tendsto (fun N : ℕ => ∑ n ∈ range (N + 1), ∑ m ∈ range (N + 1), (ℓ / ((N : ℝ) + 1)) ^ 2 * r i j (((n : ℝ) - m) * (ℓ / ((N : ℝ) + 1))) ^ 2) atTop
    (𝓝 (∫ p in Sq ℓ, r i j (p.1 - p.2) ^ 2)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -ℓ) (b := ℓ)).exists_bound_of_continuousOn (hr i j).continuousOn
  have h := riem (E := ℝ) hℓ (G := fun N n m => r i j (((n : ℝ) - m) * (ℓ / ((N : ℝ) + 1))) ^ 2) (C := M ^ 2) (sq_nonneg M)
    (Eventually.of_forall fun N n hn m hm => by
      have a : ((n : ℝ) - m) * (ℓ / ((N : ℝ) + 1)) ∈ Set.Icc (-ℓ) ℓ := rN_arg hℓ N ((⟨n, hn⟩ : Fin (N + 1)), i) ((⟨m, hm⟩ : Fin (N + 1)), j)
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM _ a) 2)
    (f := fun p => r i j (p.1 - p.2) ^ 2) (fun p hp _ => by
      have a := (idx_lim hℓ hp.1.2.le).sub (idx_lim hℓ hp.2.2.le)
      have b := (((hr i j).tendsto _).comp a).pow 2
      have e : r i j (ℓ / 2 - p.1 - (ℓ / 2 - p.2)) = r i j (p.1 - p.2) := by rw [← he]; congr 1; ring
      rw [e] at b
      refine b.congr fun N => ?_
      show r i j _ ^ 2 = r i j _ ^ 2
      rw [sub_mul])
  simpa only [smul_eq_mul] using h

/-- The sum of the squares of the weights. -/
theorem ker_lim : Tendsto (fun N : ℕ => ∑ k : Fin (N + 1) × J, ∑ l : Fin (N + 1) × J, (ℓ / ((N : ℝ) + 1)) ^ 2 * rN ℓ r N k l ^ 2) atTop
    (𝓝 (∑ i, ∑ j, ∫ p in Sq ℓ, r i j (p.1 - p.2) ^ 2)) := by
  have h2 := tendsto_finset_sum univ fun i (_ : i ∈ univ) => tendsto_finset_sum univ fun j (_ : j ∈ univ) => ker_one hℓ hr he i j
  refine h2.congr fun N => ?_
  have e := reorg (J := J) N fun i j n m => (ℓ / ((N : ℝ) + 1)) ^ 2 * r i j (((n : ℝ) - m) * (ℓ / ((N : ℝ) + 1))) ^ 2
  rw [← e]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  unfold rN; rfl
end weights

section bonds
variable {Λ B : Type} [Fintype Λ] [LinearOrder Λ] [Fintype B] (p q' : B → Λ) (d : B → ℂ × ℂ)
/-- From points to bonds. -/
theorem bond_sum {E : Type} [AddCommGroup E] [Module ℂ E] (F G : Λ → E) : ∑ x, (conj (vsum p q' d x) • F x + vsum p q' d x • G x)
    = ∑ β, (conj (d β).2 • (F (p β) - (d β).1 ^ 2 • F (q' β)) + (d β).2 • (G (p β) - conj (d β).1 ^ 2 • G (q' β))) := by
  rw [sum_add_distrib]
  have h2 := sum_vsum p q' (fun β => (d β).2) (fun β => conj (d β).1 ^ 2) G
  have h1 := sum_vsum p q' (fun β => conj (d β).2) (fun β => (d β).1 ^ 2) F
  have e : ∀ x, conj (vsum p q' d x) = ∑ β, ((if p β = x then conj (d β).2 else 0) - (if q' β = x then (d β).1 ^ 2 * conj (d β).2 else 0)) := fun x => by
    unfold vsum; rw [map_sum]
    refine sum_congr rfl fun β _ => ?_
    rw [map_sub]; congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  simp only [e]
  unfold vsum
  rw [h1, h2, ← sum_add_distrib]
end bonds

section main
variable {A₀ J : Type} [Fintype A₀] [LinearOrder A₀] [Fintype J] [LinearOrder J] {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
  (κ : FreeAlgebra ℝ (A₀ × A₀)) (ω : J → A₀ → ℝ) (lam ℓ : ℝ) (𝒜 : Bnd L → ℝ)

theorem Wslot_tau (N : ℕ) (ρ : Fin (N + 1) × J → Fin (N + 1) × J → ℝ) (h : Bnd L → ℂ) (τ : ℝ) : Wslot κ ω (N + 1) ℓ lam ρ 𝒜 (fun β => (τ : ℂ) * h β)
    = TR ω (cst κ (ℓ / ((N : ℝ) + 1) / 2)) (NormedSpace.exp (Kin (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) sT (dat 𝒜 h) (fun _ : Fin (N + 1) × J => ℓ / ((N : ℝ) + 1) * lam)
      + (τ : ℂ) • ∑ x, sig (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) (dat 𝒜 h) (fun k l => (ℓ / ((N : ℝ) + 1)) ^ 2 * lam * ρ k l) x)) := by
  have e : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := Nat.cast_succ N
  unfold Wslot Wop TR
  rw [e, ← sum_Sk]; rfl

theorem Wslot_zero (N : ℕ) (ρ : Fin (N + 1) × J → Fin (N + 1) × J → ℝ) : Wslot κ ω (N + 1) ℓ lam ρ 𝒜 0
    = Sd (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) sT (dat 𝒜 0) κ ω lam (ℓ / ((N : ℝ) + 1)) ^ (N + 1) := by
  have h := Wslot_tau κ ω lam ℓ 𝒜 N ρ 0 0
  have e : (fun β : Bnd L => ((0 : ℝ) : ℂ) * (0 : Bnd L → ℂ) β) = 0 := funext fun β => mul_zero _
  rw [e, Complex.ofReal_zero, zero_smul, add_zero] at h
  rw [h]; exact TR_none _ _ _ _ _ _ _

theorem HA_Hb (h : Bnd L → ℂ) : Hb κ ω (fun _ => lam) (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) sT (fun β => (dat 𝒜 h β).1) = HA κ ω (fun _ => lam) 𝒜 := Hb_eq κ ω _ 𝒜

theorem W_lim (hℓ : 0 < ℓ) (ρ : ∀ N : ℕ, Fin (N + 1) × J → Fin (N + 1) × J → ℝ) :
    Tendsto (fun N : ℕ => Wslot κ ω (N + 1) ℓ lam (ρ N) 𝒜 0) atTop (𝓝 (ee (HA κ ω (fun _ => lam) 𝒜) (-ℓ))) := by
  have h := GD.chernoff (Sd_zero (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) sT (dat 𝒜 0) κ ω lam)
    (Sd_deriv (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) sT (dat 𝒜 0) κ ω lam shift_ne') (dl_pos hℓ) (dl_lim (ℓ := ℓ)) (a := fun N => N + 1) (s := ℓ)
    (tendsto_const_nhds.congr fun N => by push_cast; exact (dl_mul hℓ N).symm)
  rw [ee_neg, HA_Hb] at h
  exact h.congr fun N => (Wslot_zero κ ω lam ℓ 𝒜 N (ρ N)).symm

variable {κ ω}
/-- **The operator inequality (op) of the paper for `|h_β| ≤ 1`.** -/
theorem op_paper [Nonempty A₀] (d : ℕ) (hκ : Herm κ) {R : Matrix A₀ A₀ ℝ} (hR : R * Rᵀ = 1) (hph : PHsym R κ)
    (hω : ∀ j β, ∑ α, ω j α * R α β = ω j β) {ℓ ρ₀ : ℝ} (hℓ : 0 < ℓ) (hρ₀ : 0 ≤ ρ₀) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
      ∀ r : J → J → ℝ → ℝ, (∀ i j, Continuous (r i j)) → (∀ i j u, r j i u = -r i j u) → (∀ i j u, r i j (-u) = r i j u) → (∀ i j, ∀ u ∈ Set.Icc (-ℓ) ℓ, |r i j u| ≤ ρ₀) →
      ∀ (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] (𝒜 : Bnd L → ℝ) (h : Bnd L → ℂ), (∀ β, ‖h β‖ ≤ 1) →
      ∀ E : ℝ, (E : ℂ) • (1 : Mat (Blk L ×ₗ A₀)) ≤ HA κ ω (fun _ => lam) 0 →
      ∑ β, (conj (h β) • (Dw (HA κ ω (fun _ => lam) 𝒜) ℓ lam r (orb ω β.1) - Complex.exp (Complex.I * 𝒜 β) • Dw (HA κ ω (fun _ => lam) 𝒜) ℓ lam r (orb ω (shift β.1 β.2)))
          + h β • (Dw (HA κ ω (fun _ => lam) 𝒜) ℓ lam r (orb ω β.1) - Complex.exp (Complex.I * 𝒜 β) • Dw (HA κ ω (fun _ => lam) 𝒜) ℓ lam r (orb ω (shift β.1 β.2)))ᴴ)
        ≤ ((-(ℓ * E) + ((∑ i, ∑ j, ∫ p in Sq ℓ, r i j (p.1 - p.2) ^ 2) / 2 + C * lam ^ 2) * ∑ β, Complex.normSq (h β) : ℝ) : ℂ) • (1 : Mat (Blk L ×ₗ A₀))
          + (ℓ : ℂ) • HA κ ω (fun _ => lam) 𝒜 := by
  obtain ⟨lam₀, h0, C, hC, N₀, hT⟩ := op_torus d hκ hR hph hω hℓ hρ₀
  refine ⟨lam₀, h0, C, hC, fun lam l0 l1 r hr ha he hb L _ 𝒜 h hh E hE => ?_⟩
  set H := HA κ ω (fun _ => lam) 𝒜 with hHdef
  have hH : H.IsHermitian := by rw [hHdef, ← Hb_eq]; exact Hb_H hκ ω _ _
  have hH0 : (HA (L := L) κ ω (fun _ => lam) 0).IsHermitian := by rw [← Hb_eq]; exact Hb_H hκ ω _ _
  haveI : Nonempty (Blk L) := ⟨fun _ => 0⟩
  -- the three limits
  have w1 := W_lim κ ω lam ℓ 𝒜 hℓ (rN ℓ r)
  have w0 := W_lim κ ω lam ℓ (0 : Bnd L → ℝ) hℓ (rN ℓ r)
  have p1 := first_lim (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) sT (dat 𝒜 h) κ ω lam ℓ ha he hℓ shift_ne' hr
  rw [HA_Hb, ← hHdef] at p1
  set X := ∑ x, (conj (vsum (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) (dat 𝒜 h) x) • Dw H ℓ lam r (orb ω x)
    - vsum (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) (dat 𝒜 h) x • Dw H ℓ lam r (fun j => (orb ω x j)ᴴ)) with hX
  set P : ℕ → Mat (Blk L ×ₗ A₀) := fun N => TR ω (cst κ (ℓ / ((N : ℝ) + 1) / 2)) ((∑ x, sig (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) (dat 𝒜 h)
    (fun k l => (ℓ / ((N : ℝ) + 1)) ^ 2 * lam * rN ℓ r N k l) x) * NormedSpace.exp (Kin (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) sT (dat 𝒜 h)
      fun _ : Fin (N + 1) × J => ℓ / ((N : ℝ) + 1) * lam)) with hP
  set W : ℕ → Mat (Blk L ×ₗ A₀) := fun N => Wslot κ ω (N + 1) ℓ lam (rN ℓ r N) 𝒜 0 with hW
  set c : ℕ → ℝ := fun N => Real.log ‖Wslot κ ω (N + 1) ℓ lam (rN ℓ r N) (0 : Bnd L → ℝ) 0‖
    + ((∑ k, ∑ l, (ℓ / ((N + 1 : ℕ) : ℝ)) ^ 2 * rN ℓ r N k l ^ 2) / 2 + C * lam ^ 2) * ∑ β, Complex.normSq (h β) with hc
  -- the inequality for `N + 1` steps, written with functions of the slot operator
  have key : ∀ᶠ N in atTop, IsSelfAdjoint (W N) ∧ IsUnit (W N) ∧
      NormedSpace.exp ((1 / 2 : ℂ) • -CFC.log (W N)) * P N * NormedSpace.exp ((1 / 2 : ℂ) • -CFC.log (W N)) ≤ (c N : ℂ) • (1 : Mat (Blk L ×ₗ A₀)) + -CFC.log (W N) := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    obtain ⟨HN, XN, o1, o2, o3, o4, o5⟩ := hT (N + 1) (by omega) lam l0 l1 (rN ℓ r N)
      (fun k l => by
        show r l.2 k.2 _ = -r k.2 l.2 _
        rw [ha, ← he]; congr 2; ring)
      (fun k l => by
        show r k.2 l.2 _ = r k.2 l.2 _
        have e1 : ∀ n : Fin (N + 1), ((Fin.rev n).val : ℝ) = N - n.val := fun n => by
          rw [Fin.val_rev, Nat.add_sub_add_right, Nat.cast_sub (by have := n.2; omega)]
        show r k.2 l.2 ((((Fin.rev k.1).val : ℝ) - (Fin.rev l.1).val) * _) = _
        rw [e1, e1, ← he]; congr 1; ring)
      (fun k l => hb _ _ _ (rN_arg hℓ N k l)) L 𝒜 h hh
    have eW : W N = NormedSpace.exp (-HN) := o3.symm
    have eL : -CFC.log (W N) = HN := by rw [eW, CFC.log_exp (-HN) o1.neg, neg_neg]
    have eP : P N = NormedSpace.exp (-((1 / 2 : ℂ) • HN)) * XN * NormedSpace.exp (-((1 / 2 : ℂ) • HN)) := by
      have k1 := TR_deriv (ω := ω) (c0 := cst κ (ℓ / ((N : ℝ) + 1) / 2)) (p := fun β : Bnd L => β.1) (q' := fun β => shift β.1 β.2) (s := sT) (d := dat 𝒜 h)
        (g := fun _ : Fin (N + 1) × J => ℓ / ((N : ℝ) + 1) * lam) (w := fun k l => (ℓ / ((N : ℝ) + 1)) ^ 2 * lam * rN ℓ r N k l) ((0 : ℝ) : ℂ)
      have k2 := HasDerivAt.scomp (h := fun u : ℝ => (u : ℂ)) (x := (0 : ℝ)) k1 (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ)))
      have k3 := k2.congr_of_eventuallyEq (f₁ := fun τ : ℝ => Wslot κ ω (N + 1) ℓ lam (rN ℓ r N) 𝒜 fun β => (τ : ℂ) * h β)
        (Filter.Eventually.of_forall fun τ => Wslot_tau κ ω lam ℓ 𝒜 N (rN ℓ r N) h τ)
      have k4 := o4.unique k3
      rw [k4]
      show _ = (1 : ℂ) • TR ω _ (_ * NormedSpace.exp (_ + ((0 : ℝ) : ℂ) • _))
      rw [one_smul, Complex.ofReal_zero, zero_smul, add_zero]
    refine ⟨by rw [eW]; exact Matrix.IsHermitian.exp o1.neg, by rw [eW]; exact ⟨⟨_, NormedSpace.exp HN, exp_neg_mul HN, exp_mul_neg HN⟩, rfl⟩, ?_⟩
    rw [eL, eP, asc3, exp_mul_neg, exp_neg_mul, one_mul, mul_one]
    exact o5
  -- the limit of the logarithm
  have hV : ee H (-ℓ) = NormedSpace.exp (-((ℓ : ℂ) • H)) := by unfold ee; rw [Complex.ofReal_neg, neg_smul]
  have hℓH : ((ℓ : ℂ) • H).IsHermitian := by unfold IsHermitian; rw [conjTranspose_smul, hH.eq, RCLike.star_def, Complex.conj_ofReal]
  have lg : Tendsto (fun N => -CFC.log (W N)) atTop (𝓝 ((ℓ : ℂ) • H)) := by
    have hm : ee H (-ℓ) ∈ {a : Mat (Blk L ×ₗ A₀) | IsSelfAdjoint a ∧ IsUnit a} := by
      rw [hV]; exact ⟨Matrix.IsHermitian.exp hℓH.neg, ⟨⟨_, NormedSpace.exp ((ℓ : ℂ) • H), exp_neg_mul _, exp_mul_neg _⟩, rfl⟩⟩
    have k1 := (CFC.continuousOn_log (A := Mat (Blk L ×ₗ A₀)) _ hm).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨w1, key.mono fun N hN => ⟨hN.1, hN.2.1⟩⟩)
    have k2 := k1.neg
    rw [hV, CFC.log_exp _ hℓH.neg, neg_neg] at k2
    exact k2
  have lx : Tendsto (fun N => NormedSpace.exp ((1 / 2 : ℂ) • -CFC.log (W N)) * P N * NormedSpace.exp ((1 / 2 : ℂ) • -CFC.log (W N))) atTop (𝓝 X) := by
    have k1 : Tendsto (fun N => NormedSpace.exp ((1 / 2 : ℂ) • -CFC.log (W N))) atTop (𝓝 (ee H (ℓ / 2))) := by
      have e : ee H (ℓ / 2) = NormedSpace.exp ((1 / 2 : ℂ) • ((ℓ : ℂ) • H)) := by unfold ee; rw [smul_smul]; congr 2; push_cast; ring
      rw [e]; exact (exp_contC.tendsto _).comp (lg.const_smul _)
    have k2 := (k1.mul p1).mul k1
    have e : ee H (ℓ / 2) * (ee H (-(ℓ / 2)) * X * ee H (-(ℓ / 2))) * ee H (ℓ / 2) = X := by
      rw [asc3, ee_add, ee_add, add_neg_cancel, neg_add_cancel, ee_zero, one_mul, mul_one]
    rw [e] at k2
    exact k2
  -- the limit of the constant
  set c' : ℝ := Real.log ‖ee (HA (L := L) κ ω (fun _ => lam) 0) (-ℓ)‖ + ((∑ i, ∑ j, ∫ p in Sq ℓ, r i j (p.1 - p.2) ^ 2) / 2 + C * lam ^ 2) * ∑ β, Complex.normSq (h β) with hc'
  have hpos : 0 < ‖ee (HA (L := L) κ ω (fun _ => lam) 0) (-ℓ)‖ := by
    refine norm_pos_iff.2 fun hz => ?_
    have h1 : ee (HA (L := L) κ ω (fun _ => lam) 0) (-ℓ) * ee (HA κ ω (fun _ => lam) 0) ℓ = 1 := by rw [ee_add, neg_add_cancel, ee_zero]
    rw [hz, zero_mul] at h1
    exact one_ne_zero h1.symm
  have lc : Tendsto c atTop (𝓝 c') := by
    have k1 := (Real.continuousAt_log hpos.ne').tendsto.comp w0.norm
    have k2 := ker_lim hℓ hr he
    refine (k1.add (((k2.div_const 2).add_const _).mul_const _)).congr fun N => ?_
    show _ = Real.log _ + _
    have e : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := Nat.cast_succ N
    rw [e]; rfl
  have main : X ≤ (c' : ℂ) • (1 : Mat (Blk L ×ₗ A₀)) + (ℓ : ℂ) • H := by
    have k1 : Tendsto (fun N => (c N : ℂ) • (1 : Mat (Blk L ×ₗ A₀)) + -CFC.log (W N)) atTop (𝓝 ((c' : ℂ) • (1 : Mat (Blk L ×ₗ A₀)) + (ℓ : ℂ) • H)) :=
      (((Complex.continuous_ofReal.tendsto _).comp lc).smul_const _).add lg
    have k2 := k1.sub lx
    have k3 : (0 : Mat (Blk L ×ₗ A₀)) ≤ (c' : ℂ) • (1 : Mat (Blk L ×ₗ A₀)) + (ℓ : ℂ) • H - X :=
      isClosed_Ici.mem_of_tendsto k2 (key.mono fun N hN => sub_nonneg.2 hN.2.2)
    exact sub_nonneg.1 k3
  -- the bonds
  have eX : X = ∑ β, (conj (h β) • (Dw H ℓ lam r (orb ω β.1) - Complex.exp (Complex.I * 𝒜 β) • Dw H ℓ lam r (orb ω (shift β.1 β.2)))
      + h β • (Dw H ℓ lam r (orb ω β.1) - Complex.exp (Complex.I * 𝒜 β) • Dw H ℓ lam r (orb ω (shift β.1 β.2)))ᴴ) := by
    have e1 : ∀ β : Bnd L, (dat 𝒜 h β).1 ^ 2 = Complex.exp (Complex.I * 𝒜 β) := fun β => by
      unfold dat; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have b := bond_sum (fun β : Bnd L => β.1) (fun β => shift β.1 β.2) (dat 𝒜 h) (fun x => Dw H ℓ lam r (orb ω x)) fun x => (Dw H ℓ lam r (orb ω x))ᴴ
    rw [hX]
    refine (sum_congr rfl fun x _ => ?_).trans (b.trans (sum_congr rfl fun β _ => ?_))
    · rw [Dw_adj hH hr ha, smul_neg, sub_neg_eq_add]
    · rw [← map_pow, e1, conjTranspose_sub, conjTranspose_smul]; rfl
  rw [← eX]
  refine main.trans (smul_one_mono ?_ _)
  have hlog : Real.log ‖ee (HA (L := L) κ ω (fun _ => lam) 0) (-ℓ)‖ ≤ -(ℓ * E) := by
    rw [Real.log_le_iff_le_exp hpos]; exact exp_low hH0 hℓ hE
  linarith
end main
end EF
