import Heat.Spectral
import Heat.Symm

/-!
# Bounds at a fixed choice of the good vertices and of the signs

`gg` is the correlation `⟨S¹_x S¹_y⟩` of one group at equal times, `GG` the same for the mean over the time (Duhamel function), both zero at broken vertices.
`GG_sq`: the squares of `GG` are dominated by those of `gg`. `local_bound`: the sum of `GG_xx` from below, by a tangent and the double commutator.
`bond_le`: a bond between good vertices. `zone_upper`: the partition function from above by the energy (Peierls and Bogoliubov).
-/

open Finset Matrix

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

namespace Heat

/-! ### The spin algebra -/
section Algebra
variable {M : ℕ}

theorem total_bracket (a b : Matrix Bool Bool ℂ) : ⁅(∑ i : Fin M, site i a : Matrix (Sp M) (Sp M) ℂ), (∑ i : Fin M, site i b : Matrix (Sp M) (Sp M) ℂ)⁆ = ∑ i : Fin M, site i ⁅a, b⁆ := by
  rw [Ring.lie_def, sum_mul_sum, sum_mul_sum, sum_comm (f := fun i j => site i b * site j a), ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib, sum_eq_single i (fun j _ hj => by rw [(site_ne (Ne.symm hj) a b).eq, sub_self]) (by simp), site_mulA, site_mulA, Ring.lie_def]
  rw [sub_eq_add_neg, sub_eq_add_neg, site_add, ← neg_one_smul ℂ (b * a), site_smul, neg_one_smul]

theorem half_bracket : ⁅half₁, ⁅half₁, half₂⁆⁆ = half₂ := by
  rw [Ring.lie_def, Ring.lie_def]
  ext a b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_bool]
  cases a <;> cases b <;> simp [half₁, half₂] <;> ring

/-- `S¹ S¹ S² + S² S¹ S¹ - 2 S¹ S² S¹ = S²`. -/
theorem spin_double : spin₁ M * spin₁ M * spin₂ M + spin₂ M * (spin₁ M * spin₁ M) - (2 : ℂ) • (spin₁ M * spin₂ M * spin₁ M) = spin₂ M := by
  have h : ⁅spin₁ M, ⁅spin₁ M, spin₂ M⁆⁆ = spin₂ M := by unfold spin₁ spin₂; rw [total_bracket, total_bracket, half_bracket]
  rw [Ring.lie_def, Ring.lie_def] at h
  rw [two_smul]; conv_rhs => rw [← h]
  noncomm_ring

end Algebra

section Fixed
variable {L M : ℕ} [NeZero L] (β lam : ℝ) (g : Vertex L → Bool) (c : Bond 3 L → SignType)

/-- The correlation at equal times, one group. -/
noncomputable def gg (x y : Vertex L) : ℝ := on g x * on g y * (site x (spin₁ M) * (site y (spin₁ M) * EE (β * lam) g c)).trace.re / Zone (spin₁ M) (spin₂ M) β lam g c
/-- The correlation of the means over the time. -/
noncomputable def GG (x y : Vertex L) : ℝ := two (spin₁ M) (spin₂ M) β lam (fun _ => 1 / Real.sqrt β) g c x y / β

/-- The Hamiltonian of one group. -/
noncomputable def Ah (M : ℕ) (lam : ℝ) (g : Vertex L → Bool) (c : Bond 3 L → SignType) : Matrix (Vertex L → Sp M) (Vertex L → Sp M) ℂ := ((lam : ℝ) : ℂ) • hop (spin₁ M) (spin₂ M) g c
/-- The observables. -/
noncomputable def Xg (M : ℕ) (g : Vertex L → Bool) (x : Vertex L) : Matrix (Vertex L → Sp M) (Vertex L → Sp M) ℂ := ((on g x : ℝ) : ℂ) • site x (spin₁ M)

theorem Ah_herm : (Ah M lam g c).IsHermitian := by
  unfold Ah Matrix.IsHermitian; rw [conjTranspose_smul, (hop_herm g c (spin₁_herm M) (spin₂_herm M)).eq]; congr 1; exact Complex.conj_ofReal _
theorem Xg_herm (x : Vertex L) : (Xg M g x).IsHermitian := by
  unfold Xg Matrix.IsHermitian; rw [conjTranspose_smul, (site_herm (spin₁_herm M) x).eq]; congr 1; exact Complex.conj_ofReal _
theorem exp_Ah (u : ℝ) : NormedSpace.exp (((u : ℝ) : ℂ) • Ah M lam g c) = NormedSpace.exp (((u * lam : ℝ) : ℂ) • hop (spin₁ M) (spin₂ M) g c) := by
  unfold Ah; rw [smul_smul]; push_cast; rfl
theorem exp_EE : NormedSpace.exp (((β : ℝ) : ℂ) • Ah M lam g c) = EE (M := M) (β * lam) g c := exp_Ah lam g c β
theorem Zone_EE : Zone (spin₁ M) (spin₂ M) β lam g c = (EE (M := M) (β * lam) g c).trace.re := rfl
theorem Zone_pos' : 0 < Zone (spin₁ M) (spin₂ M) β lam g c := Zone_pos β lam g c (spin₁_herm M) (spin₂_herm M)
theorem on_sq (x : Vertex L) : on g x * on g x = on g x := by unfold on; split_ifs <;> norm_num
theorem on_nonneg (x : Vertex L) : 0 ≤ on g x := by unfold on; split_ifs <;> norm_num

variable {β lam} {U : Matrix (Vertex L → Sp M) (Vertex L → Sp M) ℂ} {a : (Vertex L → Sp M) → ℝ} (he : Eig (Ah M lam g c) U a)
include he

theorem gg_eq (x y : Vertex L) : gg (M := M) β lam g c x y = JJ (vv U (Xg M g)) (kq a (kA β)) x y / Zone (spin₁ M) (spin₂ M) β lam g c := by
  rw [← he.equal (Xg M g) (Xg_herm g), exp_EE]
  have h : ∀ x y, (Xg M g x * Xg M g y * EE (M := M) (β * lam) g c).trace.re = on g x * on g y * (site x (spin₁ M) * (site y (spin₁ M) * EE (β * lam) g c)).trace.re := by
    intro x y; unfold Xg
    rw [smul_mul_smul_comm, Matrix.smul_mul, trace_smul, smul_eq_mul, ← Complex.ofReal_mul, Complex.re_ofReal_mul, mul_assoc (site x _)]
  rw [h, h]
  have h2 : (site y (spin₁ M) * (site x (spin₁ M) * EE (β * lam) g c)).trace = (site x (spin₁ M) * (site y (spin₁ M) * EE (β * lam) g c)).trace := by
    rw [← mul_assoc, site_comm, mul_assoc]
  rw [h2]; unfold gg; ring

theorem two_eq (hβ : 0 < β) (x y : Vertex L) : two (spin₁ M) (spin₂ M) β lam (fun _ => 1 / Real.sqrt β) g c x y
    = JJ (vv U (Xg M g)) (kq a (kT β)) x y / Zone (spin₁ M) (spin₂ M) β lam g c := by
  unfold two; congr 1
  have h := he.double_integral (Xg M g) (Xg_herm g) hβ.le (1 / β) x y
  have e : 1 / β * (β * JJ (vv U (Xg M g)) (kq a (kT β)) x y) = JJ (vv U (Xg M g)) (kq a (kT β)) x y := by field_simp
  rw [e] at h; rw [← h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only; rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ => ?_
  have hs : 1 / Real.sqrt β * (1 / Real.sqrt β) = 1 / β := by rw [div_mul_div_comm, Real.mul_self_sqrt hβ.le, one_mul]
  simp only [hs]
  have t : ∀ (x y : Vertex L) (A B C : Matrix (Vertex L → Sp M) (Vertex L → Sp M) ℂ), (A * Xg M g x * B * Xg M g y * C).trace.re
      = on g x * on g y * (A * site x (spin₁ M) * B * site y (spin₁ M) * C).trace.re := by
    intro x y A B C; unfold Xg
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring
  unfold timeOrdered ordered tO; simp only [t, exp_Ah]; split_ifs <;> ring

theorem GG_eq (hβ : 0 < β) (x y : Vertex L) : GG (M := M) β lam g c x y = JJ (vv U (Xg M g)) (kq a (kT β)) x y / (β * Zone (spin₁ M) (spin₂ M) β lam g c) := by
  unfold GG; rw [two_eq g c he hβ]; field_simp

omit he in
theorem GG_sq (hβ : 0 < β) : ∑ x, ∑ y, GG (M := M) β lam g c x y ^ 2 ≤ ∑ x, ∑ y, gg (M := M) β lam g c x y ^ 2 := by
  obtain ⟨U, a, he⟩ := exists_eig (Ah_herm (M := M) lam g c)
  have hZ := Zone_pos' (M := M) β lam g c
  have h := sq_le (vv U (Xg M g)) (k := kq a (kT β)) (k' := kq a (kA β)) (r := β) (fun q => kT_nonneg hβ.le _ _) fun q => kT_le hβ _ _
  simp only [GG_eq g c he hβ, gg_eq g c he, div_pow, ← sum_div]
  rw [mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_right h (sq_nonneg (Zone (spin₁ M) (spin₂ M) β lam g c))
  linarith

omit he in
theorem GG_abs (hβ : 0 < β) (x y : Vertex L) : |GG (M := M) β lam g c x y| ≤ (GG (M := M) β lam g c x x + GG (M := M) β lam g c y y) / 2 ∧ 0 ≤ GG (M := M) β lam g c x x := by
  obtain ⟨U, a, he⟩ := exists_eig (Ah_herm (M := M) lam g c)
  have hZ := Zone_pos' (M := M) β lam g c
  have hk : ∀ q, 0 ≤ kq a (kT β) q := fun q => kT_nonneg hβ.le _ _
  simp only [GG_eq g c he hβ]
  refine ⟨?_, div_nonneg (JJ_self_nonneg _ hk x) (by positivity)⟩
  rw [abs_div, abs_of_pos (mul_pos hβ hZ), ← add_div, div_right_comm]
  exact div_le_div_of_nonneg_right (JJ_abs _ hk x y) (by positivity)

omit he in
theorem gg_abs (x y : Vertex L) : |gg (M := M) β lam g c x y| ≤ (gg (M := M) β lam g c x x + gg (M := M) β lam g c y y) / 2 ∧ 0 ≤ gg (M := M) β lam g c x x := by
  obtain ⟨U, a, he⟩ := exists_eig (Ah_herm (M := M) lam g c)
  have hZ := Zone_pos' (M := M) β lam g c
  have hk : ∀ q, 0 ≤ kq a (kA β) q := fun q => kA_pos _ _ _
  simp only [gg_eq g c he]
  refine ⟨?_, div_nonneg (JJ_self_nonneg _ hk x) hZ.le⟩
  rw [abs_div, abs_of_pos hZ, ← add_div, div_right_comm]
  exact div_le_div_of_nonneg_right (JJ_abs _ hk x y) hZ.le

omit he in
/-- The energy of a bond with both components. -/
theorem bond_energy (b : Bond 3 L) : on g b.1 * on g (head b) * ((site b.1 (spin₁ M) * site (head b) (spin₁ M) + site b.1 (spin₂ M) * site (head b) (spin₂ M)) * EE (β * lam) g c).trace.re
    = 2 * gg (M := M) β lam g c b.1 (head b) * Zone (spin₁ M) (spin₂ M) β lam g c := by
  have hZ := (Zone_pos' (M := M) β lam g c).ne'
  rw [add_mul, trace_add, mul_assoc (site b.1 (spin₁ M)), mul_assoc (site b.1 (spin₂ M)), two_eq_one, Complex.add_re]; unfold gg; field_simp; ring

/-- The double commutator at one vertex. -/
theorem double_bond (hb : ∀ b : Bond 3 L, b.1 ≠ head b) (x : Vertex L) : JJ (vv U (Xg M g)) (kq a (kD β)) x x = lam * (∑ b : Bond 3 L, ((if b.1 = x then 1 else 0) + if head b = x then 1 else 0)
      * ((c b : ℝ) * gg (M := M) β lam g c b.1 (head b))) * Zone (spin₁ M) (spin₂ M) β lam g c := by
  have hZ := Zone_pos' (M := M) β lam g c
  rw [← he.double (Xg M g) (Xg_herm g), exp_EE]
  set A := Ah M lam g c with hA
  set E := EE (M := M) (β * lam) g c with hE
  set S := site x (spin₁ M) with hS
  have hAE : Commute A E := by rw [hE, ← exp_EE, ← hA]; exact ((Commute.refl A).smul_right _).exp_right
  have t1 : (Xg M g x * Xg M g x * (A * E)).trace.re = on g x * (S * S * (A * E)).trace.re := by
    unfold Xg; rw [smul_mul_smul_comm, Matrix.smul_mul, trace_smul, smul_eq_mul, ← Complex.ofReal_mul, Complex.re_ofReal_mul, on_sq]
  have t2 : (Xg M g x * A * Xg M g x * E).trace.re = on g x * (S * A * S * E).trace.re := by
    unfold Xg; rw [Matrix.smul_mul, smul_mul_smul_comm, Matrix.smul_mul, trace_smul, smul_eq_mul, ← Complex.ofReal_mul, Complex.re_ofReal_mul, on_sq]
  have t3 : (S * S * (A * E)).trace = (A * (S * S) * E).trace := by
    rw [hAE.eq, ← mul_assoc, trace_mul_comm, ← mul_assoc]
  have key : 2 * ((S * S * (A * E)).trace.re - (S * A * S * E).trace.re) = ((S * S * A + A * (S * S) - (2 : ℂ) • (S * A * S)) * E).trace.re := by
    rw [sub_mul, add_mul, trace_sub, trace_add, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.sub_re, Complex.add_re, ← t3, mul_assoc (S * S)]
    have : ((2 : ℂ) * (S * A * S * E).trace).re = 2 * (S * A * S * E).trace.re := by simp
    rw [this]; ring
  rw [t1, t2, ← mul_sub, mul_left_comm, key]
  -- one bond
  have dbl : ∀ B : Matrix (Vertex L → Sp M) (Vertex L → Sp M) ℂ, Commute S B → S * S * B + B * (S * S) - (2 : ℂ) • (S * B * S) = 0 := by
    intro B hB; rw [mul_assoc S S B, hB.eq, ← mul_assoc S B S, hB.eq, mul_assoc B S S, two_smul]; abel
  have two' : ∀ (y : Vertex L), x ≠ y → S * S * (site x (spin₂ M) * site y (spin₂ M)) + site x (spin₂ M) * site y (spin₂ M) * (S * S) - (2 : ℂ) • (S * (site x (spin₂ M) * site y (spin₂ M)) * S)
      = site x (spin₂ M) * site y (spin₂ M) := by
    intro y hxy
    have hc : Commute (site y (spin₂ M)) S := site_ne hxy.symm _ _
    have hc2 : Commute (site y (spin₂ M)) (S * S) := hc.mul_right hc
    have e1 : site x (spin₂ M) * site y (spin₂ M) * (S * S) = site x (spin₂ M) * (S * S) * site y (spin₂ M) := by rw [mul_assoc, hc2.eq, ← mul_assoc]
    have e2 : S * (site x (spin₂ M) * site y (spin₂ M)) * S = S * site x (spin₂ M) * S * site y (spin₂ M) := by
      rw [← mul_assoc S, mul_assoc (S * site x (spin₂ M)) _ S, hc.eq, ← mul_assoc]
    rw [e1, e2, ← mul_assoc (S * S), ← Matrix.smul_mul, ← add_mul, ← sub_mul]; congr 1
    rw [hS, site_mulA, site_mulA, site_mulA, site_mulA, site_mulA, ← site_smul, ← site_add, sub_eq_add_neg, ← neg_one_smul ℂ, ← site_smul, ← site_add]
    congr 1; rw [neg_one_smul, ← sub_eq_add_neg]; exact spin_double
  have one : ∀ b : Bond 3 L, b.1 ≠ head b → S * S * (site b.1 (spin₁ M) * site (head b) (spin₁ M) + site b.1 (spin₂ M) * site (head b) (spin₂ M))
      + (site b.1 (spin₁ M) * site (head b) (spin₁ M) + site b.1 (spin₂ M) * site (head b) (spin₂ M)) * (S * S)
      - (2 : ℂ) • (S * (site b.1 (spin₁ M) * site (head b) (spin₁ M) + site b.1 (spin₂ M) * site (head b) (spin₂ M)) * S)
      = (((if b.1 = x then (1 : ℝ) else 0) + if head b = x then 1 else 0 : ℝ) : ℂ) • (site b.1 (spin₂ M) * site (head b) (spin₂ M)) := by
    intro b hb
    have s1 := dbl (site b.1 (spin₁ M) * site (head b) (spin₁ M)) ((show Commute S _ from site_comm _ _ _).mul_right (site_comm _ _ _))
    have s2 : S * S * (site b.1 (spin₂ M) * site (head b) (spin₂ M)) + site b.1 (spin₂ M) * site (head b) (spin₂ M) * (S * S) - (2 : ℂ) • (S * (site b.1 (spin₂ M) * site (head b) (spin₂ M)) * S)
        = (((if b.1 = x then (1 : ℝ) else 0) + if head b = x then 1 else 0 : ℝ) : ℂ) • (site b.1 (spin₂ M) * site (head b) (spin₂ M)) := by
      by_cases h1 : b.1 = x
      · have h2 : ¬ head b = x := fun h => hb (h1.trans h.symm)
        rw [if_pos h1, if_neg h2, add_zero, Complex.ofReal_one, one_smul, h1]; exact two' (head b) fun h => h2 h.symm
      · by_cases h2 : head b = x
        · rw [if_neg h1, if_pos h2, zero_add, Complex.ofReal_one, one_smul, h2, (site_ne h1 _ _).eq]; exact two' b.1 fun h => h1 h.symm
        · rw [if_neg h1, if_neg h2, add_zero, Complex.ofReal_zero, zero_smul]
          exact dbl _ ((site_ne (Ne.symm h1) _ _).mul_right (site_ne (Ne.symm h2) _ _))
    refine Eq.trans ?_ ((congrArg₂ (· + ·) s1 s2).trans (zero_add _))
    simp only [mul_add, add_mul, smul_add]; module
  set n : Bond 3 L → ℝ := fun b => (if b.1 = x then (1 : ℝ) else 0) + if head b = x then 1 else 0 with hn
  have lin : S * S * A + A * (S * S) - (2 : ℂ) • (S * A * S) = ((lam : ℝ) : ℂ) • ∑ b : Bond 3 L, (((c b : ℝ) * on g b.1 * on g (head b) * n b : ℝ) : ℂ) • (site b.1 (spin₂ M) * site (head b) (spin₂ M)) := by
    have e0 : A = ((lam : ℝ) : ℂ) • ∑ b : Bond 3 L, (((c b : ℝ) * on g b.1 * on g (head b) : ℝ) : ℂ) •
        (site b.1 (spin₁ M) * site (head b) (spin₁ M) + site b.1 (spin₂ M) * site (head b) (spin₂ M)) := rfl
    rw [e0]; simp only [mul_smul_comm, smul_mul_assoc]; rw [smul_comm (2 : ℂ), ← smul_add, ← smul_sub]; congr 1
    rw [mul_sum, sum_mul, mul_sum, sum_mul, smul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    simp only [mul_smul_comm, smul_mul_assoc]
    rw [smul_comm (2 : ℂ), ← smul_add, ← smul_sub, one b (hb b), smul_smul, ← Complex.ofReal_mul]
  have tb : ∀ (b : Bond 3 L) (r : ℝ), ((((r : ℝ) : ℂ) • (site b.1 (spin₂ M) * site (head b) (spin₂ M))) * E).trace.re = r * (site b.1 (spin₁ M) * (site (head b) (spin₁ M) * E)).trace.re := by
    intro b r; rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_assoc, two_eq_one]
  rw [lin, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, sum_mul, trace_sum, Complex.re_sum, mul_left_comm, mul_assoc lam]
  simp only [tb]; congr 1
  rw [mul_sum, sum_mul]; refine sum_congr rfl fun b _ => ?_
  have hon : on g x * (n b * (on g b.1 * on g (head b))) = n b * (on g b.1 * on g (head b)) := by
    have hx := on_sq g x
    simp only [hn]
    by_cases h1 : b.1 = x
    · have h2 : ¬ head b = x := fun h => hb b (h1.trans h.symm)
      rw [if_pos h1, if_neg h2, h1]; linear_combination (on g (head b)) * hx
    · by_cases h2 : head b = x
      · rw [if_neg h1, if_pos h2, h2]; linear_combination (on g b.1) * hx
      · rw [if_neg h1, if_neg h2]; ring
  change on g x * ((c b : ℝ) * on g b.1 * on g (head b) * n b * _) = n b * ((c b : ℝ) * gg (M := M) β lam g c b.1 (head b)) * _
  unfold gg; rw [mul_div_assoc', mul_div_assoc', div_mul_cancel₀ _ hZ.ne']
  linear_combination ((c b : ℝ) * (site b.1 (spin₁ M) * (site (head b) (spin₁ M) * E)).trace.re) * hon

omit he in
/-- **The local term from below**, by a tangent of `tanh s / s`. -/
theorem local_bound (hb : ∀ b : Bond 3 L, b.1 ≠ head b) (hβ : 0 < β) {al ka : ℝ} (h1 : al ≤ 1) (ht : ∀ s, 0 ≤ s → al * s - ka * (s ^ 2 * Real.tanh s) ≤ Real.tanh s) :
    al * ∑ x, gg (M := M) β lam g c x x - ka * (β * lam / 2) * ∑ b : Bond 3 L, (c b : ℝ) * gg (M := M) β lam g c b.1 (head b) ≤ ∑ x, GG (M := M) β lam g c x x := by
  obtain ⟨U, a, he⟩ := exists_eig (Ah_herm (M := M) lam g c)
  have hZ := Zone_pos' (M := M) β lam g c
  set Z := Zone (spin₁ M) (spin₂ M) β lam g c with hZd
  have one : ∀ x : Vertex L, al * gg (M := M) β lam g c x x - ka * (β / 4) * (lam * ∑ b : Bond 3 L, ((if b.1 = x then 1 else 0) + if head b = x then 1 else 0) * ((c b : ℝ) * gg (M := M) β lam g c b.1 (head b)))
      ≤ GG (M := M) β lam g c x x := by
    intro x
    have h := double_bond g c he (β := β) hb x
    rw [GG_eq g c he hβ, gg_eq g c he]
    have hk : β * (al * JJ (vv U (Xg M g)) (kq a (kA β)) x x - ka * (β / 4 * JJ (vv U (Xg M g)) (kq a (kD β)) x x)) ≤ JJ (vv U (Xg M g)) (kq a (kT β)) x x := by
      unfold JJ; rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
      refine sum_le_sum fun q _ => ?_
      have := mul_le_mul_of_nonneg_right (kT_ge hβ h1 ht (a q.1.1) (a q.1.2)) (mul_self_nonneg (vv U (Xg M g) x q))
      unfold kq; linarith
    rw [h] at hk
    rw [← hZd, le_div_iff₀ (mul_pos hβ hZ)]
    have e : (al * (JJ (vv U (Xg M g)) (kq a (kA β)) x x / Z) - ka * (β / 4) * (lam * ∑ b : Bond 3 L, ((if b.1 = x then 1 else 0) + if head b = x then 1 else 0) * ((c b : ℝ) * gg (M := M) β lam g c b.1 (head b)))) * (β * Z)
        = β * (al * JJ (vv U (Xg M g)) (kq a (kA β)) x x - ka * (β / 4 * (lam * (∑ b : Bond 3 L, ((if b.1 = x then 1 else 0) + if head b = x then 1 else 0) * ((c b : ℝ) * gg (M := M) β lam g c b.1 (head b))) * Z))) := by
      field_simp
    rw [e]; exact hk
  refine le_trans (le_of_eq ?_) (sum_le_sum fun x (_ : x ∈ univ) => one x)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_comm]
  have : ∀ b : Bond 3 L, ∑ x, ((if b.1 = x then (1 : ℝ) else 0) + if head b = x then 1 else 0) * ((c b : ℝ) * gg (M := M) β lam g c b.1 (head b)) = 2 * ((c b : ℝ) * gg (M := M) β lam g c b.1 (head b)) := by
    intro b; rw [← sum_mul, sum_add_distrib, sum_ite_eq, sum_ite_eq, if_pos (mem_univ _), if_pos (mem_univ _)]; ring
  simp only [this, ← mul_sum]; ring

omit he in
/-- The bonds against the vertices. -/
theorem bond_sum (F : Vertex L → ℝ) : ∑ b : Bond 3 L, (F b.1 + F (head b)) / 2 = 3 * ∑ x, F x := by
  rw [Fintype.sum_prod_type, sum_comm]
  have : ∀ j : Fin 3, ∑ x : Vertex L, (F x + F (head (x, j))) / 2 = ∑ x, F x := by
    intro j; rw [← sum_div, sum_add_distrib]
    have := Equiv.sum_comp (Equiv.addRight (ev j : Vertex L)) F
    change ∑ x, F (head (x, j)) = _ at this
    rw [this]; ring
  simp only [this]; simp

omit he in
theorem bond_gg : ∑ b : Bond 3 L, (c b : ℝ) * gg (M := M) β lam g c b.1 (head b) ≤ 3 * ∑ x, gg (M := M) β lam g c x x := by
  rw [← bond_sum]; refine sum_le_sum fun b _ => ?_
  obtain ⟨h1, -⟩ := gg_abs (M := M) (β := β) (lam := lam) g c b.1 (head b)
  have h2 := abs_le.1 h1
  rcases sign_cases (c b) with e | e | e <;> rw [e]
  · have a1 := (gg_abs (M := M) (β := β) (lam := lam) g c b.1 b.1).2; have a2 := (gg_abs (M := M) (β := β) (lam := lam) g c (head b) (head b)).2
    simp only [SignType.coe_zero, zero_mul]; linarith
  · simp only [SignType.coe_neg_one]; linarith [h2.1]
  · simp only [SignType.coe_one]; linarith [h2.2]
omit he in
theorem bond_GG (hβ : 0 < β) (b : Bond 3 L) : (c b : ℝ) * GG (M := M) β lam g c b.1 (head b) ≤ (GG (M := M) β lam g c b.1 b.1 + GG (M := M) β lam g c (head b) (head b)) / 2 := by
  obtain ⟨h1, a1⟩ := GG_abs (M := M) (lam := lam) g c hβ b.1 (head b)
  have h2 := abs_le.1 h1
  rcases sign_cases (c b) with e | e | e <;> rw [e]
  · have a2 := (GG_abs (M := M) (lam := lam) g c hβ (head b) (head b)).2
    simp only [SignType.coe_zero, zero_mul]; linarith
  · simp only [SignType.coe_neg_one]; linarith [h2.1]
  · simp only [SignType.coe_one]; linarith [h2.2]

omit he in
/-- **The partition function from above.** -/
theorem zone_upper : Zone (spin₁ M) (spin₂ M) β lam g c ≤ ((2 : ℝ) ^ M) ^ Fintype.card (Vertex L) * Real.exp (2 * (β * lam) * ∑ b : Bond 3 L, (c b : ℝ) * gg (M := M) β lam g c b.1 (head b)) := by
  have hZ := Zone_pos' (M := M) β lam g c
  have hh : (((β * lam : ℝ) : ℂ) • hop (spin₁ M) (spin₂ M) g c).IsHermitian := Ah_herm (M := M) (β * lam) g c
  obtain ⟨U, a, he⟩ := exists_eig hh
  have h := he.pb_upper
  have e1 : ((((β * lam : ℝ) : ℂ) • hop (spin₁ M) (spin₂ M) g c) * NormedSpace.exp (((β * lam : ℝ) : ℂ) • hop (spin₁ M) (spin₂ M) g c)).trace.re
      = (2 * (β * lam) * ∑ b : Bond 3 L, (c b : ℝ) * gg (M := M) β lam g c b.1 (head b)) * Zone (spin₁ M) (spin₂ M) β lam g c := by
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    unfold hop; rw [sum_mul, trace_sum, Complex.re_sum]
    have : ∀ b : Bond 3 L, (((((c b : ℝ) * on g b.1 * on g (head b) : ℝ) : ℂ) • (site b.1 (spin₁ M) * site (head b) (spin₁ M) + site b.1 (spin₂ M) * site (head b) (spin₂ M)))
        * NormedSpace.exp (((β * lam : ℝ) : ℂ) • ∑ b : Bond 3 L, (((c b : ℝ) * on g b.1 * on g (head b) : ℝ) : ℂ) • (site b.1 (spin₁ M) * site (head b) (spin₁ M) + site b.1 (spin₂ M) * site (head b) (spin₂ M)))).trace.re
        = 2 * ((c b : ℝ) * gg (M := M) β lam g c b.1 (head b)) * Zone (spin₁ M) (spin₂ M) β lam g c := by
      intro b
      rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      have := bond_energy (M := M) (β := β) (lam := lam) g c b
      unfold EE hop at this
      linear_combination (c b : ℝ) * this
    simp only [this]; rw [← sum_mul, ← mul_sum]; ring
  rw [e1] at h
  have e2 : (NormedSpace.exp (((β * lam : ℝ) : ℂ) • hop (spin₁ M) (spin₂ M) g c)).trace.re = Zone (spin₁ M) (spin₂ M) β lam g c := rfl
  rw [e2, mul_div_assoc, div_self hZ.ne', mul_one, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl

end Fixed
end Heat
