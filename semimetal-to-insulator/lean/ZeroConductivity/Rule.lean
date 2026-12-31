/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Pseudospin

/-!
# The selection rule (Theorem 3 of the paper)

`H` is the Hubbard model on a finite graph with two disjoint sets of sites `A` and `Aᶜ`, real hopping between them and an interaction
`U_z/2 (n_z - 1)²` of any sign, on the space of all particle numbers.  `lowest H N` is the lowest energy with `N` electrons.  If
`lowest H (V+2) > lowest H V` (`V` = number of sites), then the current and the charge lead from a ground state with `V` electrons only
to states with energy at least `lowest H (V+2)`.
-/

open Matrix Finset Complex
open scoped ComplexOrder

namespace ZeroConductivity

section Sector
variable {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem ip_adj (M : Matrix n n ℂ) (φ ψ : n → ℂ) : star φ ⬝ᵥ (M *ᵥ ψ) = star (Mᴴ *ᵥ φ) ⬝ᵥ ψ := by
  rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

/-- A lower bound for the eigenvalues in an eigenspace of `Nm` is a lower bound for the quadratic form there. -/
theorem sector_bound (H Nm : Matrix n n ℂ) (hH : H.IsHermitian) (hc : Nm * H = H * Nm) (ν : ℂ) (E : ℝ)
    (hE : ∀ (ψ : n → ℂ) (e : ℝ), ψ ≠ 0 → Nm *ᵥ ψ = ν • ψ → H *ᵥ ψ = (e : ℂ) • ψ → E ≤ e) (w : n → ℂ) (hw : Nm *ᵥ w = ν • w) :
    E * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (H *ᵥ w)).re := by
  let S : Submodule ℂ (EuclideanSpace ℂ n) :=
    { carrier := {v | Nm *ᵥ v.ofLp = ν • v.ofLp}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [WithLp.ofLp_add, mulVec_add, smul_add, ha, hb]
      zero_mem' := by simp
      smul_mem' := fun r a ha => by
        simp only [Set.mem_setOf_eq] at ha ⊢
        rw [WithLp.ofLp_smul, mulVec_smul, ha, smul_comm] }
  let T : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n := Matrix.toLpLin 2 2 H
  have hTa : ∀ v, (T v).ofLp = H *ᵥ v.ofLp := fun v => rfl
  have hT : T.IsSymmetric := fun x y => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, hTa, hTa, star_mulVec, hH.eq,
      dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]
  have hinv : ∀ v ∈ S, T v ∈ S := fun v hv => by
    have hv' : Nm *ᵥ v.ofLp = ν • v.ofLp := hv
    change Nm *ᵥ (T v).ofLp = ν • (T v).ofLp
    rw [hTa, mulVec_mulVec, hc, ← mulVec_mulVec, hv', mulVec_smul]
  have hT' := hT.restrict_invariant hinv
  let b := hT'.eigenvectorBasis rfl
  let w' : S := ⟨WithLp.toLp 2 w, hw⟩
  have key : ∀ i, E ≤ hT'.eigenvalues rfl i := fun i => by
    refine hE ((b i : EuclideanSpace ℂ n)).ofLp _ ?_ (b i).2 ?_
    · intro h0
      refine b.orthonormal.ne_zero i (Subtype.ext ?_)
      ext j; exact congrFun h0 j
    · exact congrArg (fun v : S => (v : EuclideanSpace ℂ n).ofLp) (hT'.apply_eigenvectorBasis rfl i)
  have e1 : (star w ⬝ᵥ w).re = ∑ i, ‖inner ℂ (b i) w'‖ ^ 2 := by
    have h1 : star w ⬝ᵥ w = inner ℂ w' w' := by rw [dotProduct_comm]; rfl
    rw [h1, ← b.sum_inner_mul_inner, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← inner_conj_symm w' (b i), Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have e2 : (star w ⬝ᵥ (H *ᵥ w)).re = ∑ i, hT'.eigenvalues rfl i * ‖inner ℂ (b i) w'‖ ^ 2 := by
    have h1 : star w ⬝ᵥ (H *ᵥ w) = inner ℂ w' (T.restrict hinv w') := by rw [dotProduct_comm]; rfl
    rw [h1, ← b.sum_inner_mul_inner, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← hT', hT'.apply_eigenvectorBasis rfl i, inner_smul_left, ← inner_conj_symm w' (b i), mul_left_comm, Complex.conj_mul',
      ← Complex.ofReal_pow]
    change ((starRingEnd ℂ) ((hT'.eigenvalues rfl i : ℝ) : ℂ) * _).re = _
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [e1, e2, mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (key i) (sq_nonneg _)

omit [DecidableEq n] in
/-- The eigenvalues of a matrix are bounded. -/
theorem eig_bound (H : Matrix n n ℂ) (ψ : n → ℂ) (e : ℝ) (h0 : ψ ≠ 0) (h : H *ᵥ ψ = (e : ℂ) • ψ) : -(∑ i, ∑ j, ‖H i j‖) ≤ e := by
  have h1 : 0 < ∑ i, ‖ψ i‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    exact sum_pos' (fun i _ => norm_nonneg _) ⟨i, mem_univ _, norm_pos_iff.2 hi⟩
  have h2 : |e| * ∑ i, ‖ψ i‖ ≤ (∑ i, ∑ j, ‖H i j‖) * ∑ i, ‖ψ i‖ := by
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun i _ => ?_
    have h3 := congrFun h i
    rw [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at h3
    calc |e| * ‖ψ i‖ = ‖∑ j, H i j * ψ j‖ := by rw [h3, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ j, ‖H i j‖ * ‖ψ j‖ := (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ => norm_mul _ _))
      _ ≤ ∑ j, ‖H i j‖ * ∑ i, ‖ψ i‖ := sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => ‖ψ i‖) (fun i _ => norm_nonneg _) (mem_univ j)) (norm_nonneg _)
      _ = _ := by rw [sum_mul]
  have h4 := le_of_mul_le_mul_right h2 h1
  linarith [neg_abs_le e]

end Sector

section Charge
variable {Λ : Type} [DecidableEq Λ] [Fintype Λ] {n : Type} [Fintype n] [DecidableEq n] {c d : Λ → Spin → Matrix n n ℂ}

/-- `∑_z f_z n_z`. -/
def chg (c d : Λ → Spin → Matrix n n ℂ) (f : Λ → ℂ) : Matrix n n ℂ := ∑ z, f z • num c d z

theorem chg_d (h : CAR c d) (f : Λ → ℂ) (x : Λ) (s : Spin) : cm (chg c d f) (d x s) = f x • d x s := by
  have key : ∀ z r, cm (d z r * c z r) (d x s) = if z = x ∧ r = s then d x s else 0 := fun z r => by
    have h1 := h.cd z r x s
    have h2 := h.dd z r x s
    rw [cm_apply]
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e
      rw [if_pos ⟨rfl, rfl⟩] at h1
      linear_combination (norm := noncomm_ring) d z r * h1 - h2 * c z r
    · rw [if_neg e] at h1
      linear_combination (norm := noncomm_ring) d z r * h1 - h2 * c z r
  rw [chg, cm_sum_left, sum_eq_single x]
  · rw [num, hop, cm_apply, add_mul, mul_add, add_sub_add_comm, ← cm_apply, ← cm_apply, key, key]
    cases s <;> simp
  · intro z _ hz
    rw [num, hop, cm_apply, add_mul, mul_add, add_sub_add_comm, ← cm_apply, ← cm_apply, key, key]
    simp [hz]
  · simp

theorem chg_c (h : CAR c d) (f : Λ → ℂ) (y : Λ) (s : Spin) : cm (chg c d f) (c y s) = - f y • c y s := by
  have key : ∀ z r, cm (d z r * c z r) (c y s) = if y = z ∧ s = r then - c y s else 0 := fun z r => by
    have h1 := h.cc z r y s
    have h2 := h.cd y s z r
    rw [cm_apply]
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e
      rw [if_pos ⟨rfl, rfl⟩] at h2
      linear_combination (norm := noncomm_ring) d y s * h1 - h2 * c y s
    · rw [if_neg e] at h2
      linear_combination (norm := noncomm_ring) d z r * h1 - h2 * c z r
  rw [chg, cm_sum_left, sum_eq_single y]
  · rw [num, hop, cm_apply, add_mul, mul_add, add_sub_add_comm, ← cm_apply, ← cm_apply, key, key]
    cases s <;> simp
  · intro z _ hz
    rw [num, hop, cm_apply, add_mul, mul_add, add_sub_add_comm, ← cm_apply, ← cm_apply, key, key]
    simp [hz.symm]
  · simp

theorem chg_hop (h : CAR c d) (f : Λ → ℂ) (x y : Λ) : cm (chg c d f) (hop c d x y) = (f x - f y) • hop c d x y := by
  rw [hop, map_add, cm_mul, cm_mul, chg_d h, chg_d h, chg_c h, chg_c h]
  simp only [smul_mul_assoc, mul_smul_comm, ← add_smul, smul_add]
  rw [show f x + -f y = f x - f y by ring]

theorem chg_num (h : CAR c d) (f : Λ → ℂ) (z : Λ) : cm (chg c d f) (num c d z) = 0 := by
  rw [num, chg_hop h, sub_self, zero_smul]

theorem chg_etaP (h : CAR c d) (ε : Λ → ℂ) : cm (chg c d 1) (etaP d ε) = (2 : ℂ) • etaP d ε := by
  rw [etaP, map_sum, smul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [map_smul, cm_mul, chg_d h, chg_d h, smul_mul_assoc, mul_smul_comm, ← add_smul, smul_comm]
  congr 2; simp only [Pi.one_apply]; norm_num

end Charge

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-- **The Hubbard model** `H = -∑_{x ∈ A, y ∉ A} t_{xy} ∑_s (c*_{xs} c_{ys} + c*_{ys} c_{xs}) + ∑_z U_z/2 (n_z - 1)²`. -/
noncomputable def hubbard (A : Finset Λ) (t : Λ → Λ → ℝ) (U : Λ → ℝ) : Matrix (Conf Λ) (Conf Λ) ℂ :=
  ∑ z, ((U z / 2 : ℝ) : ℂ) • ((num cE dE z - 1) * (num cE dE z - 1)) - ∑ x ∈ A, ∑ y ∈ Aᶜ, (t x y : ℂ) • bondD cE dE x y

/-- The number of electrons. -/
def Ntot : Matrix (Conf Λ) (Conf Λ) ℂ := ∑ z : Λ, num cE dE z

/-- `ψ` is an eigenvector of `H` with `N` electrons and energy `E`. -/
def IsState (H : Matrix (Conf Λ) (Conf Λ) ℂ) (N : ℕ) (E : ℝ) (ψ : Conf Λ → ℂ) : Prop :=
  ψ ≠ 0 ∧ Ntot *ᵥ ψ = (N : ℂ) • ψ ∧ H *ᵥ ψ = (E : ℂ) • ψ

/-- `E(N)`: the lowest energy with `N` electrons. -/
noncomputable def lowest (H : Matrix (Conf Λ) (Conf Λ) ℂ) (N : ℕ) : ℝ := sInf {E : ℝ | ∃ ψ, IsState H N E ψ}

/-- The sign of the sublattice. -/
def sgnA (A : Finset Λ) (z : Λ) : ℂ := if z ∈ A then 1 else -1

/-- `O = ∑_{x ∈ A, y ∉ A} w_{xy} j_{xy} + ∑_z f_z (n_z - 1)`. -/
def obs (A : Finset Λ) (w : Λ → Λ → ℂ) (f : Λ → ℂ) : Matrix (Conf Λ) (Conf Λ) ℂ :=
  ∑ x ∈ A, ∑ y ∈ Aᶜ, w x y • cur cE dE x y + ∑ z, f z • (num cE dE z - 1)

theorem lowest_le {H : Matrix (Conf Λ) (Conf Λ) ℂ} {N : ℕ} {E : ℝ} {ψ : Conf Λ → ℂ} (h : IsState H N E ψ) : lowest H N ≤ E :=
  csInf_le ⟨-(∑ i, ∑ j, ‖H i j‖), fun e ⟨ψ, h0, _, h2⟩ => eig_bound H ψ e h0 h2⟩ ⟨ψ, h⟩

theorem sgnA_sq (A : Finset Λ) (z : Λ) : sgnA A z * sgnA A z = 1 := by unfold sgnA; split_ifs <;> norm_num

theorem etaP_star (A : Finset Λ) : (etaP (dE (Λ := Λ)) (sgnA A))ᴴ = etaM cE (sgnA A) := by
  rw [etaP, conjTranspose_sum, etaM]
  refine sum_congr rfl fun z _ => ?_
  rw [conjTranspose_smul, conjTranspose_mul, dE, dE, conjTranspose_conjTranspose, conjTranspose_conjTranspose]
  congr 1; unfold sgnA; split_ifs <;> simp

theorem hop_star (x y : Λ) : (hop cE dE x y)ᴴ = hop cE dE y x := by
  simp only [hop, conjTranspose_add, conjTranspose_mul, dE, conjTranspose_conjTranspose]

theorem num_star (z : Λ) : (num cE dE z)ᴴ = num cE dE z := hop_star z z

theorem hubbard_herm (A : Finset Λ) (t : Λ → Λ → ℝ) (U : Λ → ℝ) : (hubbard A t U).IsHermitian := by
  unfold Matrix.IsHermitian hubbard bondD
  simp only [conjTranspose_sub, conjTranspose_sum, conjTranspose_smul, conjTranspose_mul, conjTranspose_add, hop_star, num_star,
    conjTranspose_one, Complex.star_def, Complex.conj_ofReal, add_comm]

theorem etaP_hubbard (A : Finset Λ) (t : Λ → Λ → ℝ) (U : Λ → ℝ) : cm (etaP dE (sgnA A)) (hubbard A t U) = 0 := by
  rw [hubbard, map_sub, map_sum, map_sum, sum_eq_zero, sum_eq_zero, sub_zero]
  · intro x hx
    rw [map_sum]
    refine sum_eq_zero fun y hy => ?_
    rw [map_smul, etaP_bondD car, smul_zero]
    rw [mem_compl] at hy
    simp [sgnA, hx, hy]
  · intro z _
    rw [map_smul, etaP_int car, smul_zero]

theorem etaM_hubbard (A : Finset Λ) (t : Λ → Λ → ℝ) (U : Λ → ℝ) : cm (etaM cE (sgnA A)) (hubbard A t U) = 0 := by
  have h := congrArg conjTranspose (etaP_hubbard A t U)
  rw [cm_apply, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, etaP_star, (hubbard_herm A t U).eq, conjTranspose_zero] at h
  rw [cm_swap, cm_apply, h, neg_zero]

theorem Ntot_eq : (Ntot : Matrix (Conf Λ) (Conf Λ) ℂ) = chg cE dE 1 := by simp [Ntot, chg]

theorem Ntot_hubbard (A : Finset Λ) (t : Λ → Λ → ℝ) (U : Λ → ℝ) : cm Ntot (hubbard A t U) = 0 := by
  rw [Ntot_eq, hubbard, map_sub, map_sum, map_sum, sum_eq_zero, sum_eq_zero, sub_zero]
  · intro x _
    rw [map_sum]
    refine sum_eq_zero fun y _ => ?_
    rw [map_smul, bondD, map_add, chg_hop car, chg_hop car]; simp
  · intro z _
    rw [map_smul, cm_mul, map_sub, chg_num car, cm_one]; simp

theorem Ntot_obs (A : Finset Λ) (w : Λ → Λ → ℂ) (f : Λ → ℂ) : cm Ntot (obs A w f) = 0 := by
  rw [Ntot_eq, obs, map_add, map_sum, map_sum, sum_eq_zero, sum_eq_zero, add_zero]
  · intro z _
    rw [map_smul, map_sub, chg_num car, cm_one]; simp
  · intro x _
    rw [map_sum]
    refine sum_eq_zero fun y _ => ?_
    rw [map_smul, cur, map_smul, map_sub, chg_hop car, chg_hop car]; simp

/-- `[η⁻, [η⁺, O]] = 2O`. -/
theorem rank_obs (A : Finset Λ) (w : Λ → Λ → ℂ) (f : Λ → ℂ) :
    cm (etaM cE (sgnA A)) (cm (etaP dE (sgnA A)) (obs A w f)) = (2 : ℂ) • obs A w f := by
  simp only [obs, map_add, map_sum, map_smul, smul_add, smul_sum]
  congr 1
  · refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    rw [mem_compl] at hy
    have hne : x ≠ y := fun e => hy (e ▸ hx)
    rw [rank_cur car (sgnA A) hne (by simp [sgnA, hx]) (by simp [sgnA, hy]), smul_comm]
  · refine sum_congr rfl fun z _ => ?_
    rw [rank_num car _ (sgnA_sq A), smul_comm]

theorem mulVec_of_cm {X Y : Matrix (Conf Λ) (Conf Λ) ℂ} (h : cm X Y = 0) (ψ : Conf Λ → ℂ) : X *ᵥ (Y *ᵥ ψ) = Y *ᵥ (X *ᵥ ψ) := by
  rw [mulVec_mulVec, mulVec_mulVec, sub_eq_zero.1 (show X * Y - Y * X = 0 from h)]

/-- `η⁺` adds two electrons and keeps the energy. -/
theorem raise (A : Finset Λ) (ψ : Conf Λ → ℂ) (N : ℕ) (h : Ntot *ᵥ ψ = (N : ℂ) • ψ) :
    Ntot *ᵥ (etaP dE (sgnA A) *ᵥ ψ) = ((N + 2 : ℕ) : ℂ) • (etaP dE (sgnA A) *ᵥ ψ) := by
  have h1 : Ntot * etaP dE (sgnA A) = etaP dE (sgnA A) * Ntot + (2 : ℂ) • etaP dE (sgnA A) := by
    rw [Ntot_eq, ← chg_etaP car, cm_apply]; abel
  rw [mulVec_mulVec, h1, add_mulVec, ← mulVec_mulVec, h, mulVec_smul, smul_mulVec, ← add_smul]
  push_cast; rfl

section Ground
variable {A : Finset Λ} {t : Λ → Λ → ℝ} {U : Λ → ℝ} {Ω : Conf Λ → ℂ}

theorem ground_plus {N : ℕ} {E : ℝ} (hΩ : IsState (hubbard A t U) N E Ω) (hg : E < lowest (hubbard A t U) (N + 2)) :
    etaP dE (sgnA A) *ᵥ Ω = 0 := by
  by_contra h
  refine absurd (lowest_le ⟨h, raise A Ω N hΩ.2.1, ?_⟩) (not_le.2 hg)
  rw [← mulVec_of_cm (etaP_hubbard A t U), hΩ.2.2, mulVec_smul]

theorem ground_zero {E : ℝ} (hΩ : IsState (hubbard A t U) (Fintype.card Λ) E Ω) :
    (∑ z : Λ, (num cE dE z - 1)) *ᵥ Ω = 0 := by
  rw [sum_sub_distrib, sub_mulVec, show ∑ z : Λ, num cE dE z = Ntot from rfl, hΩ.2.1, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_mulVec, one_mulVec, sub_self]

theorem ground_minus {E : ℝ} (hΩ : IsState (hubbard A t U) (Fintype.card Λ) E Ω) (hP : etaP dE (sgnA A) *ᵥ Ω = 0) :
    etaM cE (sgnA A) *ᵥ Ω = 0 := by
  have h1 : etaP dE (sgnA A) *ᵥ (etaM cE (sgnA A) *ᵥ Ω) = 0 := by
    have h2 := congrArg (· *ᵥ Ω) (etaP_etaM (c := cE) (d := dE) car (sgnA A) (sgnA_sq A))
    simp only [cm_apply, sub_mulVec, ← mulVec_mulVec, hP, mulVec_zero, sub_zero, ground_zero hΩ] at h2
    exact h2
  rw [← dotProduct_star_self_eq_zero, ← etaP_star, ← ip_adj, etaP_star, h1, dotProduct_zero]

/-- For a vector `Ω` of pseudospin zero `η⁻ η⁺ O Ω = 2 O Ω`. -/
theorem rank_vec (hP : etaP dE (sgnA A) *ᵥ Ω = 0) (hM : etaM cE (sgnA A) *ᵥ Ω = 0) (w : Λ → Λ → ℂ) (f : Λ → ℂ) :
    etaM cE (sgnA A) *ᵥ (etaP dE (sgnA A) *ᵥ (obs A w f *ᵥ Ω)) = (2 : ℂ) • (obs A w f *ᵥ Ω) := by
  have h := congrArg (· *ᵥ Ω) (rank_obs A w f)
  simp only [cm_apply, mul_sub, sub_mul, sub_mulVec, ← mulVec_mulVec, hP, hM, mulVec_zero, sub_zero, smul_mulVec] at h
  exact h

/-- The energy of `O Ω` is above the energy of two added electrons. -/
theorem gap_obs {E : ℝ} (hΩ : IsState (hubbard A t U) (Fintype.card Λ) E Ω) (hP : etaP dE (sgnA A) *ᵥ Ω = 0)
    (hM : etaM cE (sgnA A) *ᵥ Ω = 0) (w : Λ → Λ → ℂ) (f : Λ → ℂ) :
    lowest (hubbard A t U) (Fintype.card Λ + 2) * (star (obs A w f *ᵥ Ω) ⬝ᵥ (obs A w f *ᵥ Ω)).re
      ≤ (star (obs A w f *ᵥ Ω) ⬝ᵥ (hubbard A t U *ᵥ (obs A w f *ᵥ Ω))).re := by
  set u := obs A w f *ᵥ Ω with hu
  set v := etaP dE (sgnA A) *ᵥ u with hv
  have r : etaM cE (sgnA A) *ᵥ v = (2 : ℂ) • u := rank_vec hP hM w f
  have hNu : Ntot *ᵥ u = (Fintype.card Λ : ℂ) • u := by rw [hu, mulVec_of_cm (Ntot_obs A w f), hΩ.2.1, mulVec_smul]
  have h1 := sector_bound (hubbard A t U) Ntot (hubbard_herm A t U) (sub_eq_zero.1 (Ntot_hubbard A t U)) _
    (lowest (hubbard A t U) (Fintype.card Λ + 2)) (fun ψ e h0 h2 h3 => lowest_le ⟨h0, h2, h3⟩) v (raise A u _ hNu)
  have e0 : ∀ y, star v ⬝ᵥ y = star u ⬝ᵥ (etaM cE (sgnA A) *ᵥ y) := fun y => by
    rw [hv, ← etaP_star, ip_adj, conjTranspose_conjTranspose]
  have e1 : star v ⬝ᵥ v = 2 * (star u ⬝ᵥ u) := by
    rw [e0, r, dotProduct_smul, smul_eq_mul]
  have e2 : star v ⬝ᵥ (hubbard A t U *ᵥ v) = 2 * (star u ⬝ᵥ (hubbard A t U *ᵥ u)) := by
    rw [e0, mulVec_of_cm (etaM_hubbard A t U), r, mulVec_smul, dotProduct_smul, smul_eq_mul]
  rw [e1, e2] at h1
  have e3 : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z => by simp
  rw [e3, e3] at h1
  linarith

theorem obs_star (f : Λ → ℂ) : (obs A 0 f)ᴴ = obs A 0 (star f) := by
  simp only [obs, Pi.zero_apply, zero_smul, sum_const_zero, zero_add, conjTranspose_sum, conjTranspose_smul, conjTranspose_sub,
    num_star, conjTranspose_one, Pi.star_apply]

theorem obs_chg (f : Λ → ℂ) (Y : Matrix (Conf Λ) (Conf Λ) ℂ) : cm (obs A 0 f) Y = cm (chg cE dE f) Y := by
  have : obs A 0 f = chg cE dE f - (∑ z, f z) • 1 := by
    simp only [obs, Pi.zero_apply, zero_smul, sum_const_zero, zero_add, smul_sub, sum_sub_distrib, chg, sum_smul]
  rw [this, cm_apply, cm_apply, sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]; abel

/-- `[ρ*, [ρ, H]] = -∑ t_{xy} |f_x - f_y|² D_{xy}`. -/
theorem double_comm (f : Λ → ℂ) : cm (obs A 0 (star f)) (cm (obs A 0 f) (hubbard A t U))
    = - ∑ x ∈ A, ∑ y ∈ Aᶜ, ((t x y * ‖f x - f y‖ ^ 2 : ℝ) : ℂ) • bondD cE dE x y := by
  have e1 : cm (chg cE dE f) (hubbard A t U)
      = - ∑ x ∈ A, ∑ y ∈ Aᶜ, (t x y : ℂ) • ((f x - f y) • (hop cE dE x y - hop cE dE y x)) := by
    rw [hubbard, map_sub, map_sum, sum_eq_zero, zero_sub, map_sum]
    · congr 1
      refine sum_congr rfl fun x _ => ?_
      rw [map_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [map_smul, bondD, map_add, chg_hop car, chg_hop car, smul_sub, sub_eq_add_neg ((f x - f y) • _), ← neg_smul, neg_sub]
    · intro z _
      rw [map_smul, cm_mul, map_sub, chg_num car, cm_one]; simp
  rw [obs_chg, obs_chg, e1, map_neg, map_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun y _ => ?_
  have e2 : (star f x - star f y) • hop cE dE x y - (star f y - star f x) • hop cE dE y x
      = (star f x - star f y) • (hop cE dE x y + hop cE dE y x) := by
    rw [smul_add, ← neg_sub (star f x) (star f y), neg_smul, sub_neg_eq_add]
  rw [map_smul, map_smul, map_sub, chg_hop car, chg_hop car, bondD, e2, smul_smul, smul_smul]
  congr 1
  rw [Pi.star_apply, Pi.star_apply, ← star_sub, mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

/-- `|<D_{xy}>| ≤ <n_x> + <n_y>`. -/
theorem bond_le (x y : Λ) : |(star Ω ⬝ᵥ (bondD cE dE x y *ᵥ Ω)).re|
    ≤ (star Ω ⬝ᵥ (num cE dE x *ᵥ Ω)).re + (star Ω ⬝ᵥ (num cE dE y *ᵥ Ω)).re := by
  have h0 : ∀ (u v : Λ) (s : Spin), star Ω ⬝ᵥ ((dE u s * cE v s) *ᵥ Ω) = star (cE u s *ᵥ Ω) ⬝ᵥ (cE v s *ᵥ Ω) := fun u v s => by
    rw [← mulVec_mulVec, ip_adj, dE, conjTranspose_conjTranspose]
  have key : ∀ a b : Conf Λ → ℂ, |(star a ⬝ᵥ b + star b ⬝ᵥ a).re| ≤ (star a ⬝ᵥ a).re + (star b ⬝ᵥ b).re := fun a b => by
    have p1 := (Complex.le_def.1 (dotProduct_star_self_nonneg (a + b))).1
    have p2 := (Complex.le_def.1 (dotProduct_star_self_nonneg (a - b))).1
    simp only [star_add, star_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, Complex.add_re, Complex.sub_re,
      Complex.zero_re] at p1 p2
    rw [Complex.add_re, abs_le]; constructor <;> linarith
  have h1 := key (cE x .up *ᵥ Ω) (cE y .up *ᵥ Ω)
  have h2 := key (cE x .dn *ᵥ Ω) (cE y .dn *ᵥ Ω)
  simp only [num, bondD, hop, add_mulVec, dotProduct_add, h0, Complex.add_re] at h1 h2 ⊢
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Theorem 3 (selection rule).**  Let `V` be the number of sites and suppose that two added electrons cost energy,
`E(V+2) > E(V)`.  Let `Ω` be any ground state with `V` electrons.  Then (1) `Ω` has pseudospin zero; (2) every current and charge
operator `O` leads from `Ω` only to energies `≥ E(V+2)`; (3) the fluctuations of the charge are bounded by the gap. -/
theorem selection_rule (hΩ : IsState (hubbard A t U) (Fintype.card Λ) (lowest (hubbard A t U) (Fintype.card Λ)) Ω)
    (hg : lowest (hubbard A t U) (Fintype.card Λ) < lowest (hubbard A t U) (Fintype.card Λ + 2)) :
    (etaP dE (sgnA A) *ᵥ Ω = 0 ∧ etaM cE (sgnA A) *ᵥ Ω = 0 ∧ (∑ z : Λ, (num cE dE z - 1)) *ᵥ Ω = 0) ∧
    (∀ (w : Λ → Λ → ℂ) (f : Λ → ℂ) (E : ℝ) (φ : Conf Λ → ℂ), IsState (hubbard A t U) (Fintype.card Λ) E φ →
      E < lowest (hubbard A t U) (Fintype.card Λ + 2) → star φ ⬝ᵥ (obs A w f *ᵥ Ω) = 0) ∧
    (star Ω ⬝ᵥ Ω = 1 → ∀ f : Λ → ℂ, (star Ω ⬝ᵥ (((obs A 0 f)ᴴ * obs A 0 f) *ᵥ Ω)).re
      ≤ 1 / (lowest (hubbard A t U) (Fintype.card Λ + 2) - lowest (hubbard A t U) (Fintype.card Λ))
        * ∑ x ∈ A, ∑ y ∈ Aᶜ, |t x y| * ‖f x - f y‖ ^ 2) := by
  have hP := ground_plus hΩ hg
  have hM := ground_minus hΩ hP
  refine ⟨⟨hP, hM, ground_zero hΩ⟩, fun w f E φ hφ hE => ?_, fun h1 f => ?_⟩
  · have h2 : (2 : ℂ) * (star φ ⬝ᵥ (obs A w f *ᵥ Ω)) = 0 := by
      rw [← smul_eq_mul, ← dotProduct_smul, ← rank_vec hP hM, ip_adj, ← etaP_star, conjTranspose_conjTranspose,
        ground_plus hφ hE, star_zero, zero_dotProduct]
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  · set H := hubbard A t U with hH
    set E0 := lowest H (Fintype.card Λ)
    set E2 := lowest H (Fintype.card Λ + 2)
    have hs := obs_star (A := A) f
    have hs' := obs_star (A := A) (star f)
    rw [star_star] at hs'
    have g1 := gap_obs hΩ hP hM 0 f
    have g2 := gap_obs hΩ hP hM 0 (star f)
    have hcomm : obs A 0 f * obs A 0 (star f) = obs A 0 (star f) * obs A 0 f := by
      refine sub_eq_zero.1 ?_
      rw [← cm_apply, obs_chg, obs, map_add, map_sum, map_sum, sum_eq_zero, sum_eq_zero, add_zero]
      · intro z _; rw [map_smul, map_sub, chg_num car, cm_one]; simp
      · intro x _; simp
    -- the norms of `ρ Ω` and `ρ* Ω`
    have n1 : star (obs A 0 f *ᵥ Ω) ⬝ᵥ (obs A 0 f *ᵥ Ω) = star Ω ⬝ᵥ ((obs A 0 (star f) * obs A 0 f) *ᵥ Ω) := by
      rw [← mulVec_mulVec, ip_adj _ Ω, hs']
    have n2 : star (obs A 0 (star f) *ᵥ Ω) ⬝ᵥ (obs A 0 (star f) *ᵥ Ω) = star Ω ⬝ᵥ ((obs A 0 (star f) * obs A 0 f) *ᵥ Ω) := by
      rw [← hcomm, ← mulVec_mulVec, ip_adj _ Ω, hs]
    have m1 : star (obs A 0 f *ᵥ Ω) ⬝ᵥ (H *ᵥ (obs A 0 f *ᵥ Ω)) = star Ω ⬝ᵥ ((obs A 0 (star f) * H * obs A 0 f) *ᵥ Ω) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ip_adj _ Ω, hs']
    have m2 : star (obs A 0 (star f) *ᵥ Ω) ⬝ᵥ (H *ᵥ (obs A 0 (star f) *ᵥ Ω))
        = star Ω ⬝ᵥ ((obs A 0 f * H * obs A 0 (star f)) *ᵥ Ω) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ip_adj _ Ω, hs]
    have hHO : H *ᵥ Ω = (E0 : ℂ) • Ω := hΩ.2.2
    have k1 : star Ω ⬝ᵥ ((obs A 0 (star f) * obs A 0 f * H) *ᵥ Ω) = E0 * (star Ω ⬝ᵥ ((obs A 0 (star f) * obs A 0 f) *ᵥ Ω)) := by
      rw [← mulVec_mulVec, hHO, mulVec_smul, dotProduct_smul, smul_eq_mul]
    have k2 : star Ω ⬝ᵥ ((H * (obs A 0 f * obs A 0 (star f))) *ᵥ Ω) = E0 * (star Ω ⬝ᵥ ((obs A 0 (star f) * obs A 0 f) *ᵥ Ω)) := by
      rw [← mulVec_mulVec, ip_adj, (hubbard_herm A t U).eq, hHO, hcomm, star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def,
        Complex.conj_ofReal]
    have dc := congrArg (fun M => (star Ω ⬝ᵥ (M *ᵥ Ω)).re) (double_comm (A := A) (t := t) (U := U) f)
    simp only [cm_apply, ← hH] at dc
    rw [show obs A 0 (star f) * (obs A 0 f * H - H * obs A 0 f) - (obs A 0 f * H - H * obs A 0 f) * obs A 0 (star f)
        = obs A 0 (star f) * obs A 0 f * H + H * (obs A 0 f * obs A 0 (star f)) - obs A 0 (star f) * H * obs A 0 f
          - obs A 0 f * H * obs A 0 (star f) by noncomm_ring, sub_mulVec, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_sub,
      dotProduct_add, k1, k2, ← m1, ← m2, neg_mulVec, dotProduct_neg, sum_mulVec, dotProduct_sum] at dc
    -- one electron at every site
    have n0 : ∀ z, (star Ω ⬝ᵥ (num cE dE z *ᵥ Ω)).re = 1 := fun z => by
      have e : obs A 0 (Pi.single z 1) = num cE dE z - 1 := by
        rw [obs, sum_eq_zero (fun x _ => sum_eq_zero fun y _ => by simp), zero_add,
          sum_eq_single z (fun y _ hy => by rw [Pi.single_eq_of_ne hy, zero_smul]) (by simp)]; simp
      have h2 : (2 : ℂ) * (star Ω ⬝ᵥ (obs A 0 (Pi.single z 1) *ᵥ Ω)) = 0 := by
        rw [← smul_eq_mul, ← dotProduct_smul, ← rank_vec hP hM, ip_adj, ← etaP_star, conjTranspose_conjTranspose, hP, star_zero,
          zero_dotProduct]
      have h3 := (mul_eq_zero.1 h2).resolve_left two_ne_zero
      rw [e, sub_mulVec, one_mulVec, dotProduct_sub, h1, sub_eq_zero] at h3
      rw [h3, Complex.one_re]
    have up : (∑ x ∈ A, star Ω ⬝ᵥ ((∑ y ∈ Aᶜ, ((t x y * ‖f x - f y‖ ^ 2 : ℝ) : ℂ) • bondD cE dE x y) *ᵥ Ω)).re
        ≤ 2 * ∑ x ∈ A, ∑ y ∈ Aᶜ, |t x y| * ‖f x - f y‖ ^ 2 := by
      rw [Complex.re_sum, mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [sum_mulVec, dotProduct_sum, Complex.re_sum, mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
      have b1 := bond_le (Ω := Ω) x y
      rw [n0, n0] at b1
      calc _ ≤ |t x y * ‖f x - f y‖ ^ 2| * |(star Ω ⬝ᵥ (bondD cE dE x y *ᵥ Ω)).re| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ |t x y| * ‖f x - f y‖ ^ 2 * (1 + 1) := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg ‖f x - f y‖)]
            exact mul_le_mul_of_nonneg_left b1 (by positivity)
        _ = _ := by ring
    rw [n1] at g1
    rw [n2] at g2
    set q := star Ω ⬝ᵥ ((obs A 0 (star f) * obs A 0 f) *ᵥ Ω)
    simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.re_ofReal_mul] at dc
    have hpos : 0 < E2 - E0 := sub_pos.2 hg
    rw [hs, one_div, ← div_eq_inv_mul, le_div_iff₀ hpos]
    change q.re * (E2 - E0) ≤ _
    have g1' : E2 * q.re ≤ _ := g1
    have g2' : E2 * q.re ≤ _ := g2
    nlinarith [g1', g2', up, dc]

end Ground

end ZeroConductivity
