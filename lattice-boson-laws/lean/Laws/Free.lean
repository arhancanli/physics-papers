import Mathlib
import Laws.Odd

/-!
# No repulsion at all (`U_x = 0` for every site)

The ground state is `b^N |0⟩` with `b = ∑ φ_z a*_z`, `φ > 0` the ground state of one particle (`BH.free_ground`), and `E N = N E 1` (`BH.free_E`).
Rotated, `b_1 b_2` is `(P*_φ² + M*_φ²) / 2`, so the amplitudes of `ψ ⊗ ψ` in the folded basis are nonnegative here as well (`BH.free_nonneg`).
-/

namespace BoseHubbard
open Finset Sum
open scoped ComplexConjugate InnerProductSpace

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- `∑ φ_z a*_z` for the creation operators `d`. -/
noncomputable def lin {ι : Type*} (φ : Λ → ℝ) (d : Λ → ι) : Module.End ℂ (Fock ι) := ∑ z, (φ z : ℂ) • dF (d z)

omit [Fintype Λ] in
theorem dF_vac (z : Λ) : dF z (vac : Fock Λ) = mon (Finsupp.single z 1) := by
  show (MvPolynomial.X z * MvPolynomial.C 1 : MvPolynomial Λ ℂ) = MvPolynomial.monomial (Finsupp.single z 1) 1
  rw [MvPolynomial.C_1, mul_one]; rfl

theorem lin_vac_co (φ : Λ → ℝ) (x : Λ) : co (Finsupp.single x 1) (lin φ id (vac : Fock Λ)) = φ x := by
  simp only [lin, id, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, dF_vac, co_mon, smul_eq_mul]
  rw [sum_eq_single x]
  · simp
  · intro z _ hz
    rw [if_neg, mul_zero]
    exact fun h => hz (Finsupp.single_left_injective one_ne_zero h)
  · simp

theorem lin_mem (φ : Λ → ℝ) {N : ℕ} {f : Fock Λ} (hf : f ∈ particles Λ N) : lin φ id f ∈ particles Λ (N + 1) := by
  rw [particles_eq] at hf ⊢
  have h : Sh (ch (fun _ : Λ => (1 : ℤ))) 1 (lin φ id) := Sh.sum fun z _ => Sh.smul _ ((sh_d z).congr (ch_single _ z))
  have := h.mem hf
  exact_mod_cast this

theorem vac_mem : (vac : Fock Λ) ∈ particles Λ 0 := fun m hm => by
  refine (MvPolynomial.coeff_C m (1 : ℂ)).trans (if_neg fun h => hm ?_)
  subst h; simp

/-- A state of one particle. -/
theorem one_form {p : Fock Λ} (hp : p ∈ particles Λ 1) (φ : Λ → ℝ) (h : ∀ x, co (Finsupp.single x 1) p = φ x) : p = lin φ id vac := by
  refine ext_co fun m => ?_
  by_cases hm : ∑ x, m x = 1
  · obtain ⟨x, hx⟩ : ∃ x, m x ≠ 0 := by
      by_contra hc
      push Not at hc
      simp [hc] at hm
    have h1 : (m - Finsupp.single x 1) + Finsupp.single x 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hx))
    have h2 : m - Finsupp.single x 1 = 0 := by
      have h3 : ∑ v, (m - Finsupp.single x 1 : Λ →₀ ℕ) v + 1 = 1 := by
        conv_rhs => rw [← hm, ← h1]
        simp only [Finsupp.add_apply, sum_add_distrib]
        simp [Finsupp.single_apply]
      ext v
      have := single_le_sum (f := fun v => (m - Finsupp.single x 1 : Λ →₀ ℕ) v) (fun _ _ => Nat.zero_le _) (mem_univ v)
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    rw [h2, zero_add] at h1
    rw [← h1, h, lin_vac_co]
  · rw [hp m hm, lin_mem φ vac_mem m (by simpa using hm)]

variable (M : BH Λ)

theorem BH.H_free (h : ∀ x, M.u x = 0) (f : Fock Λ) :
    M.H f = -(∑ x, ∑ y, (M.t x y : ℂ) • dF x (cF y f)) + ∑ x, (M.w x : ℂ) • dF x (cF x f) := by
  simp [BH.H, Ham, h]

theorem cd_apply (y z : Λ) (f : Fock Λ) : cF y (dF z f) = dF z (cF y f) + if y = z then f else 0 := by
  have := congrArg (fun A : Module.End ℂ (Fock Λ) => A f) (fock_ccr.cd y z)
  simp only [Module.End.mul_apply, LinearMap.add_apply] at this
  rw [this]; split_ifs <;> simp

theorem dd_apply (y z : Λ) (f : Fock Λ) : dF y (dF z f) = dF z (dF y f) :=
  congrArg (fun A : Module.End ℂ (Fock Λ) => A f) (fock_ccr.dd y z)

theorem BH.free_comm (h : ∀ x, M.u x = 0) (z : Λ) (f : Fock Λ) :
    M.H (dF z f) = dF z (M.H f) + (-(∑ x, (M.t x z : ℂ) • dF x f) + (M.w z : ℂ) • dF z f) := by
  rw [M.H_free h, M.H_free h]
  have e1 : ∑ x, ∑ y, (M.t x y : ℂ) • dF x (cF y (dF z f))
      = dF z (∑ x, ∑ y, (M.t x y : ℂ) • dF x (cF y f)) + ∑ x, (M.t x z : ℂ) • dF x f := by
    rw [map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [cd_apply, map_add, smul_add, sum_add_distrib, map_sum, map_smul, dd_apply x z]
    congr 1
    rw [sum_eq_single z]
    · simp
    · intro y _ hy; simp [hy]
    · simp
  have e2 : ∑ x, (M.w x : ℂ) • dF x (cF x (dF z f)) = dF z (∑ x, (M.w x : ℂ) • dF x (cF x f)) + (M.w z : ℂ) • dF z f := by
    simp only [cd_apply, map_add, smul_add, sum_add_distrib, map_sum, map_smul]
    congr 1
    · exact sum_congr rfl fun x _ => by rw [dd_apply x z]
    · rw [sum_eq_single z]
      · simp
      · intro y _ hy; simp [hy]
      · simp
  rw [e1, e2, map_add, map_neg]
  abel

/-- The amplitudes of the ground state of one particle. -/
theorem BH.free_mode [Nonempty Λ] (h : ∀ x, M.u x = 0) : ∃ φ : Λ → ℝ, (∀ x, 0 < φ x) ∧
    ∀ f, M.H (lin φ id f) = lin φ id (M.H f) + (M.E 1 : ℂ) • lin φ id f := by
  obtain ⟨p, hp, -, hpe, hpos⟩ := M.exists_pos_ground 1
  have h1 : ∀ x : Λ, co (Finsupp.single x 1) p = ((co (Finsupp.single x 1) p).re : ℂ) := fun x =>
    Complex.ext (by simp) (by rw [(hpos _).1]; simp)
  refine ⟨fun x => (co (Finsupp.single x 1) p).re, fun x => (hpos _).2.2 (by simp [Finsupp.single_apply]), ?_⟩
  set φ : Λ → ℝ := fun x => (co (Finsupp.single x 1) p).re with hφ
  have hpv : p = lin φ id vac := one_form hp φ h1
  -- the commutator is again linear in the creation operators
  set c : Λ → ℝ := fun x => -(∑ z, M.t x z * φ z) + M.w x * φ x with hc
  have comm : ∀ f, M.H (lin φ id f) = lin φ id (M.H f) + lin c id f := by
    intro f
    have e1 : M.H (lin φ id f) = ∑ z, (φ z : ℂ) • M.H (dF z f) := by
      simp only [lin, id, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    have e2 : lin c id f = ∑ z, (φ z : ℂ) • (-(∑ x, (M.t x z : ℂ) • dF x f) + (M.w z : ℂ) • dF z f) := by
      simp only [lin, id, LinearMap.sum_apply, LinearMap.smul_apply, hc, smul_add, smul_neg, sum_add_distrib, sum_neg_distrib, smul_sum]
      push_cast
      simp only [add_smul, neg_smul, sum_add_distrib, sum_neg_distrib, sum_smul]
      congr 1
      · rw [sum_comm]
        congr 1
        exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by rw [smul_smul, mul_comm]
      · exact sum_congr rfl fun x _ => by rw [smul_smul, mul_comm]
    rw [e1, e2]
    simp only [M.free_comm h, smul_add (_ : ℂ) (dF _ _), sum_add_distrib]
    congr 1
    simp only [lin, id, LinearMap.sum_apply, LinearMap.smul_apply]
  have hv : M.H (vac : Fock Λ) = 0 := by rw [M.H_free h]; simp [cF_vac]
  have hcφ : ∀ x, c x = M.E 1 * φ x := by
    intro x
    have h2 := comm vac
    rw [hv, map_zero, zero_add, ← hpv, hpe] at h2
    have h3 := congrArg (co (Finsupp.single x 1)) h2
    rw [lin_vac_co, map_smul, h1, smul_eq_mul] at h3
    exact_mod_cast h3.symm
  intro f
  rw [comm f]
  congr 1
  simp only [lin, id, LinearMap.sum_apply, LinearMap.smul_apply, hcφ, smul_sum, smul_smul, Complex.ofReal_mul]

theorem maj_lin {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Λ → ℝ) (hφ : ∀ x, 0 < φ x) (d : Λ → ι) : Maj (lin φ d) (lin φ d) :=
  Maj.sum fun x _ => (maj_d (d x)).smul (by rw [Complex.norm_real, Real.norm_of_nonneg (hφ x).le])

theorem dom_vac {ι : Type*} [Fintype ι] [DecidableEq ι] : Dom 0 (vac : Fock ι) := fun m => by
  have h1 : co m (vac : Fock ι) = if m = 0 then 1 else 0 := by
    refine (MvPolynomial.coeff_C m (1 : ℂ)).trans ?_
    simp only [eq_comm]
  rw [h1]; split_ifs <;> simp

/-- `b^N |0⟩`. -/
noncomputable def cond (φ : Λ → ℝ) (N : ℕ) : Fock Λ := (lin φ id ^ N) vac

theorem cond_succ (φ : Λ → ℝ) (N : ℕ) : cond φ (N + 1) = lin φ id (cond φ N) := by rw [cond, pow_succ', Module.End.mul_apply]; rfl

theorem cond_mem (φ : Λ → ℝ) (N : ℕ) : cond φ N ∈ particles Λ N := by
  induction N with
  | zero => exact vac_mem
  | succ N ih => rw [cond_succ]; exact lin_mem φ ih

theorem cond_dom (φ : Λ → ℝ) (hφ : ∀ x, 0 < φ x) (N : ℕ) : Dom 0 (cond φ N) := by
  induction N with
  | zero => exact dom_vac
  | succ N ih => rw [cond_succ]; simpa using maj_lin φ hφ id _ _ ih

theorem cond_co [Nonempty Λ] (φ : Λ → ℝ) (hφ : ∀ x, 0 < φ x) (x : Λ) (N : ℕ) : co (Finsupp.single x N) (cond φ N) ≠ 0 := by
  have : 0 < (co (Finsupp.single x N) (cond φ N)).re := by
    induction N with
    | zero =>
      have h1 : co (Finsupp.single x 0) (cond φ 0) = 1 := by
        rw [Finsupp.single_zero]
        exact (MvPolynomial.coeff_C 0 (1 : ℂ)).trans (if_pos rfl)
      rw [h1]; simp
    | succ N ih =>
      rw [cond_succ, lin, LinearMap.sum_apply, map_sum, Complex.re_sum]
      refine sum_pos' (fun z _ => ?_) ⟨x, mem_univ x, ?_⟩
      · rw [LinearMap.smul_apply, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
        have h1 := maj_d (id z) _ _ (cond_dom φ hφ N) (Finsupp.single x (N + 1))
        exact mul_nonneg (hφ z).le ((norm_nonneg _).trans h1.2)
      · rw [LinearMap.smul_apply, map_smul, smul_eq_mul, Complex.re_ofReal_mul, Finsupp.single_add, id, co_d_add]
        exact mul_pos (hφ x) ih
  intro h
  rw [h] at this
  simp at this

theorem BH.free_ground [Nonempty Λ] (h : ∀ x, M.u x = 0) : ∃ φ : Λ → ℝ, (∀ x, 0 < φ x) ∧ ∀ N : ℕ, M.E N = N * M.E 1 ∧
    ∀ ψ ∈ particles Λ N, M.H ψ = (M.E N : ℂ) • ψ → ∃ r : ℂ, ψ = r • cond φ N := by
  obtain ⟨φ, hφ, hc⟩ := M.free_mode h
  refine ⟨φ, hφ, fun N => ?_⟩
  have hv : M.H (vac : Fock Λ) = 0 := by rw [M.H_free h]; simp [cF_vac]
  have hE : ∀ N : ℕ, M.H (cond φ N) = ((N * M.E 1 : ℝ) : ℂ) • cond φ N := by
    intro N
    induction N with
    | zero => rw [show cond φ 0 = vac from rfl, hv]; simp
    | succ N ih => rw [cond_succ, hc, ih, map_smul]; push_cast; module
  obtain ⟨x0⟩ := ‹Nonempty Λ›
  have h0 : cond φ N ≠ 0 := fun h1 => cond_co φ hφ x0 N (by rw [h1, map_zero])
  obtain ⟨χ, hχ, -, hχe, hpos⟩ := M.exists_pos_ground N
  have hab : ab χ = χ := ext_co fun m => by
    have h1 : co m χ = ((co m χ).re : ℂ) := Complex.ext (by simp) (by rw [(hpos m).1]; simp)
    rw [co_ab, h1, Complex.norm_real, Real.norm_of_nonneg (hpos m).2.1]
  have hin : ⟪cond φ N, χ⟫_ℂ ≠ 0 := by
    rw [← hab]
    refine inner_ne_zero_of_nonneg (cond_dom φ hφ N) (Finsupp.single x0 N) (cond_co φ hφ x0 N) fun h1 => ?_
    have h2 := (hpos (Finsupp.single x0 N)).2.2 (by simp [Finsupp.single_apply])
    rw [h1] at h2; simp at h2
  have hEN : M.E N = N * M.E 1 := by
    have h1 := (M.inv N).sym (cond φ N) χ
    rw [hE, hχe, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
    exact_mod_cast (mul_right_cancel₀ hin h1).symm
  exact ⟨hEN, fun ψ hψ hψe => M.ground_unique hψ (cond_mem φ N) h0 hψe (by rw [hE, hEN])⟩

theorem tens_lin1 (φ : Λ → ℝ) (f g : Fock Λ) : tens (lin φ id f) g = lin φ inl (tens f g) := by
  have h : tens (lin φ id f) g = ∑ z, (φ z : ℂ) • tens (dF z f) g := by
    simp only [tens, lin, id, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  rw [h]; simp only [tens_d1, lin, LinearMap.sum_apply, LinearMap.smul_apply]
theorem tens_lin2 (φ : Λ → ℝ) (f g : Fock Λ) : tens f (lin φ id g) = lin φ inr (tens f g) := by
  have h : tens f (lin φ id g) = ∑ z, (φ z : ℂ) • tens f (dF z g) := by
    simp only [tens, lin, id, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  rw [h]; simp only [tens_d2, lin, LinearMap.sum_apply, LinearMap.smul_apply]

/-- `b_1 b_2 = (P*_φ² + M*_φ²) / 2`. -/
theorem rot_lin (φ : Λ → ℝ) (F : Two Λ) : rot (lin φ inl (lin φ inr F))
    = ((1 / 2 : ℝ) : ℂ) • (lin φ inl (lin φ inl (rot F)) + lin φ inr (lin φ inr (rot F))) := by
  have e1 : ∀ F : Two Λ, rot (lin φ inl F) = (sq2 • (lin φ inl + (-Complex.I) • lin φ inr) : Module.End ℂ (Two Λ)) (rot F) := by
    intro F
    simp only [lin, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply, map_sum, map_smul, rot_d, rd, rt, Sum.elim_inl, Function.comp,
      smul_add, smul_sum, sum_add_distrib]
    congr 1 <;> exact sum_congr rfl fun x _ => by module
  have e2 : ∀ F : Two Λ, rot (lin φ inr F) = (sq2 • (lin φ inl + Complex.I • lin φ inr) : Module.End ℂ (Two Λ)) (rot F) := by
    intro F
    simp only [lin, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply, map_sum, map_smul, rot_d, rd, rt, Sum.elim_inr, Function.comp,
      smul_add, smul_sum, sum_add_distrib]
    congr 1 <;> exact sum_congr rfl fun x _ => by module
  have hcom : (lin φ inr * lin φ inl : Module.End ℂ (Two Λ)) = lin φ inl * lin φ inr := by
    simp only [lin, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm, (fock_ccr (ι := Λ ⊕ Λ)).dd (inr x) (inl y), mul_comm (φ x : ℂ)]
  rw [e1, e2, ← Module.End.mul_apply, mul_exp, hcom, nII]
  have h3 : ((1 / 2 : ℂ) • (lin φ inl * lin φ inl + Complex.I • (lin φ inl * lin φ inr) + -Complex.I • (lin φ inl * lin φ inr)
      + (1 : ℂ) • (lin φ inr * lin φ inr)) : Module.End ℂ (Two Λ)) = ((1 / 2 : ℝ) : ℂ) • (lin φ inl * lin φ inl + lin φ inr * lin φ inr) := by
    push_cast; module
  rw [h3]; rfl

theorem rot_cond_dom (φ : Λ → ℝ) (hφ : ∀ x, 0 < φ x) (N : ℕ) : Dom 0 (rot (tens (cond φ N) (cond φ N))) := by
  induction N with
  | zero =>
    rw [show cond φ 0 = vac from rfl, tens_vac, rot_vac]; exact dom_vac
  | succ N ih =>
    rw [cond_succ, tens_lin1, tens_lin2, rot_lin]
    have hm : Maj (((1 / 2 : ℝ) : ℂ) • (lin φ inl * lin φ inl + lin φ inr * lin φ inr) : Module.End ℂ (Two Λ))
        (((1 / 2 : ℝ) : ℂ) • (lin φ inl * lin φ inl + lin φ inr * lin φ inr)) :=
      maj_real (by norm_num) (((maj_lin φ hφ inl).mul (maj_lin φ hφ inl)).add ((maj_lin φ hφ inr).mul (maj_lin φ hφ inr)))
    simpa using hm _ _ ih

/-- The sign of `ψ ⊗ ψ` in the folded basis without repulsion. -/
theorem BH.free_nonneg [Nonempty Λ] (h : ∀ x, M.u x = 0) {N : ℕ} {ψ : Fock Λ} (hψ : ψ ∈ particles Λ N)
    (hE : M.H ψ = (M.E N : ℂ) • ψ) : ∃ r : ℂ, ‖r‖ = 1 ∧ ab (rot (tens ψ ψ)) = r • rot (tens ψ ψ) := by
  obtain ⟨φ, hφ, hg⟩ := M.free_ground h
  obtain ⟨s, rfl⟩ := (hg N).2 ψ hψ hE
  have hd := rot_cond_dom φ hφ N
  have e : rot (tens (s • cond φ N) (s • cond φ N)) = (s * s) • rot (tens (cond φ N) (cond φ N)) := by
    simp only [tens, map_smul, LinearMap.smul_apply, smul_smul]
  by_cases hs : s * s = 0
  · exact ⟨1, by simp, ext_co fun m => by rw [co_ab, map_smul, e, hs]; simp⟩
  refine ⟨(‖s * s‖ : ℂ) / (s * s), ?_, ext_co fun m => ?_⟩
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hs)]
  · have h1 : co m (rot (tens (cond φ N) (cond φ N))) = ((co m (rot (tens (cond φ N) (cond φ N)))).re : ℂ) :=
      Complex.ext (by simp) (by rw [(hd m).1]; simp)
    have h2 : 0 ≤ (co m (rot (tens (cond φ N) (cond φ N)))).re := (norm_nonneg _).trans (hd m).2
    rw [co_ab, map_smul, e, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hs, norm_mul, h1, Complex.norm_real,
      Real.norm_of_nonneg h2]
    push_cast; rfl

/-- The sign of `ψ ⊗ ψ` in the folded basis, for every `U ≥ 0`. -/
theorem BH.nonneg_any [Nonempty Λ] {N : ℕ} {ψ : Fock Λ} (hψ : ψ ∈ particles Λ N)
    (hE : M.H ψ = (M.E N : ℂ) • ψ) : ∃ r : ℂ, ‖r‖ = 1 ∧ ab (rot (tens ψ ψ)) = r • rot (tens ψ ψ) := by
  by_cases hu : ∃ x, 0 < M.u x
  · exact M.fold_nonneg hu hψ hE
  · push Not at hu
    exact M.free_nonneg (fun x => le_antisymm (hu x) (M.u_nonneg x)) hψ hE

end BoseHubbard
