/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.Model

/-!
# Folding two copies

Two copies of the system with the operators `a_1`, `a_2`, and the rotation `a_1 = (P + iM)/√2`, `a_2 = (P - iM)/√2` at every site. Proved here: the
three folding identities (`fold_hop`, `fold_cross`, `fold_int`), the Hamiltonian `H_1 + H_2` in the operators `P`, `M` (`fold_Ham`), and that the
rotation is an isometry of the Fock space of two copies (`rot_inner`) which carries `H_1 + H_2` into the folded form (`BH.rot_K`).
-/

namespace BoseHubbard
open Finset
open scoped ComplexConjugate InnerProductSpace

noncomputable def sq2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
theorem sq2_mul : sq2 * sq2 = 1 / 2 := by
  have : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [sq2, ← Complex.ofReal_mul, this]; push_cast; rfl
theorem conj_sq2 : conj sq2 = sq2 := Complex.conj_ofReal _

section Fold
variable {Λ A : Type*} [Ring A] [Algebra ℂ A]

/-- `(P + J M)/√2`.  With `P, M` annihilators: `a_1 = rt I`, `a_2 = rt (-I)`; with creators: `a_1^* = rt (-I)`, `a_2^* = rt I`. -/
noncomputable def rt (J : ℂ) (P M : Λ → A) (x : Λ) : A := sq2 • (P x + J • M x)

theorem mul_exp (J K : ℂ) (a b c d : A) : (sq2 • (a + J • b)) * (sq2 • (c + K • d))
    = (1 / 2 : ℂ) • (a * c + K • (a * d) + J • (b * c) + (J * K) • (b * d)) := by
  rw [smul_mul_smul_comm, sq2_mul]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
  module

theorem nII : -Complex.I * Complex.I = 1 := by simp
theorem InI : Complex.I * -Complex.I = 1 := by simp
theorem nInI : -Complex.I * -Complex.I = -1 := by simp

variable (P M P' M' : Λ → A)

/-- `a_{1x}^* a_{1y} + a_{2x}^* a_{2y} = P_x^* P_y + M_x^* M_y`. -/
theorem fold_hop (x y : Λ) : rt (-Complex.I) P' M' x * rt Complex.I P M y + rt Complex.I P' M' x * rt (-Complex.I) P M y
    = P' x * P y + M' x * M y := by
  simp only [rt, mul_exp, nII, InI]; module

/-- `a_{1x}^* a_{2y} + a_{2x}^* a_{1y} = P_x^* P_y - M_x^* M_y`. -/
theorem fold_cross (x y : Λ) : rt (-Complex.I) P' M' x * rt (-Complex.I) P M y + rt Complex.I P' M' x * rt Complex.I P M y
    = P' x * P y - M' x * M y := by
  simp only [rt, mul_exp, nInI, Complex.I_mul_I]; module

/-- `∑_i a_i^{*2} a_i^2 = ½(P^{*2}P² + M^{*2}M² + 4 P^*M^*MP) - ½(P^{*2}M² + M^{*2}P²)`. -/
theorem fold_int (x : Λ) (h : M x * P x = P x * M x) (h' : M' x * P' x = P' x * M' x) :
    rt (-Complex.I) P' M' x * rt (-Complex.I) P' M' x * rt Complex.I P M x * rt Complex.I P M x
      + rt Complex.I P' M' x * rt Complex.I P' M' x * rt (-Complex.I) P M x * rt (-Complex.I) P M x
    = (1 / 2 : ℂ) • (P' x * P' x * P x * P x + M' x * M' x * M x * M x + (4 : ℂ) • (P' x * M' x * M x * P x))
      - (1 / 2 : ℂ) • (P' x * P' x * M x * M x + M' x * M' x * P x * P x) := by
  have e : ∀ a b c d : A, a * b * c * d = (a * b) * (c * d) := fun a b c d => mul_assoc _ _ _
  simp only [e]
  simp only [rt, mul_exp, nInI, Complex.I_mul_I, h, h']
  generalize P' x * P' x = X'
  generalize P x * P x = X
  generalize P' x * M' x = Y'
  generalize P x * M x = Y
  generalize M' x * M' x = Z'
  generalize M x * M x = Z
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
  match_scalars <;> (try ring_nf) <;> (try simp only [Complex.I_sq]) <;> (try ring_nf)

variable [Fintype Λ] (t : Λ → Λ → ℝ) (u w : Λ → ℝ)

/-- The off-diagonal part of `-K_φ` in the rotated basis, with the phase `z = e^{iφ}` on `P^*P` and `e^{-iφ}` on `M^*M`. -/
noncomputable def FB (z : Λ → Λ → ℂ) : A :=
  ∑ x, ∑ y, (t x y : ℂ) • (z x y • (P' x * P y) + conj (z x y) • (M' x * M y))
    + ∑ x, ((u x / 4 : ℝ) : ℂ) • (P' x * P' x * M x * M x + M' x * M' x * P x * P x)

/-- The diagonal part of `K_φ` in the rotated basis. -/
noncomputable def FD : A :=
  ∑ x, ((u x / 4 : ℝ) : ℂ) • (P' x * P' x * P x * P x + M' x * M' x * M x * M x + (4 : ℂ) • (P' x * M' x * M x * P x))
    + ∑ x, (w x : ℂ) • (P' x * P x + M' x * M x)

/-- **Folding**: the Hamiltonian of two copies in the rotated operators. -/
theorem fold_Ham (h : ∀ x, M x * P x = P x * M x) (h' : ∀ x, M' x * P' x = P' x * M' x) :
    Ham t u w (rt Complex.I P M) (rt (-Complex.I) P' M') + Ham t u w (rt (-Complex.I) P M) (rt Complex.I P' M')
      = FD P M P' M' u w - FB P M P' M' t u fun _ _ => 1 := by
  have h1 : Ham t u w (rt Complex.I P M) (rt (-Complex.I) P' M') + Ham t u w (rt (-Complex.I) P M) (rt Complex.I P' M')
      = -(∑ x, ∑ y, (t x y : ℂ) • (P' x * P y + M' x * M y))
        + ∑ x, ((u x / 2 : ℝ) : ℂ) • ((1 / 2 : ℂ) • (P' x * P' x * P x * P x + M' x * M' x * M x * M x
          + (4 : ℂ) • (P' x * M' x * M x * P x)) - (1 / 2 : ℂ) • (P' x * P' x * M x * M x + M' x * M' x * P x * P x))
        + ∑ x, (w x : ℂ) • (P' x * P x + M' x * M x) := by
    have e1 := fun x y => (fold_hop P M P' M' x y).symm
    have e3 := fun x => (fold_int P M P' M' x (h x) (h' x)).symm
    simp only [e3, e1]
    simp only [Ham, smul_add, sum_add_distrib]
    abel
  rw [h1, FD, FB]
  simp only [map_one, one_smul]
  have h2 : ∀ x, ((u x / 2 : ℝ) : ℂ) • ((1 / 2 : ℂ) • (P' x * P' x * P x * P x + M' x * M' x * M x * M x
          + (4 : ℂ) • (P' x * M' x * M x * P x)) - (1 / 2 : ℂ) • (P' x * P' x * M x * M x + M' x * M' x * P x * P x))
      = ((u x / 4 : ℝ) : ℂ) • (P' x * P' x * P x * P x + M' x * M' x * M x * M x + (4 : ℂ) • (P' x * M' x * M x * P x))
        - ((u x / 4 : ℝ) : ℂ) • (P' x * P' x * M x * M x + M' x * M' x * P x * P x) := by
    intro x; push_cast; module
  simp only [h2, sum_sub_distrib]
  abel
end Fold

/-! ### Maps that intertwine the modes -/
section Int
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The vacuum. -/
noncomputable def vac : Fock ι := (MvPolynomial.C 1 : MvPolynomial ι ℂ)

omit [Fintype ι] in
theorem cF_vac (i : ι) : cF i (vac : Fock ι) = 0 := MvPolynomial.pderiv_C (i := i) (a := (1 : ℂ))

theorem inner_vac : ⟪(vac : Fock ι), vac⟫_ℂ = 1 := by
  have h : ∀ m, co m (vac : Fock ι) = if m = 0 then 1 else 0 := fun m => by
    refine (MvPolynomial.coeff_C m (1 : ℂ)).trans ?_
    simp only [eq_comm]
  rw [inner_eq _ _ (s := {0}) fun m hm => by rw [h, if_neg (by simpa using hm)]]
  simp [h, wt]

omit [Fintype ι] in
/-- Every state is made from the vacuum by creation operators. -/
theorem fock_induction {p : Fock ι → Prop} (h0 : p vac) (hs : ∀ (r : ℂ) f, p f → p (r • f)) (ha : ∀ f g, p f → p g → p (f + g))
    (hd : ∀ i f, p f → p (dF i f)) (f : Fock ι) : p f := by
  refine MvPolynomial.induction_on (motive := fun q => p q) (show MvPolynomial ι ℂ from f) (fun a => ?_) (fun q r hq hr => ha q r hq hr)
    fun q i hq => ?_
  · have : (MvPolynomial.C a : MvPolynomial ι ℂ) = a • (MvPolynomial.C 1 : MvPolynomial ι ℂ) := by
      rw [MvPolynomial.smul_eq_C_mul, ← MvPolynomial.C_mul, mul_one]
    show p (MvPolynomial.C a : MvPolynomial ι ℂ)
    rw [this]; exact hs a vac h0
  · have := hd i q hq
    have e : (q * MvPolynomial.X i : MvPolynomial ι ℂ) = MvPolynomial.X i * q := mul_comm _ _
    show p (q * MvPolynomial.X i : MvPolynomial ι ℂ)
    rw [e]; exact this

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem int_c {T : Fock ι →ₗ[ℂ] Fock κ} {c' d' : ι → Module.End ℂ (Fock κ)} (hd : ∀ i f, T (dF i f) = d' i (T f))
    (h0 : ∀ i, c' i (T vac) = 0) (ccr : ∀ i j, c' i * d' j = d' j * c' i + if i = j then 1 else 0) (i : ι) (f : Fock ι) :
    T (cF i f) = c' i (T f) := by
  induction f using fock_induction with
  | h0 => rw [cF_vac, map_zero, h0]
  | hs r f hf => rw [map_smul, map_smul, map_smul, map_smul, hf]
  | ha f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | hd j f hf =>
    have e1 : cF i (dF j f) = dF j (cF i f) + (if i = j then 1 else 0 : Module.End ℂ (Fock ι)) f := by
      rw [← Module.End.mul_apply, fock_ccr.cd]; rfl
    have e2 : c' i (d' j (T f)) = d' j (c' i (T f)) + (if i = j then 1 else 0 : Module.End ℂ (Fock κ)) (T f) := by
      rw [← Module.End.mul_apply, ccr]; rfl
    rw [e1, map_add, hd, hf, hd, e2]
    split_ifs <;> simp

omit [Fintype ι] in
theorem iso2 [Fintype ι] {T T' : Fock ι →ₗ[ℂ] Fock κ} {c' d' : ι → Module.End ℂ (Fock κ)} (hd : ∀ i f, T (dF i f) = d' i (T f))
    (hd' : ∀ i f, T' (dF i f) = d' i (T' f)) (hc' : ∀ i f, T' (cF i f) = c' i (T' f))
    (adj : ∀ i x y, ⟪d' i x, y⟫_ℂ = ⟪x, c' i y⟫_ℂ) (h0 : ∀ i, c' i (T vac) = 0) (f g : Fock ι) :
    ⟪T f, T' g⟫_ℂ = ⟪T vac, T' vac⟫_ℂ * ⟪f, g⟫_ℂ := by
  have adj' : ∀ i x y, ⟪c' i x, y⟫_ℂ = ⟪x, d' i y⟫_ℂ := fun i x y => by rw [← inner_conj_symm, ← adj, inner_conj_symm]
  induction f using fock_induction generalizing g with
  | h0 =>
    induction g using fock_induction with
    | h0 => rw [inner_vac, mul_one]
    | hs r f hf => rw [map_smul, inner_smul_right, inner_smul_right, hf]; ring
    | ha f g hf hg => rw [map_add, inner_add_right, inner_add_right, hf, hg]; ring
    | hd j f _ => rw [hd', ← adj', h0, inner_zero_left, ← adj_c, cF_vac, inner_zero_left, mul_zero]
  | hs r f hf => rw [map_smul, inner_smul_left, inner_smul_left, hf]; ring
  | ha f g hf hg => rw [map_add, inner_add_left, inner_add_left, hf, hg]; ring
  | hd j f hf => rw [hd, adj, ← hc', hf, adj_d]
end Int

section Two
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
open Sum

/-- The Fock space of two copies. -/
abbrev Two (Λ : Type*) := Fock (Λ ⊕ Λ)

/-- The images of `a_1^*, a_2^*` and `a_1, a_2` under the rotation. -/
noncomputable def rd : Λ ⊕ Λ → Module.End ℂ (Two Λ) :=
  Sum.elim (rt (-Complex.I) (dF ∘ inl) (dF ∘ inr)) (rt Complex.I (dF ∘ inl) (dF ∘ inr))
noncomputable def rc : Λ ⊕ Λ → Module.End ℂ (Two Λ) :=
  Sum.elim (rt Complex.I (cF ∘ inl) (cF ∘ inr)) (rt (-Complex.I) (cF ∘ inl) (cF ∘ inr))

/-- The algebra map `x_1 ↦ (x_P - i x_M)/√2`, `x_2 ↦ (x_P + i x_M)/√2`. -/
noncomputable def rotH : MvPolynomial (Λ ⊕ Λ) ℂ →ₐ[ℂ] MvPolynomial (Λ ⊕ Λ) ℂ := MvPolynomial.aeval (Sum.elim
    (fun x => MvPolynomial.C sq2 * (MvPolynomial.X (inl x) + MvPolynomial.C (-Complex.I) * MvPolynomial.X (inr x)))
    (fun x => MvPolynomial.C sq2 * (MvPolynomial.X (inl x) + MvPolynomial.C Complex.I * MvPolynomial.X (inr x))))

/-- The rotation: the state with the operators `a_1, a_2` written in the occupation basis of `P` (left) and `M` (right). -/
noncomputable def rot : Two Λ →ₗ[ℂ] Two Λ := (rotH (Λ := Λ)).toLinearMap

omit [Fintype Λ] [DecidableEq Λ] in
theorem rt_dF (J : ℂ) (x : Λ) (F : MvPolynomial (Λ ⊕ Λ) ℂ) : (rt J (dF ∘ inl) (dF ∘ inr) x : Module.End ℂ (Two Λ)) F
    = (MvPolynomial.C sq2 * (MvPolynomial.X (inl x) + MvPolynomial.C J * MvPolynomial.X (inr x)) * F : MvPolynomial (Λ ⊕ Λ) ℂ) := by
  show (sq2 • (MvPolynomial.X (inl x) * F + J • (MvPolynomial.X (inr x) * F)) : MvPolynomial (Λ ⊕ Λ) ℂ) = _
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]; ring

omit [Fintype Λ] [DecidableEq Λ] in
theorem rot_d (i : Λ ⊕ Λ) (f : Two Λ) : rot (dF i f) = rd i (rot f) := by
  have h : rot (dF i f) = (rotH (MvPolynomial.X i) * (show MvPolynomial (Λ ⊕ Λ) ℂ from rot f) : MvPolynomial (Λ ⊕ Λ) ℂ) :=
    map_mul rotH _ _
  rw [h, rotH, MvPolynomial.aeval_X]
  cases i with
  | inl x => exact (rt_dF (-Complex.I) x _).symm
  | inr x => exact (rt_dF Complex.I x _).symm

theorem rcd (i j : Λ ⊕ Λ) : (rc i * rd j : Module.End ℂ (Two Λ)) = rd j * rc i + if i = j then 1 else 0 := by
  have h := (fock_ccr (ι := Λ ⊕ Λ)).cd
  rcases i with x | x <;> rcases j with y | y <;>
    simp only [rc, rd, rt, Sum.elim_inl, Sum.elim_inr, mul_exp, Function.comp, h, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      if_false, add_zero, nII, InI, nInI, Complex.I_mul_I] <;>
    by_cases hxy : x = y <;> simp only [hxy, if_true, if_false, eq_self_iff_true] <;> module

theorem radj (i : Λ ⊕ Λ) (f g : Two Λ) : ⟪rd i f, g⟫_ℂ = ⟪f, rc i g⟫_ℂ := by
  rcases i with x | x <;>
    simp only [rc, rd, rt, Sum.elim_inl, Sum.elim_inr, Function.comp, LinearMap.smul_apply, LinearMap.add_apply,
      inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, adj_d, conj_sq2, map_neg, Complex.conj_I, neg_neg]

omit [Fintype Λ] [DecidableEq Λ] in
theorem rot_vac : rot (vac : Two Λ) = vac :=
  (congrArg rotH MvPolynomial.C_1).trans ((map_one rotH).trans MvPolynomial.C_1.symm)

omit [Fintype Λ] in
theorem rc_vac (i : Λ ⊕ Λ) : rc i (vac : Two Λ) = 0 := by
  rcases i with x | x <;>
    simp only [rc, rt, Sum.elim_inl, Sum.elim_inr, Function.comp, LinearMap.smul_apply, LinearMap.add_apply, cF_vac] <;> simp

theorem rot_c (i : Λ ⊕ Λ) (f : Two Λ) : rot (cF i f) = rc i (rot f) :=
  int_c rot_d (fun i => by rw [rot_vac, rc_vac]) rcd i f

/-- The rotation is an isometry. -/
theorem rot_inner (f g : Two Λ) : ⟪rot f, rot g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [iso2 rot_d rot_d rot_c radj (fun i => by rw [rot_vac, rc_vac]), rot_vac, inner_vac, one_mul]

omit [Fintype Λ] in
theorem rot_surj (g : Two Λ) : ∃ f, rot f = g := by
  induction g using fock_induction with
  | h0 => exact ⟨vac, rot_vac⟩
  | hs r f hf => obtain ⟨F, rfl⟩ := hf; exact ⟨r • F, map_smul _ _ _⟩
  | ha f g hf hg => obtain ⟨F, rfl⟩ := hf; obtain ⟨G, rfl⟩ := hg; exact ⟨F + G, map_add _ _ _⟩
  | hd i f hf =>
    obtain ⟨F, rfl⟩ := hf
    have hs : (2 : ℂ) * (sq2 * sq2) = 1 := by rw [sq2_mul]; norm_num
    rcases i with x | x
    · refine ⟨sq2 • (dF (inl x) F + dF (inr x) F), ?_⟩
      rw [map_smul, map_add, rot_d, rot_d]
      simp only [rd, rt, Sum.elim_inl, Sum.elim_inr, Function.comp, LinearMap.smul_apply, LinearMap.add_apply]
      match_scalars <;> first | ring1 | linear_combination hs
    · refine ⟨(sq2 * Complex.I) • (dF (inl x) F - dF (inr x) F), ?_⟩
      rw [map_smul, map_sub, rot_d, rot_d]
      simp only [rd, rt, Sum.elim_inl, Sum.elim_inr, Function.comp, LinearMap.smul_apply, LinearMap.add_apply]
      match_scalars <;> first | ring1 | linear_combination hs - 2 * sq2 ^ 2 * Complex.I_mul_I

variable (M : BH Λ)

/-- `K_0 = H_1 + H_2` on two copies. -/
noncomputable def BH.H1 : Module.End ℂ (Two Λ) := Ham M.t M.u M.w (cF ∘ inl) (dF ∘ inl)
noncomputable def BH.H2 : Module.End ℂ (Two Λ) := Ham M.t M.u M.w (cF ∘ inr) (dF ∘ inr)
noncomputable def BH.K : Module.End ℂ (Two Λ) := M.H1 + M.H2

/-- `K_φ` in the rotated basis: `z = e^{iφ}` multiplies `P_x^* P_y`, its conjugate multiplies `M_x^* M_y`. -/
noncomputable def BH.Kz (z : Λ → Λ → ℂ) : Module.End ℂ (Two Λ) :=
  FD (cF ∘ inl) (cF ∘ inr) (dF ∘ inl) (dF ∘ inr) M.u M.w - FB (cF ∘ inl) (cF ∘ inr) (dF ∘ inl) (dF ∘ inr) M.t M.u z

/-- The rotation turns `H_1 + H_2` into the folded Hamiltonian. -/
theorem BH.rot_K (f : Two Λ) : rot (M.K f) = M.Kz (fun _ _ => 1) (rot f) := by
  rw [BH.Kz, ← fold_Ham (cF ∘ inl) (cF ∘ inr) (dF ∘ inl) (dF ∘ inr) M.t M.u M.w (fun x => (fock_ccr (ι := Λ ⊕ Λ)).cc _ _) (fun x => (fock_ccr (ι := Λ ⊕ Λ)).dd _ _),
    BH.K, LinearMap.add_apply, map_add, LinearMap.add_apply]
  congr 1
  · exact Ham_int rot (fun x f => rot_c (inl x) f) (fun x f => rot_d (inl x) f) f
  · exact Ham_int rot (fun x f => rot_c (inr x) f) (fun x f => rot_d (inr x) f) f
end Two

end BoseHubbard
