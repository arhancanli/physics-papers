/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.Folding

/-!
# Product states of two copies

The product `f ⊗ g` of a state of copy 1 and a state of copy 2, its inner products, and the action of the operators on it. Then: on the states with
`a` particles in copy 1 and `b` particles in copy 2 one has `H_1 + H_2 ≥ E_a + E_b` (`BH.two_bound`).
-/

namespace BoseHubbard
open Finset Sum
open scoped ComplexConjugate InnerProductSpace

variable {Λ : Type*}

/-- `f ⊗ g` on polynomials. -/
noncomputable def tensP : MvPolynomial Λ ℂ →ₗ[ℂ] MvPolynomial Λ ℂ →ₗ[ℂ] MvPolynomial (Λ ⊕ Λ) ℂ :=
  (LinearMap.mul ℂ (MvPolynomial (Λ ⊕ Λ) ℂ)).compl₁₂ (MvPolynomial.rename inl).toLinearMap (MvPolynomial.rename inr).toLinearMap

/-- `f ⊗ g`, as a bilinear map. -/
noncomputable def tensB : Fock Λ →ₗ[ℂ] Fock Λ →ₗ[ℂ] Two Λ := tensP

/-- `f ⊗ g`: copy 1 in the state `f`, copy 2 in the state `g`. -/
noncomputable def tens (f g : Fock Λ) : Two Λ := tensB f g

theorem tens_d1 (x : Λ) (f g : Fock Λ) : tens (dF x f) g = dF (inl x) (tens f g) := by
  show (MvPolynomial.rename inl (MvPolynomial.X x * (show MvPolynomial Λ ℂ from f)) * _ : MvPolynomial (Λ ⊕ Λ) ℂ) = _
  rw [map_mul, MvPolynomial.rename_X, mul_assoc]; rfl
theorem tens_d2 (x : Λ) (f g : Fock Λ) : tens f (dF x g) = dF (inr x) (tens f g) := by
  show (_ * MvPolynomial.rename inr (MvPolynomial.X x * (show MvPolynomial Λ ℂ from g)) : MvPolynomial (Λ ⊕ Λ) ℂ) = _
  rw [map_mul, MvPolynomial.rename_X, mul_left_comm]; rfl

theorem tens_vac : tens (vac : Fock Λ) vac = vac := by
  show (MvPolynomial.rename inl (MvPolynomial.C 1) * MvPolynomial.rename inr (MvPolynomial.C 1) : MvPolynomial (Λ ⊕ Λ) ℂ)
    = MvPolynomial.C 1
  rw [MvPolynomial.rename_C, MvPolynomial.rename_C, ← MvPolynomial.C_mul, mul_one]

variable [DecidableEq Λ]

theorem c1_vac (x : Λ) (g : Fock Λ) : cF (inl x) (tens vac g) = 0 := by
  induction g using fock_induction with
  | h0 => rw [tens_vac, cF_vac]
  | hs r f hf => rw [tens, map_smul, map_smul, ← tens, hf, smul_zero]
  | ha f g hf hg => rw [tens, map_add, map_add, ← tens, ← tens, hf, hg, add_zero]
  | hd y f hf =>
    rw [tens_d2, ← Module.End.mul_apply, fock_ccr.cd, if_neg (by simp), add_zero, Module.End.mul_apply, hf, map_zero]
theorem c2_vac (x : Λ) (g : Fock Λ) : cF (inr x) (tens g vac) = 0 := by
  induction g using fock_induction with
  | h0 => rw [tens_vac, cF_vac]
  | hs r f hf => rw [tens, map_smul, LinearMap.smul_apply, map_smul, ← tens, hf, smul_zero]
  | ha f g hf hg => rw [tens, map_add, LinearMap.add_apply, map_add, ← tens, ← tens, hf, hg, add_zero]
  | hd y f hf =>
    rw [tens_d1, ← Module.End.mul_apply, fock_ccr.cd, if_neg (by simp), add_zero, Module.End.mul_apply, hf, map_zero]

theorem tens_c1 (x : Λ) (f g : Fock Λ) : tens (cF x f) g = cF (inl x) (tens f g) :=
  int_c (T := tensB.flip g) (c' := cF ∘ inl) (d' := dF ∘ inl) (fun i f => tens_d1 i f g) (fun i => c1_vac i g)
    (fun i j => by simp only [Function.comp, fock_ccr.cd, Sum.inl.injEq]) x f
theorem tens_c2 (x : Λ) (f g : Fock Λ) : tens f (cF x g) = cF (inr x) (tens f g) :=
  int_c (T := tensB f) (c' := cF ∘ inr) (d' := dF ∘ inr) (fun i g => tens_d2 i f g) (fun i => c2_vac i f)
    (fun i j => by simp only [Function.comp, fock_ccr.cd, Sum.inr.injEq]) x g

variable [Fintype Λ]

theorem tens_inner (f g f' g' : Fock Λ) : ⟪tens f g, tens f' g'⟫_ℂ = ⟪f, f'⟫_ℂ * ⟪g, g'⟫_ℂ := by
  have h1 := iso2 (T := tensB.flip g) (T' := tensB.flip g') (c' := cF ∘ inl) (d' := dF ∘ inl) (fun i f => tens_d1 i f g)
    (fun i f => tens_d1 i f g') (fun i f => tens_c1 i f g') (fun i => adj_d _) (fun i => c1_vac i g) f f'
  have h2 := iso2 (T := tensB (Λ := Λ) vac) (T' := tensB vac) (c' := cF ∘ inr) (d' := dF ∘ inr) (fun i g => tens_d2 i vac g)
    (fun i f => tens_d2 i vac f) (fun i f => tens_c2 i vac f) (fun i => adj_d _) (fun i => c2_vac i vac) g g'
  have h3 : ⟪tensB (Λ := Λ) vac vac, tensB vac vac⟫_ℂ = 1 := by
    show ⟪tens (Λ := Λ) vac vac, tens vac vac⟫_ℂ = 1
    rw [tens_vac, inner_vac]
  have h4 : ⟪tens f g, tens f' g'⟫_ℂ = ⟪tens vac g, tens vac g'⟫_ℂ * ⟪f, f'⟫_ℂ := h1
  have h5 : ⟪tens vac g, tens vac g'⟫_ℂ = ⟪tensB (Λ := Λ) vac vac, tensB vac vac⟫_ℂ * ⟪g, g'⟫_ℂ := h2
  rw [h4, h5, h3]; ring

/-! ### Charges on two copies -/

/-- Particle numbers of the two halves. -/
def nL (m : Λ ⊕ Λ →₀ ℕ) : ℕ := ∑ x, m (inl x)
def nR (m : Λ ⊕ Λ →₀ ℕ) : ℕ := ∑ x, m (inr x)

omit [DecidableEq Λ] in
theorem ch_elim {R : Type*} [CommRing R] (a b : R) (m : Λ ⊕ Λ →₀ ℕ) :
    ch (Sum.elim (fun _ => a) (fun _ => b)) m = (nL m : R) * a + (nR m : R) * b := by
  show ∑ i, (m i : R) * _ = _
  rw [Fintype.sum_sum_type]; simp [nL, nR, sum_mul]

theorem mem_iff_Num {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤ} {j : ℤ} {f : Fock ι} :
    f ∈ sec {m | ch s m = j} ↔ Num s f = (j : ℂ) • f := by
  constructor
  · intro h
    refine ext_co fun m => ?_
    rw [co_Num, map_smul, smul_eq_mul]
    by_cases hm : ch s m = j
    · rw [hm]
    · rw [h m hm]; simp
  · intro h m hm
    have := congrArg (co m) h
    rw [co_Num, map_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul] at this
    exact (mul_eq_zero.mp this).resolve_left fun h0 => hm (by exact_mod_cast sub_eq_zero.mp h0)

theorem Num_tens (a b : ℤ) (f g : Fock Λ) : Num (Sum.elim (fun _ => a) (fun _ => b)) (tens f g)
    = (a : ℂ) • tens (Num (fun _ => 1) f) g + (b : ℂ) • tens f (Num (fun _ => 1) g) := by
  have e1 : ∀ x, tensB.flip g (dF x (cF x f)) = dF (inl x) (cF (inl x) (tens f g)) := fun x => by
    rw [← tens_c1, ← tens_d1]; rfl
  have e2 : ∀ x, tensB f (dF x (cF x g)) = dF (inr x) (cF (inr x) (tens f g)) := fun x => by
    rw [← tens_c2, ← tens_d2]; rfl
  have h1 : tens (Num (fun _ => 1) f) g = ∑ x, dF (inl x) (cF (inl x) (tens f g)) := by
    show tensB.flip g _ = _
    simp only [Num, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul, Module.End.mul_apply, e1, Int.cast_one, one_smul]
  have h2 : tens f (Num (fun _ => 1) g) = ∑ x, dF (inr x) (cF (inr x) (tens f g)) := by
    show tensB f _ = _
    simp only [Num, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul, Module.End.mul_apply, e2, Int.cast_one, one_smul]
  rw [h1, h2, Num, LinearMap.sum_apply, Fintype.sum_sum_type, smul_sum, smul_sum]; rfl

/-- `a` particles in the first copy, `b` in the second. -/
def bi (a b : ℕ) : Set (Λ ⊕ Λ →₀ ℕ) := {m | nL m = a ∧ nR m = b}

theorem tens_mem {a b : ℕ} {f g : Fock Λ} (hf : f ∈ particles Λ a) (hg : g ∈ particles Λ b) : tens f g ∈ sec (bi a b) := by
  rw [particles_eq] at hf hg
  have h1 := mem_iff_Num.mp hf
  have h2 := mem_iff_Num.mp hg
  have h3 : tens f g ∈ sec {m | ch (Sum.elim (fun _ => (1 : ℤ)) (fun _ => 0)) m = a} := by
    rw [mem_iff_Num, Num_tens, h1]; simp [tens]
  have h4 : tens f g ∈ sec {m | ch (Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1)) m = b} := by
    rw [mem_iff_Num, Num_tens, h2]; simp [tens]
  intro m hm
  by_cases h5 : nL m = a
  · refine h4 m fun h6 => hm ⟨h5, ?_⟩
    rw [Set.mem_setOf_eq, ch_elim] at h6; simpa using h6
  · refine h3 m fun h6 => h5 ?_
    rw [Set.mem_setOf_eq, ch_elim] at h6; simpa using h6

variable (M : BH Λ)
theorem BH.H1_tens (f g : Fock Λ) : M.H1 (tens f g) = tens (M.H f) g :=
  (Ham_int (tensB.flip g) (c' := cF ∘ inl) (d' := dF ∘ inl) (fun x f => tens_c1 x f g) (fun x f => tens_d1 x f g) f).symm
theorem BH.H2_tens (f g : Fock Λ) : M.H2 (tens f g) = tens f (M.H g) :=
  (Ham_int (tensB f) (c' := cF ∘ inr) (d' := dF ∘ inr) (fun x g => tens_c2 x f g) (fun x g => tens_d2 x f g) g).symm
theorem BH.K_tens (f g : Fock Λ) : M.K (tens f g) = tens (M.H f) g + tens f (M.H g) := by
  rw [BH.K, LinearMap.add_apply, M.H1_tens, M.H2_tens]

/-! ### Slices -/

/-- The state of one copy with amplitudes `f_{J α}`. -/
noncomputable def slice {ι κ : Type*} [DecidableEq ι] (J : (ι →₀ ℕ) → (κ →₀ ℕ)) (l : (κ →₀ ℕ) → (ι →₀ ℕ))
    (f : Fock κ) : Fock ι := ∑ a ∈ (sup f).image l, co (J a) f • mon a

omit [DecidableEq Λ] [Fintype Λ] in
theorem co_slice {ι κ : Type*} [DecidableEq ι] {J : (ι →₀ ℕ) → (κ →₀ ℕ)} {l : (κ →₀ ℕ) → (ι →₀ ℕ)} (hl : ∀ a, l (J a) = a)
    (f : Fock κ) (a : ι →₀ ℕ) : co a (slice J l f) = co (J a) f := by
  rw [slice, map_sum]
  simp only [map_smul, co_mon, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq']
  split_ifs with h
  · rfl
  · by_contra h1
    exact h (mem_image.mpr ⟨J a, by_contra fun h2 => h1 (notMem_sup.mp h2).symm, hl a⟩)

/-- One copy has energy at least `E a` when it has `a` particles. -/
theorem BH.copy_bound [Nonempty Λ] (j : Λ → Λ ⊕ Λ) (J : (Λ →₀ ℕ) → (Λ →₀ ℕ) → (Λ ⊕ Λ →₀ ℕ)) (l r : (Λ ⊕ Λ →₀ ℕ) → (Λ →₀ ℕ))
    (hl : ∀ b a, l (J b a) = a) (hJ : ∀ m, J (r m) (l m) = m) (h1 : ∀ b a x, (J b a) (j x) = a x)
    (h2 : ∀ b a x, J b a - Finsupp.single (j x) 1 = J b (a - Finsupp.single x 1))
    (h3 : ∀ b a x, J b a + Finsupp.single (j x) 1 = J b (a + Finsupp.single x 1))
    {S : Set (Λ ⊕ Λ →₀ ℕ)} {n : ℕ} (hS : ∀ b a, J b a ∈ S → ∑ x, a x = n)
    (hI : Inv (Ham M.t M.u M.w (cF ∘ j) (dF ∘ j)) (sec S)) (f : Two Λ) (hf : f ∈ sec S) :
    M.E n * ‖f‖ ^ 2 ≤ en (Ham M.t M.u M.w (cF ∘ j) (dF ∘ j)) f := by
  by_cases hf0 : f = 0
  · subst hf0; simp [en]
  obtain ⟨⟨⟨g, hg, hg0, hge⟩, -⟩, hb⟩ := hI.low_spec ⟨f, hf, hf0⟩
  refine le_trans ?_ (hb f hf)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  obtain ⟨m, hm⟩ : ∃ m, co m g ≠ 0 := by
    by_contra h; push_neg at h; exact hg0 (ext_co fun m => by rw [h m, map_zero])
  let T : Two Λ →ₗ[ℂ] Fock Λ :=
    { toFun := slice (J (r m)) l
      map_add' := fun f g => ext_co fun a => by simp only [map_add, co_slice (hl (r m))]
      map_smul' := fun c f => ext_co fun a => by simp only [map_smul, co_slice (hl (r m)), RingHom.id_apply] }
  have hT : ∀ f a, co a (T f) = co (J (r m) a) f := co_slice (hl (r m))
  refine (M.E_least n).2 ⟨T g, fun a ha => ?_, fun h => hm ?_, ?_⟩
  · rw [hT]; exact hg _ fun h => ha (hS _ _ h)
  · rw [← hJ m, ← hT, h, map_zero]
  · rw [← map_smul, ← hge]
    refine (Ham_int T (c' := cF) (d' := dF) (fun x f => ext_co fun a => ?_) (fun x f => ext_co fun a => ?_) g).symm
    · rw [hT, co_c, Function.comp, co_c, hT, h1, h3]
    · rw [hT, co_d, Function.comp, co_d, hT, h1, h2]

theorem bi_fin (a b : ℕ) : (bi a b : Set (Λ ⊕ Λ →₀ ℕ)).Finite :=
  (finite_total (a + b)).subset fun m hm => by
    rw [Set.mem_setOf_eq, Fintype.sum_sum_type]; exact congrArg₂ (· + ·) hm.1 hm.2

theorem sec_bi (a b : ℕ) : sec (bi a b : Set (Λ ⊕ Λ →₀ ℕ))
    = sec {m | ch (Sum.elim (fun _ => (1 : ℤ)) (fun _ => 0)) m = a} ⊓ sec {m | ch (Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1)) m = b} := by
  ext f; rw [Submodule.mem_inf]
  constructor
  · intro h
    refine ⟨fun m hm => h m fun h1 => hm ?_, fun m hm => h m fun h1 => hm ?_⟩
    · rw [Set.mem_setOf_eq, ch_elim, h1.1]; simp
    · rw [Set.mem_setOf_eq, ch_elim, h1.2]; simp
  · rintro ⟨h1, h2⟩ m hm
    by_cases h5 : nL m = a
    · refine h2 m fun h6 => hm ⟨h5, ?_⟩
      rw [Set.mem_setOf_eq, ch_elim] at h6; simpa using h6
    · refine h1 m fun h6 => h5 ?_
      rw [Set.mem_setOf_eq, ch_elim] at h6; simpa using h6

theorem BH.H1_sh (a b : ℤ) : Sh (ch (Sum.elim (fun _ : Λ => a) (fun _ : Λ => b))) 0 M.H1 :=
  Ham_sh (g := a) (fun x => (sh_c (inl x)).congr (by rw [ch_single]; rfl)) fun x => (sh_d (inl x)).congr (by rw [ch_single]; rfl)
theorem BH.H2_sh (a b : ℤ) : Sh (ch (Sum.elim (fun _ : Λ => a) (fun _ : Λ => b))) 0 M.H2 :=
  Ham_sh (g := b) (fun x => (sh_c (inr x)).congr (by rw [ch_single]; rfl)) fun x => (sh_d (inr x)).congr (by rw [ch_single]; rfl)
theorem BH.K_sh (a b : ℤ) : Sh (ch (Sum.elim (fun _ : Λ => a) (fun _ : Λ => b))) 0 M.K := (M.H1_sh a b).add (M.H2_sh a b)
theorem BH.K_sym (f g : Two Λ) : ⟪M.K f, g⟫_ℂ = ⟪f, M.K g⟫_ℂ := by
  simp only [BH.K, BH.H1, BH.H2, LinearMap.add_apply, inner_add_left, inner_add_right]
  exact congrArg₂ (· + ·) (Ham_sym M.t_symm (fun x => adj_d _) (fun x => adj_c _) f g)
    (Ham_sym M.t_symm (fun x => adj_d _) (fun x => adj_c _) f g)

/-- With `a` and `b` particles in the two copies the energy is at least `E a + E b`. -/
theorem BH.two_bound [Nonempty Λ] {a b : ℕ} {f : Two Λ} (hf : f ∈ sec (bi a b)) : (M.E a + M.E b) * ‖f‖ ^ 2 ≤ en M.K f := by
  have inv : ∀ A : Module.End ℂ (Two Λ), (∀ a b, Sh (ch (Sum.elim (fun _ : Λ => (a : ℤ)) (fun _ : Λ => b))) 0 A) →
      ∀ f ∈ sec (bi a b), A f ∈ sec (bi a b) := fun A hA f hf => by
    rw [sec_bi, Submodule.mem_inf] at hf ⊢; exact ⟨(hA 1 0).mem0 hf.1, (hA 0 1).mem0 hf.2⟩
  have h1 := M.copy_bound inl (fun b a => Finsupp.sumElim a b) (fun m => m.comapDomain inl Sum.inl_injective.injOn)
    (fun m => m.comapDomain inr Sum.inr_injective.injOn) (fun b a => by ext x; simp [Finsupp.sumElim_apply])
    (fun m => by ext i; rcases i with x | x <;> simp [Finsupp.sumElim_apply]) (fun b a x => by simp [Finsupp.sumElim_apply])
    (fun b a x => by ext i; rcases i with y | y <;> simp [Finsupp.sumElim_apply, Finsupp.single_apply])
    (fun b a x => by ext i; rcases i with y | y <;> simp [Finsupp.sumElim_apply, Finsupp.single_apply])
    (S := bi a b) (n := a) (fun β α h => by simpa [nL, Finsupp.sumElim_apply] using h.1)
    ⟨Ham_sym M.t_symm (fun x => adj_d _) (fun x => adj_c _), inv _ M.H1_sh, sec_fin (bi_fin a b)⟩ f hf
  have h2 := M.copy_bound inr (fun b a => Finsupp.sumElim b a) (fun m => m.comapDomain inr Sum.inr_injective.injOn)
    (fun m => m.comapDomain inl Sum.inl_injective.injOn) (fun b a => by ext x; simp [Finsupp.sumElim_apply])
    (fun m => by ext i; rcases i with x | x <;> simp [Finsupp.sumElim_apply]) (fun b a x => by simp [Finsupp.sumElim_apply])
    (fun b a x => by ext i; rcases i with y | y <;> simp [Finsupp.sumElim_apply, Finsupp.single_apply])
    (fun b a x => by ext i; rcases i with y | y <;> simp [Finsupp.sumElim_apply, Finsupp.single_apply])
    (S := bi a b) (n := b) (fun β α h => by simpa [nR, Finsupp.sumElim_apply] using h.2)
    ⟨Ham_sym M.t_symm (fun x => adj_d _) (fun x => adj_c _), inv _ M.H2_sh, sec_fin (bi_fin a b)⟩ f hf
  have h3 : en M.K f = en M.H1 f + en M.H2 f := by
    rw [en, en, en, BH.K, LinearMap.add_apply, inner_add_right, Complex.add_re]
  rw [h3, add_mul]; exact add_le_add h1 h2

end BoseHubbard
