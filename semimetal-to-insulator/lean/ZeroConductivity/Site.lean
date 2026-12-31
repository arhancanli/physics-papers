/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Hops

/-!
# Sites with a prescribed charge

`Mst α ε K = E (1 + ε Kin) E` is one time step, `E` gives a factor `α` for every charge.  `site_id`: the time step between the
projections on a doubly occupied (or empty) site `z` is `α²` times `v Mst v*`, where the partial isometry `v` puts one electron with spin
up at `z` instead.  So a set `B` of prescribed charges costs the factor `α^(2|B|)` in every norm that contractions do not increase.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder

namespace ZeroConductivity

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-- The diagonal matrix with the factor `α` for every site with a charge. -/
noncomputable def Edg (α : ℝ) : Matrix (Conf Λ) (Conf Λ) ℂ := diagonal fun S => ((α ^ nch S : ℝ) : ℂ)

/-- One time step. -/
noncomputable def Mst (α ε : ℝ) (K : Λ → Λ → ℝ) : Matrix (Conf Λ) (Conf Λ) ℂ := Edg α * (1 + (ε : ℂ) • Kin K) * Edg α

theorem Edg_entry (α : ℝ) (X : Matrix (Conf Λ) (Conf Λ) ℂ) (S T : Conf Λ) :
    (Edg α * X * Edg α : Matrix (Conf Λ) (Conf Λ) ℂ) S T = ((α ^ nch S : ℝ) : ℂ) * X S T * ((α ^ nch T : ℝ) : ℂ) := by
  rw [Edg, mul_diagonal, diagonal_mul]

/-- The sign as a number. -/
def sgi (s : Bool) : ℤ := if s then 1 else -1

open Classical in
/-- The projection on the configurations with a property. -/
noncomputable def Dg (P : Conf Λ → Prop) : Matrix (Conf Λ) (Conf Λ) ℂ := diagonal fun S => if P S then 1 else 0

theorem Dg_mul (P : Conf Λ → Prop) (X : Matrix (Conf Λ) (Conf Λ) ℂ) (S T : Conf Λ) [Decidable (P S)] :
    (Dg P * X) S T = if P S then X S T else 0 := by
  rw [Dg, diagonal_mul]; split_ifs <;> simp

theorem mul_Dg (P : Conf Λ → Prop) (X : Matrix (Conf Λ) (Conf Λ) ℂ) (S T : Conf Λ) [Decidable (P T)] :
    (X * Dg P) S T = if P T then X S T else 0 := by
  rw [Dg, mul_diagonal]; split_ifs <;> simp

theorem Dg_comm {P : Conf Λ → Prop} {X : Matrix (Conf Λ) (Conf Λ) ℂ} (h : ∀ S T, X S T ≠ 0 → (P S ↔ P T)) : Dg P * X = X * Dg P := by
  classical
  ext S T
  rw [Dg_mul, mul_Dg]
  by_cases h0 : X S T = 0
  · simp [h0]
  · by_cases hP : P S
    · rw [if_pos hP, if_pos ((h S T h0).1 hP)]
    · rw [if_neg hP, if_neg (fun e => hP ((h S T h0).2 e))]

theorem Dg_Dg (P Q : Conf Λ → Prop) : Dg P * Dg Q = Dg fun S => P S ∧ Q S := by
  classical
  rw [Dg, Dg, Dg, diagonal_mul_diagonal]
  congr 1; ext S
  by_cases h1 : P S <;> by_cases h2 : Q S <;> simp [h1, h2]

theorem Dg_star (P : Conf Λ → Prop) : (Dg P)ᴴ = Dg P := by
  classical
  rw [Dg, diagonal_conjTranspose]; congr 1; ext S
  by_cases h1 : P S <;> simp [h1]

/-- One electron with spin up at `z`. -/
def upOnly (z : Λ) (S : Conf Λ) : Prop := z ∈ S.1 ∧ z ∉ S.2

/-- The partial isometry from the configurations with one electron with spin up at `z` to those with the charge `s` at `z`. -/
noncomputable def vv (z : Λ) (s : Bool) : Matrix (Conf Λ) (Conf Λ) ℂ := (if s then dE z .dn else cE z .up) * Dg (upOnly z)

/-- The configuration with one electron with spin up at `z`. -/
def dnc (z : Λ) (s : Bool) (S : Conf Λ) : Conf Λ := if s then (S.1, S.2.erase z) else (insert z S.1, S.2)

omit [Fintype Λ] in
theorem qc_true {S : Conf Λ} {z : Λ} : qc S z = 1 ↔ z ∈ S.1 ∧ z ∈ S.2 := by unfold qc; split_ifs <;> simp_all
omit [Fintype Λ] in
theorem qc_false {S : Conf Λ} {z : Λ} : qc S z = -1 ↔ z ∉ S.1 ∧ z ∉ S.2 := by unfold qc; split_ifs <;> simp_all

open Classical in
theorem vv_norm (z : Λ) (s : Bool) (S T : Conf Λ) : ‖vv z s S T‖ = if qc S z = sgi s ∧ T = dnc z s S then 1 else 0 := by
  obtain ⟨S1, S2⟩ := S
  obtain ⟨T1, T2⟩ := T
  rw [vv, mul_Dg]
  cases s
  · have e1 : (cE z .up : Matrix (Conf Λ) (Conf Λ) ℂ) (S1, S2) (T1, T2) = fa z S1 T1 * (1 : Matrix (Finset Λ) (Finset Λ) ℂ) S2 T2 := by
      rw [cE, kronecker_apply]
    simp only [Bool.false_eq_true, if_false, e1, fa, of_apply, one_apply, sgi, dnc, qc_false, upOnly, Prod.mk.injEq]
    by_cases h : z ∈ T1 ∧ S1 = T1.erase z
    · obtain ⟨h1, rfl⟩ := h
      by_cases h2 : S2 = T2
      · subst h2
        by_cases h3 : z ∈ S2 <;> simp [h1, h3, sg_norm, insert_erase]
      · have h2' : ¬ T2 = S2 := fun e => h2 e.symm
        simp [h2, h2']
    · have h' : ¬ ((z ∉ S1 ∧ z ∉ S2) ∧ T1 = insert z S1 ∧ T2 = S2) := by
        rintro ⟨⟨a, _⟩, rfl, _⟩
        exact h ⟨mem_insert_self _ _, (erase_insert a).symm⟩
      rw [if_neg h, if_neg h']; simp
  · have e1 : (dE z .dn : Matrix (Conf Λ) (Conf Λ) ℂ) (S1, S2) (T1, T2) = par S1 T1 * fc z S2 T2 := by
      rw [dE_dn, kronecker_apply]
    simp only [if_true, e1, fc, of_apply, par, diagonal_apply, sgi, dnc, qc_true, upOnly, Prod.mk.injEq]
    by_cases h : z ∉ T2 ∧ S2 = insert z T2
    · obtain ⟨h1, rfl⟩ := h
      by_cases h2 : S1 = T1
      · subst h2
        by_cases h3 : z ∈ S1 <;> simp [h1, h3, sg_norm, erase_insert]
      · have h2' : ¬ T1 = S1 := fun e => h2 e.symm
        simp [h2, h2']
    · have h' : ¬ ((z ∈ S1 ∧ z ∈ S2) ∧ T1 = S1 ∧ T2 = S2.erase z) := by
        rintro ⟨⟨_, a⟩, _, rfl⟩
        exact h ⟨notMem_erase _ _, (insert_erase a).symm⟩
      rw [if_neg h, if_neg h']; simp

theorem vv_ne {z : Λ} {s : Bool} {S T : Conf Λ} (h : vv z s S T ≠ 0) : qc S z = sgi s ∧ T = dnc z s S := by
  classical
  by_contra hc
  have := vv_norm z s S T
  rw [if_neg hc, norm_eq_zero] at this
  exact h this

omit [Fintype Λ] in
theorem dnc_inj {z : Λ} {s : Bool} {S S' : Conf Λ} (h : qc S z = sgi s) (h' : qc S' z = sgi s) (e : dnc z s S = dnc z s S') : S = S' := by
  cases s
  · simp only [sgi, dnc, Bool.false_eq_true, if_false, qc_false, Prod.mk.injEq] at h h' e
    exact Prod.ext (by rw [← erase_insert h.1, e.1, erase_insert h'.1]) e.2
  · simp only [sgi, dnc, if_true, qc_true, Prod.mk.injEq] at h h' e
    exact Prod.ext e.1 (by rw [← insert_erase h.2, e.2, insert_erase h'.2])

omit [Fintype Λ] in
theorem dnc_charge {z : Λ} {s : Bool} {S : Conf Λ} (h : qc S z = sgi s) :
    qc (dnc z s S) z = 0 ∧ ∀ y, y ≠ z → qc (dnc z s S) y = qc S y := by
  cases s
  · simp only [sgi, Bool.false_eq_true, if_false, qc_false] at h
    exact ⟨by simp [dnc, qc, h], fun y hy => by simp [dnc, qc, hy]⟩
  · simp only [sgi, if_true, qc_true] at h
    exact ⟨by simp [dnc, qc, h], fun y hy => by simp [dnc, qc, hy]⟩

/-- `v v* ` is the projection on the charge `s` at `z`. -/
theorem vv_star (z : Λ) (s : Bool) : vv z s * (vv z s)ᴴ = Dg fun S => qc S z = sgi s := by
  classical
  ext S S'
  rw [mul_apply, Dg, diagonal_apply]
  have h0 : ∀ T, vv z s S T * (vv z s)ᴴ T S' ≠ 0 → S = S' ∧ qc S z = sgi s ∧ T = dnc z s S := fun T h => by
    obtain ⟨a, b⟩ := vv_ne (left_ne_zero_of_mul h)
    obtain ⟨a', b'⟩ := vv_ne (S := S') (T := T) (fun e => right_ne_zero_of_mul h (by rw [conjTranspose_apply, e, star_zero]))
    exact ⟨dnc_inj a a' (b.symm.trans b'), a, b⟩
  by_cases e : S = S'
  · subst e
    by_cases hq : qc S z = sgi s
    · rw [if_pos rfl, if_pos hq, sum_eq_single (dnc z s S)]
      · have h1 := vv_norm z s S (dnc z s S)
        rw [if_pos ⟨hq, rfl⟩] at h1
        rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj', h1]; norm_num
      · intro T _ hT; by_contra h; exact hT (h0 T h).2.2
      · simp
    · rw [if_pos rfl, if_neg hq]
      refine sum_eq_zero fun T _ => ?_
      by_contra h; exact hq (h0 T h).2.1
  · rw [if_neg e]
    refine sum_eq_zero fun T _ => ?_
    by_contra h; exact e (h0 T h).1

theorem vv_contr (z : Λ) (s : Bool) : (1 - (vv z s)ᴴ * vv z s).PosSemidef := by
  classical
  have h := schur (Y := vv (Λ := Λ) z s) (R := 1) (R' := 1) (fun T => ?_) (fun S => ?_) zero_le_one
  · simpa using h
  · simp only [vv_norm]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    norm_cast
    refine card_le_one.2 fun S hS S' hS' => ?_
    obtain ⟨a, b⟩ := (mem_filter.1 hS).2
    obtain ⟨a', b'⟩ := (mem_filter.1 hS').2
    exact dnc_inj a a' (b.symm.trans b')
  · simp only [vv_norm]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    norm_cast
    refine card_le_one.2 fun T hT T' hT' => ?_
    exact (mem_filter.1 hT).2.2.trans (mem_filter.1 hT').2.2.symm

/-- A contraction on both sides. -/
theorem Sm_vv (m : ℕ) (z : Λ) (s : Bool) (X : Matrix (Conf Λ) (Conf Λ) ℂ) :
    Sm (m + 1) (vv z s * X * (vv z s)ᴴ) ≤ Sm (m + 1) X :=
  (Sm_contr_right m (by rw [conjTranspose_conjTranspose]; exact vv_contr z s) _).trans (Sm_contr_left m (vv_contr z s) X)

/-- Hops that do not touch `z` commute with `v`. -/
theorem vv_hop {x y z : Λ} (s : Bool) (hx : x ≠ z) (hy : y ≠ z) (hxy : x ≠ y) :
    vv z s * hop cE dE x y = hop cE dE x y * vv z s := by
  have h1 : Dg (upOnly z) * hop cE dE x y = hop cE dE x y * Dg (upOnly z) := by
    refine Dg_comm fun S T h => ?_
    obtain ⟨r, hr⟩ := hop_ne h
    cases r
    · obtain ⟨a, b⟩ := hr
      have := (a.facts hxy).2.2.2.2 z hx.symm hy.symm
      rw [upOnly, upOnly, this, b]
    · obtain ⟨a, b⟩ := hr
      have := (b.facts hxy).2.2.2.2 z hx.symm hy.symm
      rw [upOnly, upOnly, this, a]
  have h2 : (if s then dE z .dn else cE z .up) * hop (cE (Λ := Λ)) dE x y = hop cE dE x y * (if s then dE z .dn else cE z .up) := by
    have hc : CAR (cE : Λ → Spin → Matrix (Conf Λ) (Conf Λ) ℂ) dE := car
    cases s
    · have a1 := hc.cc y .up z .up
      have a2 := hc.cc y .dn z .up
      have b1 := hc.cd z .up x .up
      have b2 := hc.cd z .up x .dn
      rw [if_neg (by simp [hx.symm])] at b1 b2
      simp only [Bool.false_eq_true, if_false, hop]
      linear_combination (norm := noncomm_ring) b1 * cE y .up + b2 * cE y .dn - dE x .up * a1 - dE x .dn * a2
    · have a1 := hc.cd y .up z .dn
      have a2 := hc.cd y .dn z .dn
      have b1 := hc.dd z .dn x .up
      have b2 := hc.dd z .dn x .dn
      rw [if_neg (by simp [hy])] at a1 a2
      simp only [if_true, hop]
      linear_combination (norm := noncomm_ring) b1 * cE y .up + b2 * cE y .dn - dE x .up * a1 - dE x .dn * a2
  rw [vv, mul_assoc, h1, ← mul_assoc, h2, mul_assoc]

/-- The hopping between the projections on the charge `s` at `z`. -/
theorem vv_Kin {K : Λ → Λ → ℝ} (hK : ∀ x, K x x = 0) (z : Λ) (s : Bool) :
    vv z s * Kin K * (vv z s)ᴴ = Dg (fun S => qc S z = sgi s) * Kin K * Dg fun S => qc S z = sgi s := by
  classical
  simp only [Kin, mul_sum, sum_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
  by_cases hxy : x = y
  · rw [hxy, hK]; simp
  congr 1
  by_cases h : x ≠ z ∧ y ≠ z
  · have a := vv_hop s h.1 h.2 hxy
    have b : (vv z s)ᴴ * hop cE dE x y = hop cE dE x y * (vv z s)ᴴ := by
      have := congrArg conjTranspose (vv_hop s h.2 h.1 (Ne.symm hxy))
      rw [conjTranspose_mul, conjTranspose_mul] at this
      have e : (hop (cE (Λ := Λ)) dE y x)ᴴ = hop cE dE x y := by
        simp only [hop, conjTranspose_add, conjTranspose_mul, dE, conjTranspose_conjTranspose]
      rw [e] at this; exact this.symm
    rw [← vv_star, a, mul_assoc, mul_assoc (vv z s) _ (hop cE dE x y), b, ← mul_assoc (vv z s), a, mul_assoc, mul_assoc,
      ← mul_assoc (vv z s)ᴴ]
    have c : vv z s * ((vv z s)ᴴ * vv z s * (vv z s)ᴴ) = vv z s * (vv z s)ᴴ := by
      rw [show vv z s * ((vv z s)ᴴ * vv z s * (vv z s)ᴴ) = (vv z s * (vv z s)ᴴ) * (vv z s * (vv z s)ᴴ) by simp only [mul_assoc],
        vv_star, Dg_Dg]
      congr 1; ext S; simp
    rw [c]
  · have hc : ∀ S T : Conf Λ, hop cE dE x y S T ≠ 0 → qc S z ≠ qc T z := fun S T h0 => by
      obtain ⟨r, hr⟩ := hop_ne h0
      obtain ⟨a, b, _⟩ := hr.charge hxy
      rcases not_and_or.1 h with h | h <;> rw [not_not] at h <;> subst h <;> omega
    ext S S'
    rw [mul_Dg, Dg_mul]
    have r0 : (if qc S' z = sgi s then if qc S z = sgi s then hop cE dE x y S S' else 0 else 0) = 0 := by
      split_ifs with h1 h2
      · by_contra h3; exact hc _ _ h3 (h2.trans h1.symm)
      · rfl
      · rfl
    rw [r0, mul_apply]
    refine sum_eq_zero fun T' _ => ?_
    by_contra h1
    have h2 := left_ne_zero_of_mul h1
    rw [mul_apply] at h2
    obtain ⟨T, _, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
    obtain ⟨a, b⟩ := vv_ne (left_ne_zero_of_mul h3)
    obtain ⟨a', b'⟩ := vv_ne (S := S') (T := T') (fun e => right_ne_zero_of_mul h1 (by rw [conjTranspose_apply, e, star_zero]))
    refine hc _ _ (right_ne_zero_of_mul h3) ?_
    rw [b, b', (dnc_charge a).1, (dnc_charge a').1]

theorem vv_nch {z : Λ} {s : Bool} {S T : Conf Λ} (h : vv z s S T ≠ 0) : nch S = nch T + 1 := by
  classical
  obtain ⟨a, b⟩ := vv_ne h
  obtain ⟨c, d⟩ := dnc_charge a
  rw [← b] at c d
  have e : (univ.filter fun y => qc S y ≠ 0) = insert z (univ.filter fun y => qc T y ≠ 0) := by
    ext y
    rw [mem_insert, mem_filter, mem_filter]
    by_cases hy : y = z
    · subst hy
      have : qc S y ≠ 0 := by rw [a]; cases s <;> simp [sgi]
      simp [this]
    · simp [hy, d y hy]
  rw [nch, e, card_insert_of_notMem (by simp [c])]; rfl

theorem Edg_vv (α : ℝ) (z : Λ) (s : Bool) : Edg α * vv z s = (α : ℂ) • (vv z s * Edg α) := by
  ext S T
  rw [Edg, diagonal_mul, Matrix.smul_apply, mul_diagonal, smul_eq_mul]
  by_cases h : vv z s S T = 0
  · rw [h]; ring
  · rw [vv_nch h, pow_succ]; push_cast; ring

theorem Edg_star (α : ℝ) : (Edg α : Matrix (Conf Λ) (Conf Λ) ℂ)ᴴ = Edg α := by
  rw [Edg, diagonal_conjTranspose]; congr 1; ext S; exact Complex.conj_ofReal _

/-- **One site with a prescribed charge.** -/
theorem site_id (α ε : ℝ) {K : Λ → Λ → ℝ} (hK : ∀ x, K x x = 0) (z : Λ) (s : Bool) :
    Dg (fun S => qc S z = sgi s) * Mst α ε K * Dg (fun S => qc S z = sgi s)
      = ((α ^ 2 : ℝ) : ℂ) • (vv z s * Mst α ε K * (vv z s)ᴴ) := by
  set D : Matrix (Conf Λ) (Conf Λ) ℂ := Dg fun S => qc S z = sgi s with hD
  have h1 : D * Edg α = Edg α * D := by rw [hD, Dg, Edg, diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; ext S; ring
  have h2 := Edg_vv α z s
  have h3 : (vv z s)ᴴ * Edg α = (α : ℂ) • (Edg α * (vv z s)ᴴ) := by
    have := congrArg conjTranspose h2
    rwa [conjTranspose_mul, conjTranspose_smul, conjTranspose_mul, Edg_star, Complex.star_def, Complex.conj_ofReal] at this
  have h4 : vv z s * (1 + (ε : ℂ) • Kin K) * (vv z s)ᴴ = D * (1 + (ε : ℂ) • Kin K) * D := by
    have h5 : D * D = D := by rw [hD, Dg_Dg]; congr 1; ext S; simp
    rw [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc, vv_star, vv_Kin hK, ← hD, mul_add, add_mul, mul_one, h5,
      mul_smul_comm, smul_mul_assoc]
  calc D * Mst α ε K * D = (D * Edg α) * (1 + (ε : ℂ) • Kin K) * (Edg α * D) := by rw [Mst]; simp only [mul_assoc]
    _ = (Edg α * D) * (1 + (ε : ℂ) • Kin K) * (D * Edg α) := by rw [h1]
    _ = Edg α * (D * (1 + (ε : ℂ) • Kin K) * D) * Edg α := by simp only [mul_assoc]
    _ = (Edg α * vv z s) * (1 + (ε : ℂ) • Kin K) * ((vv z s)ᴴ * Edg α) := by rw [← h4]; simp only [mul_assoc]
    _ = _ := by
        have e : ((α ^ 2 : ℝ) : ℂ) = (α : ℂ) * α := by push_cast; ring
        rw [h2, h3, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, Mst, e]
        simp only [mul_assoc]

/-- The configurations with prescribed charges `B`. -/
def Has (B : Finset (Λ × Bool)) (S : Conf Λ) : Prop := ∀ p ∈ B, qc S p.1 = sgi p.2

theorem Sm_smul (m : ℕ) (c : ℝ) (Y : Matrix (Conf Λ) (Conf Λ) ℂ) : Sm m ((c : ℂ) • Y) = c ^ 2 ^ (m + 1) * Sm m Y := by
  rw [Sm, Sm, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm, smul_pow, trace_smul, smul_eq_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul, ← pow_two, ← pow_mul, ← pow_succ']

/-- **A set of prescribed charges.** -/
theorem Sm_Has (m : ℕ) {α : ℝ} (ε : ℝ) {K : Λ → Λ → ℝ} (hK : ∀ x, K x x = 0) (B : Finset (Λ × Bool)) :
    Sm (m + 1) (Dg (Has B) * Mst α ε K * Dg (Has B)) ≤ ((α ^ 2) ^ B.card) ^ 2 ^ (m + 2) * Sm (m + 1) (Mst α ε K) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    have : Dg (Has (∅ : Finset (Λ × Bool))) = (1 : Matrix (Conf Λ) (Conf Λ) ℂ) := by
      rw [Dg, ← diagonal_one]; congr 1; ext S; simp [Has]
    rw [this]; simp
  | insert p B hp ih =>
    obtain ⟨z, s⟩ := p
    have e1 : Dg (Has (insert (z, s) B)) = Dg (fun S => qc S z = sgi s) * Dg (Has B) := by
      rw [Dg_Dg]; congr 1; ext S; simp [Has]
    have e1' : Dg (Has (insert (z, s) B)) = Dg (Has B) * Dg (fun S => qc S z = sgi s) := by
      rw [Dg_Dg]; congr 1; ext S; simp [Has, and_comm]
    have hS : 0 ≤ ((α ^ 2) ^ (insert (z, s) B).card) ^ 2 ^ (m + 2) * Sm (m + 1) (Mst α ε K) := mul_nonneg (by positivity) (Sm_nonneg _ _)
    by_cases hB : ∃ t, (z, t) ∈ B
    · obtain ⟨t, ht⟩ := hB
      have hts : t ≠ s := fun e => hp (e ▸ ht)
      have e2 : Dg (Has (insert (z, s) B)) = (0 : Matrix (Conf Λ) (Conf Λ) ℂ) := by
        rw [Dg, ← diagonal_zero]; congr 1; ext S
        rw [if_neg]
        intro h
        have a := h _ (mem_insert_self _ _)
        have b := h _ (mem_insert_of_mem ht)
        simp only at a b
        rw [a] at b
        cases s <;> cases t <;> simp [sgi] at b hts
      rw [e2, zero_mul, zero_mul]
      have : Sm (m + 1) (0 : Matrix (Conf Λ) (Conf Λ) ℂ) = 0 := by
        rw [Sm, mul_zero, zero_pow (by positivity), trace_zero, Complex.zero_re]
      rw [this]; exact hS
    · have hc : Dg (Has B) * vv z s = vv z s * Dg (Has B) := by
        refine Dg_comm fun S T h => ?_
        obtain ⟨a, b⟩ := vv_ne h
        have d := (dnc_charge a).2
        rw [← b] at d
        refine forall₂_congr fun p hp' => ?_
        rw [d p.1 (fun e => hB ⟨p.2, by rw [← e]; exact hp'⟩)]
      have hc' : (vv z s)ᴴ * Dg (Has B) = Dg (Has B) * (vv z s)ᴴ := by
        have := congrArg conjTranspose hc
        rwa [conjTranspose_mul, conjTranspose_mul, Dg_star] at this
      have e3 : Dg (Has (insert (z, s) B)) * Mst α ε K * Dg (Has (insert (z, s) B))
          = ((α ^ 2 : ℝ) : ℂ) • (vv z s * (Dg (Has B) * Mst α ε K * Dg (Has B)) * (vv z s)ᴴ) := by
        have e4 : ∀ X : Matrix (Conf Λ) (Conf Λ) ℂ, Dg (Has (insert (z, s) B)) * X * Dg (Has (insert (z, s) B))
            = Dg (Has B) * (Dg (fun S => qc S z = sgi s) * X * Dg (fun S => qc S z = sgi s)) * Dg (Has B) := fun X => by
          calc _ = (Dg (Has B) * Dg (fun S => qc S z = sgi s)) * X * (Dg (fun S => qc S z = sgi s) * Dg (Has B)) := by rw [← e1', ← e1]
            _ = _ := by simp only [mul_assoc]
        calc _ = ((α ^ 2 : ℝ) : ℂ) • ((Dg (Has B) * vv z s) * Mst α ε K * ((vv z s)ᴴ * Dg (Has B))) := by
              rw [e4, site_id α ε hK z s, mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
          _ = _ := by rw [hc, hc']; simp only [mul_assoc]
      rw [e3, Sm_smul, card_insert_of_notMem hp]
      refine (mul_le_mul_of_nonneg_left ((Sm_vv m z s _).trans ih) (by positivity)).trans (le_of_eq ?_)
      rw [pow_succ (α ^ 2), mul_pow]; ring

end ZeroConductivity
