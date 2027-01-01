/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import BoseHubbard.Torus

/-!
# Hard-core states and their embedding in the space of soft-core bosons

`Hc Λ`: amplitudes on the subsets of `Λ`. `cB x`, `dB x`: annihilation and creation. `J : Hc Λ → Fock Λ` is the isometry onto the states with at most
one boson at each site; `J` intertwines `cB x` with `cF x` (`cF_J`).
-/

namespace BoseHubbard
open Finset
open scoped ComplexConjugate InnerProductSpace

/-- States of hard-core bosons. -/
abbrev Hc (Λ : Type*) := EuclideanSpace ℂ (Finset Λ)

section ops
variable {Λ : Type*} [DecidableEq Λ]

/-- `a_x`. -/
noncomputable def cB (x : Λ) : Module.End ℂ (Hc Λ) where
  toFun f := WithLp.toLp 2 fun s => if x ∈ s then 0 else f (insert x s)
  map_add' f g := by ext s; simp only [PiLp.toLp_apply, PiLp.add_apply]; split_ifs <;> simp
  map_smul' c f := by ext s; simp only [PiLp.toLp_apply, PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp
/-- `a*_x`. -/
noncomputable def dB (x : Λ) : Module.End ℂ (Hc Λ) where
  toFun f := WithLp.toLp 2 fun s => if x ∈ s then f (s.erase x) else 0
  map_add' f g := by ext s; simp only [PiLp.toLp_apply, PiLp.add_apply]; split_ifs <;> simp
  map_smul' c f := by ext s; simp only [PiLp.toLp_apply, PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp

theorem cB_ap (x : Λ) (f : Hc Λ) (s : Finset Λ) : cB x f s = if x ∈ s then 0 else f (insert x s) := rfl
theorem dB_ap (x : Λ) (f : Hc Λ) (s : Finset Λ) : dB x f s = if x ∈ s then f (s.erase x) else 0 := rfl

theorem hc_ext {f g : Hc Λ} (h : ∀ s, f s = g s) : f = g := PiLp.ext h

/-! Relations of the operators. -/
theorem cB_sq (x : Λ) : (cB x * cB x : Module.End ℂ (Hc Λ)) = 0 := by
  refine LinearMap.ext fun f => hc_ext fun s => ?_
  simp [Module.End.mul_apply, cB_ap]
theorem dB_sq (x : Λ) : (dB x * dB x : Module.End ℂ (Hc Λ)) = 0 := by
  refine LinearMap.ext fun f => hc_ext fun s => ?_
  simp [Module.End.mul_apply, dB_ap]
theorem anti (x : Λ) : (cB x * dB x + dB x * cB x : Module.End ℂ (Hc Λ)) = 1 := by
  refine LinearMap.ext fun f => hc_ext fun s => ?_
  simp only [Module.End.mul_apply, LinearMap.add_apply, PiLp.add_apply, cB_ap, dB_ap, Module.End.one_apply]
  by_cases h : x ∈ s
  · simp [h, insert_erase h]
  · simp [h]
theorem cc_comm (x y : Λ) : (cB x * cB y : Module.End ℂ (Hc Λ)) = cB y * cB x := by
  refine LinearMap.ext fun f => hc_ext fun s => ?_
  rcases eq_or_ne x y with rfl | h
  · rfl
  · simp only [Module.End.mul_apply, cB_ap, mem_insert, h, h.symm, false_or, insert_comm x y]
    split_ifs <;> rfl
theorem dd_comm (x y : Λ) : (dB x * dB y : Module.End ℂ (Hc Λ)) = dB y * dB x := by
  refine LinearMap.ext fun f => hc_ext fun s => ?_
  rcases eq_or_ne x y with rfl | h
  · rfl
  · simp only [Module.End.mul_apply, dB_ap, mem_erase, h, h.symm, ne_eq, not_false_eq_true, true_and, erase_right_comm (a := x) (b := y)]
    split_ifs <;> rfl
theorem cd_comm {x y : Λ} (h : x ≠ y) : (cB x * dB y : Module.End ℂ (Hc Λ)) = dB y * cB x := by
  refine LinearMap.ext fun f => hc_ext fun s => ?_
  simp only [Module.End.mul_apply, dB_ap, cB_ap, mem_erase, mem_insert, h, h.symm, ne_eq, not_false_eq_true, true_and, false_or,
    erase_insert_of_ne h]
  split_ifs <;> rfl
end ops

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

omit [DecidableEq Λ] in
theorem hc_inner (f g : Hc Λ) : ⟪f, g⟫_ℂ = ∑ s, conj (f s) * g s := by
  rw [PiLp.inner_apply]; exact sum_congr rfl fun s _ => by rw [RCLike.inner_apply, mul_comm]

theorem hadj (x : Λ) (f g : Hc Λ) : ⟪dB x f, g⟫_ℂ = ⟪f, cB x g⟫_ℂ := by
  rw [hc_inner, hc_inner]
  have e : Function.Involutive fun s : Finset Λ => if x ∈ s then s.erase x else insert x s := fun s => by
    by_cases h : x ∈ s
    · simp [h, insert_erase h]
    · simp [h]
  rw [← Equiv.sum_comp e.toPerm fun s => conj (f s) * cB x g s]
  refine sum_congr rfl fun s _ => ?_
  show _ = conj (f (if x ∈ s then s.erase x else insert x s)) * cB x g (if x ∈ s then s.erase x else insert x s)
  by_cases h : x ∈ s
  · simp [h, dB_ap, cB_ap, insert_erase h]
  · simp [h, dB_ap, cB_ap]
theorem hadj' (x : Λ) (f g : Hc Λ) : ⟪cB x f, g⟫_ℂ = ⟪f, dB x g⟫_ℂ := by
  rw [← inner_conj_symm, ← hadj, inner_conj_symm]

/-- States of `N` hard-core bosons. -/
def hs (Λ : Type*) (N : ℕ) : Submodule ℂ (Hc Λ) where
  carrier := {f | ∀ s, #s ≠ N → f s = 0}
  add_mem' hf hg s h := by rw [PiLp.add_apply, hf s h, hg s h, add_zero]
  zero_mem' s _ := rfl
  smul_mem' c f hf s h := by rw [PiLp.smul_apply, hf s h, smul_zero]

omit [Fintype Λ] in
theorem dB_mem {N : ℕ} {f : Hc Λ} (hf : f ∈ hs Λ N) (x : Λ) : dB x f ∈ hs Λ (N + 1) := fun s h => by
  rw [dB_ap]; split_ifs with hx
  · refine hf _ fun h1 => h ?_
    rw [← h1, card_erase_add_one hx]
  · rfl
omit [Fintype Λ] in
theorem cB_mem {N : ℕ} {f : Hc Λ} (hf : f ∈ hs Λ (N + 1)) (x : Λ) : cB x f ∈ hs Λ N := fun s h => by
  rw [cB_ap]; split_ifs with hx
  · rfl
  · refine hf _ fun h1 => h ?_
    rw [card_insert_of_notMem hx] at h1; omega
omit [DecidableEq Λ] in
theorem hs_orth {N N' : ℕ} (h : N ≠ N') {f g : Hc Λ} (hf : f ∈ hs Λ N) (hg : g ∈ hs Λ N') : ⟪f, g⟫_ℂ = 0 := by
  rw [hc_inner]; refine sum_eq_zero fun s _ => ?_
  by_cases h1 : #s = N
  · rw [hg s (by omega), mul_zero]
  · rw [hf s h1, map_zero, zero_mul]

/-! ### The embedding -/

/-- The occupation numbers of the configuration `s`. -/
noncomputable def occ (s : Finset Λ) : Λ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x => if x ∈ s then 1 else 0
theorem occ_eq (s : Finset Λ) (m : Λ →₀ ℕ) : occ s = m ↔ (∀ x, m x ≤ 1) ∧ s = m.support := by
  constructor
  · rintro rfl
    refine ⟨fun x => ?_, ?_⟩
    · show (if x ∈ s then 1 else 0) ≤ 1; split_ifs <;> omega
    · ext x; rw [Finsupp.mem_support_iff]; show _ ↔ (if x ∈ s then 1 else 0) ≠ 0; split_ifs <;> simp_all
  · rintro ⟨h1, rfl⟩
    ext x
    show (if x ∈ m.support then 1 else 0) = m x
    have := h1 x
    split_ifs with h
    · have := Finsupp.mem_support_iff.mp h; omega
    · exact (Finsupp.notMem_support_iff.mp h).symm

/-- The state `f` of hard-core bosons as a state of soft-core bosons. -/
noncomputable def J : Hc Λ →ₗ[ℂ] Fock Λ where
  toFun f := ∑ s, f s • mon (occ s)
  map_add' f g := by simp only [PiLp.add_apply, add_smul, sum_add_distrib]
  map_smul' c f := by simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, smul_sum, RingHom.id_apply]

theorem co_J (m : Λ →₀ ℕ) (f : Hc Λ) : co m (J f) = if ∀ x, m x ≤ 1 then f m.support else 0 := by
  show co m (∑ s, f s • mon (occ s)) = _
  rw [map_sum]
  simp only [map_smul, co_mon, smul_eq_mul, occ_eq, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem co_occ_J (s : Finset Λ) (f : Hc Λ) : co (occ s) (J f) = f s := by
  obtain ⟨h1, h2⟩ := (occ_eq s (occ s)).mp rfl
  rw [co_J, if_pos h1, ← h2]

theorem wt_occ (s : Finset Λ) : wt (occ s) = 1 := prod_eq_one fun x _ => by
  show (((if x ∈ s then 1 else 0 : ℕ)).factorial : ℝ) = 1
  split_ifs <;> simp

theorem occ_inj : Function.Injective (occ : Finset Λ → (Λ →₀ ℕ)) := fun s s' h => by
  have := ((occ_eq s (occ s')).mp h).2; rw [this]; exact ((occ_eq s' (occ s')).mp rfl).2.symm

theorem J_inner (f g : Hc Λ) : ⟪J f, J g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [inner_eq (J f) (J g) (s := univ.image occ) fun m hm => ?_, sum_image fun a _ b _ h => occ_inj h, hc_inner]
  · exact sum_congr rfl fun s _ => by rw [co_occ_J, co_occ_J, wt_occ]; simp
  · rw [co_J, if_neg]
    exact fun h => hm (mem_image.mpr ⟨m.support, mem_univ _, (occ_eq _ m).mpr ⟨h, rfl⟩⟩)
theorem J_norm (f : Hc Λ) : ‖J f‖ = ‖f‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, J_inner, ← @norm_eq_sqrt_re_inner ℂ]

theorem cF_J (x : Λ) (f : Hc Λ) : cF x (J f) = J (cB x f) := by
  refine ext_co fun m => ?_
  rw [co_c, co_J, co_J, cB_ap]
  have h0 : ∀ y, (m + Finsupp.single x 1 : Λ →₀ ℕ) y = m y + if x = y then 1 else 0 := fun y => by
    rw [Finsupp.add_apply, Finsupp.single_apply]
  by_cases hx : m x = 0
  · have h1 : (∀ y, (m + Finsupp.single x 1 : Λ →₀ ℕ) y ≤ 1) ↔ ∀ y, m y ≤ 1 := by
      refine forall_congr' fun y => ?_
      rw [h0]; split_ifs with h
      · subst h; omega
      · simp
    have h2 : (m + Finsupp.single x 1 : Λ →₀ ℕ).support = insert x m.support := by
      ext y; rw [Finsupp.mem_support_iff, h0, mem_insert, Finsupp.mem_support_iff]
      split_ifs with h
      · subst h; simp
      · simp [Ne.symm h]
    rw [hx, h2]; simp only [h1]
    rw [if_neg (Finsupp.notMem_support_iff.mpr hx)]; simp
  · rw [if_neg fun h => ?_, if_pos (Finsupp.mem_support_iff.mpr hx)]
    · simp
    · have := h x; rw [h0, if_pos rfl] at this; omega

theorem J_mem {N : ℕ} {f : Hc Λ} (hf : f ∈ hs Λ N) : J f ∈ particles Λ N := fun m hm => by
  rw [co_J]; split_ifs with h
  · refine hf _ fun h1 => hm ?_
    show ∑ x, m x = N
    rw [← h1, card_eq_sum_ones, ← sum_subset (subset_univ m.support) fun x _ hx => Finsupp.notMem_support_iff.mp hx]
    exact sum_congr rfl fun x hx => by have := h x; have := Finsupp.mem_support_iff.mp hx; omega
  · rfl

/-- A state without double occupancy comes from a hard-core state. -/
theorem of_cc {F : Fock Λ} (h : ∀ x, cF x (cF x F) = 0) : J (WithLp.toLp 2 fun s => co (occ s) F) = F := by
  refine ext_co fun m => ?_
  rw [co_J]
  split_ifs with h1
  · exact congrArg (fun k => co k F) ((occ_eq _ m).mpr ⟨h1, rfl⟩)
  · push Not at h1
    obtain ⟨x, hx⟩ := h1
    have h2 := congrArg (co (m - Finsupp.single x 2)) (h x)
    have e : m - Finsupp.single x 2 + Finsupp.single x 1 + Finsupp.single x 1 = m := by
      ext y; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]; split_ifs with hy
      · subst hy; omega
      · omega
    rw [co_c, co_c, e, map_zero] at h2
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (Nat.cast_add_one_ne_zero _))).resolve_left (Nat.cast_add_one_ne_zero _)).symm

theorem of_mem {N : ℕ} {F : Fock Λ} (hF : F ∈ particles Λ N) : (WithLp.toLp 2 fun s => co (occ s) F : Hc Λ) ∈ hs Λ N := fun s hs => by
  refine hF _ fun h => hs ?_
  rw [Set.mem_setOf_eq] at h
  rw [← h]
  show #s = ∑ x, if x ∈ s then 1 else 0
  simp
end BoseHubbard
