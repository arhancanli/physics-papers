/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.InfraredBound

/-!
# The results so far in the form in which the paper states them

Strict convexity on every finite connected graph (`graph_convex`); the Hamiltonian of the torus written out (`torus_H`); the second-order inequality
with the inverse of `K_0 - 2 E_N` (`BH.second_inverse`); the infrared bound for an arbitrary normalised ground state (`infrared_any`).
-/

namespace BoseHubbard
open Finset Sum
open scoped ComplexConjugate InnerProductSpace

/-- Strict convexity for `H = -∑_{⟨xy⟩} (a_x^* a_y + a_y^* a_x) + (U/2) ∑ n_x (n_x - 1) + ∑ w_x n_x` on any finite connected graph, `U > 0`. -/
theorem graph_convex {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (G : SimpleGraph Λ) (hG : G.Connected) {U : ℝ} (hU : 0 < U)
    (w : Λ → ℝ) {N m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ N) :
    2 * (BH.ofGraph G hG U hU.le w).E N < (BH.ofGraph G hG U hU.le w).E (N + m) + (BH.ofGraph G hG U hU.le w).E (N - m) := by
  haveI := hG.nonempty
  obtain ⟨x⟩ := hG.nonempty
  exact BH.convex _ ⟨x, hU⟩ h1 h2

/-- The Hamiltonian of `BH.ofGraph`. -/
theorem graph_H {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (G : SimpleGraph Λ) [DecidableRel G.Adj] (hG : G.Connected) {U : ℝ} (hU : 0 ≤ U)
    (w : Λ → ℝ) : (BH.ofGraph G hG U hU w).H = -(∑ x, ∑ y ∈ G.neighborFinset x, dF x * cF y)
      + ((U / 2 : ℝ) : ℂ) • ∑ x, dF x * dF x * cF x * cF x + ∑ x, (w x : ℂ) • (dF x * cF x) := by
  have h : ∀ x y, ((BH.ofGraph G hG U hU w).t x y : ℂ) • (dF x * cF y : Module.End ℂ (Fock Λ)) = if G.Adj x y then dF x * cF y else 0 := fun x y => by
    have e : (BH.ofGraph G hG U hU w).t x y = if G.Adj x y then 1 else 0 := by
      by_cases hxy : G.Adj x y <;> simp [BH.ofGraph, hxy]
    rw [e]; split_ifs <;> simp
  rw [BH.H, Ham]
  simp only [h]
  rw [smul_sum]
  congr 3
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter]; congr 1; ext y; simp

/-- The Hamiltonian of `torus` (every bond `(x, x+e_j)` once; for `L ≥ 3` these are the `dV` pairs of nearest neighbours). -/
theorem torus_H {d L : ℕ} [NeZero L] {U : ℝ} (hU : 0 ≤ U) : (torus d L U hU).H
    = -(∑ x, ∑ j, (dF x * cF (x + ev j) + dF (x + ev j) * cF x)) + ((U / 2 : ℝ) : ℂ) • ∑ x, dF x * dF x * cF x * cF x := by
  refine LinearMap.ext fun f => ext_co fun m => ?_
  have h := bond_sum (d := d) (L := L) (R := ℂ) (fun x y => co m (dF x (cF y f)))
  have ht : ∀ x y, ((torus d L U hU).t x y : ℂ) = (tn x y : ℂ) := fun x y => by
    show (((tn x y : ℕ) : ℝ) : ℂ) = _; push_cast; rfl
  have hw : ∀ x, ((torus d L U hU).w x : ℂ) = 0 := fun x => by show ((0 : ℝ) : ℂ) = 0; norm_num
  have hu : ∀ x, ((torus d L U hU).u x / 2 : ℝ) = U / 2 := fun x => rfl
  simp only [BH.H, Ham, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    map_add, map_neg, map_sum, map_smul, smul_eq_mul, ht, hw, hu, h, zero_mul, sum_const_zero, add_zero, mul_sum]

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (M : BH Λ)

theorem sec_bi_K {a b : ℕ} {f : Two Λ} (hf : f ∈ sec (bi a b)) : M.K f ∈ sec (bi a b) := by
  rw [sec_bi, Submodule.mem_inf] at hf ⊢; exact ⟨(M.K_sh 1 0).mem0 hf.1, (M.K_sh 0 1).mem0 hf.2⟩

/-- **The second-order inequality with the inverse**, as in the paper: on the states with `N ± 1` and `N ∓ 1` particles in the two copies
`K_0 - 2 E_N` is invertible, and `ξ = (K_0 - 2 E_N)^{-1} W_φ Ψ` satisfies `⟨W_φ Ψ, (K_0 - 2 E_N)^{-1} W_φ Ψ⟩ ≤ ∑ t_xy |φ_xy|² ⟨a_x^* a_y⟩`. -/
theorem BH.second_inverse [Nonempty Λ] (hu : ∃ x, 0 < M.u x) {N : ℕ} (hN : 1 ≤ N) {ψ : Fock Λ} (hψ : M.GS N ψ) {φ : Λ → Λ → ℂ}
    (hφ : ∀ x y, φ y x = -φ x y) : ∃ ξ ∈ sec (bi (N + 1) (N - 1)) ⊔ sec (bi (N - 1) (N + 1)),
      M.K ξ - ((2 * M.E N : ℝ) : ℂ) • ξ = M.W φ (tens ψ ψ)
      ∧ (∀ ξ' ∈ sec (bi (N + 1) (N - 1)) ⊔ sec (bi (N - 1) (N + 1)), M.K ξ' - ((2 * M.E N : ℝ) : ℂ) • ξ' = M.W φ (tens ψ ψ) → ξ' = ξ)
      ∧ (⟪M.W φ (tens ψ ψ), ξ⟫_ℂ).re ≤ ∑ x, ∑ y, M.t x y * ‖φ x y‖ ^ 2 * (⟪cF x ψ, cF y ψ⟫_ℂ).re := by
  set V : Submodule ℂ (Two Λ) := sec (bi (N + 1) (N - 1)) ⊔ sec (bi (N - 1) (N + 1)) with hV
  let A : Module.End ℂ (Two Λ) := M.K - ((2 * M.E N : ℝ) : ℂ) • 1
  have hA : ∀ f, A f = M.K f - ((2 * M.E N : ℝ) : ℂ) • f := fun f => rfl
  have hAs : ∀ {a b : ℕ} {f}, f ∈ sec (bi a b) → A f ∈ sec (bi a b) := fun h => (sec _).sub_mem (sec_bi_K M h) ((sec _).smul_mem _ h)
  have hAV : ∀ f ∈ V, A f ∈ V := by
    intro f hf
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hf
    rw [map_add]; exact Submodule.add_mem_sup (hAs hp) (hAs hq)
  have hgap : 2 * M.E N < M.E (N + 1) + M.E (N - 1) := M.convex hu le_rfl hN
  have hinj1 : ∀ {a b : ℕ} {f : Two Λ}, 2 * M.E N < M.E a + M.E b → f ∈ sec (bi a b) → A f = 0 → f = 0 := by
    intro a b f hab hf h
    have h1 := M.two_bound hf
    rw [en_eig (sub_eq_zero.mp h)] at h1
    by_contra h0
    have h2 : 0 < ‖f‖ ^ 2 := by positivity
    nlinarith
  have hinj : ∀ f ∈ V, A f = 0 → f = 0 := by
    intro f hf h
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hf
    rw [map_add] at h
    have h1 : A p = 0 := by
      refine ext_co fun m => ?_
      rw [map_zero]
      by_cases hm : m ∈ (bi (N + 1) (N - 1) : Set (Λ ⊕ Λ →₀ ℕ))
      · rw [eq_neg_of_add_eq_zero_left h, map_neg, hAs hq m fun h' => by have h3 := hm.1.symm.trans h'.1; omega, neg_zero]
      · exact hAs hp m hm
    have h2 : A q = 0 := by rwa [h1, zero_add] at h
    rw [hinj1 hgap hp h1, hinj1 (by rw [add_comm]; exact hgap) hq h2, add_zero]
  haveI : FiniteDimensional ℂ (sec (bi (N + 1) (N - 1)) : Submodule ℂ (Two Λ)) := sec_fin (bi_fin _ _)
  haveI : FiniteDimensional ℂ (sec (bi (N - 1) (N + 1)) : Submodule ℂ (Two Λ)) := sec_fin (bi_fin _ _)
  haveI : FiniteDimensional ℂ V := by rw [hV]; infer_instance
  let A' : V →ₗ[ℂ] V := A.restrict hAV
  have hsurj : Function.Surjective A' := by
    refine LinearMap.injective_iff_surjective.mp ((injective_iff_map_eq_zero A').mpr fun f hf => ?_)
    exact Subtype.ext (hinj f f.2 (congrArg Subtype.val hf))
  have hd : ∀ x, dF x ψ ∈ particles Λ (N + 1) := fun x => by
    have e : ap (Pi.single x 1) = (dF x : Module.End ℂ (Fock Λ)) := by
      rw [ap, sum_eq_single x]
      · simp
      · intro y _ hy; rw [Pi.single_eq_of_ne hy, zero_smul]
      · simp
    rw [← e]; exact ap_mem hψ.mem
  have hWV : M.W φ (tens ψ ψ) ∈ V := by
    simp only [BH.W, LinearMap.smul_apply, LinearMap.sum_apply]
    refine V.smul_mem _ (V.sum_mem fun x _ => V.sum_mem fun y _ => V.smul_mem _ ?_)
    rw [Jb_tens]
    exact Submodule.add_mem_sup (tens_mem (hd x) (c_mem hN hψ.mem y)) (tens_mem (c_mem hN hψ.mem y) (hd x))
  obtain ⟨ξ, hξ⟩ := hsurj ⟨_, hWV⟩
  have hξ' : A (ξ : Two Λ) = M.W φ (tens ψ ψ) := congrArg Subtype.val hξ
  refine ⟨ξ, ξ.2, hξ', fun ξ' h1 h2 => ?_, ?_⟩
  · refine sub_eq_zero.mp (hinj _ (V.sub_mem h1 ξ.2) ?_)
    rw [map_sub, hξ', hA, h2, sub_self]
  · have hT : (ξ : Two Λ) ∈ sec (T2 N) := by
      have h3 : V ≤ sec (T2 N) := sup_le (fun f hf m hm => hf m fun h => hm (by rw [T2, Set.mem_setOf_eq, h.1, h.2]; omega))
        (fun f hf m hm => hf m fun h => hm (by rw [T2, Set.mem_setOf_eq, h.1, h.2]; omega))
      exact h3 ξ.2
    have h1 := M.second hu hψ hφ hT
    have h2 : en M.K (ξ : Two Λ) - 2 * M.E N * ‖(ξ : Two Λ)‖ ^ 2 = (⟪(ξ : Two Λ), M.W φ (tens ψ ψ)⟫_ℂ).re := by
      rw [← hξ', hA, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul, ← en_one, en, en, Module.End.one_apply]
    rw [h2] at h1
    rw [← inner_conj_symm, Complex.conj_re]; linarith

/-- The infrared bound for an arbitrary normalised ground state (it is a phase times the non-negative one). -/
theorem infrared_any {d L : ℕ} [NeZero L] {U : ℝ} {hU : 0 ≤ U} {N : ℕ} {f : Fock (Tor d L)} (hUp : 0 < U) (hN : 1 ≤ N)
    (hf : f ∈ particles (Tor d L) N) (hn : ‖f‖ = 1) (hE : (torus d L U hU).H f = ((torus d L U hU).E N : ℂ) • f) {μ : ℝ}
    (hμ1 : (torus d L U hU).E N - (torus d L U hU).E (N - 1) ≤ μ) (hμ2 : μ ≤ (torus d L U hU).E (N + 1) - (torus d L U hU).E N)
    {q : Tor d L} (hq : q ≠ 0) (x : Tor d L) (j : Fin d) :
    eps q * ‖ak 0 f‖ ^ 2 * (2 * ‖ak q f‖ ^ 2 + 1) ^ 2 ≤ (⟪cF x f, cF (x + ev j) f⟫_ℂ).re * (L : ℝ) ^ d *
      ((eps q + 2 * U * (N / (L : ℝ) ^ d) - 2 * d - μ)
        + (‖ak q f‖ ^ 2 + 1) * ((eps (0 : Tor d L) + 2 * U * (N / (L : ℝ) ^ d) - 2 * d - μ) / ‖ak 0 f‖ ^ 2)) := by
  obtain ⟨ψ, hψ⟩ := (torus d L U hU).exists_gs N
  obtain ⟨r, hr, rfl⟩ := BH.gs_phase _ hψ hf hn hE
  have h := infrared hUp hN hψ hμ1 hμ2 hq x j
  have h1 : conj r * r = 1 := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hr]; norm_num
  rw [map_smul, map_smul, map_smul, map_smul, norm_smul, norm_smul, hr, one_mul, one_mul, inner_smul_left, inner_smul_right, ← mul_assoc, h1,
    one_mul, ← Vol_eq]
  exact h

end BoseHubbard
