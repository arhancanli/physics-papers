/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HardCore.Main
import HardCore.Sanity

/-!
# The theorem with the usual definitions

Part 1 uses Mathlib only. Matrices in the basis of the occupation numbers `n : Λ → {0, 1}`; the Hamiltonian is a sum over the edges of the graph of the cubic lattice;
a ground state is a normalised eigenvector of the particle number and of `H` with the lowest eigenvalue in that sector; the condensate is the LARGEST EIGENVALUE of the
one-particle density matrix `⟨a*_x a_y⟩`. The file proves that `Statement.lean` says the same (`ground_iff`, `cond_largest`) and states the theorems for these definitions
(`condensation`, `dilute`, `thermodynamic`). At the end: the theorem is not empty (`not_empty`), and two changed statements are false (`three_false`, `no_hopping_false`).

This file was written by an AI system that had not taken part in the proof, while it checked the proof. Only its name, this comment and the name of the namespace were changed.
-/

open Finset Matrix
open scoped ComplexConjugate InnerProductSpace

namespace Textbook

/-! ### 1. Definitions -/
section defs
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- `⟨m| a_x |n⟩ = 1` if `n_x = 1` and `m` is `n` with `n_x` replaced by `0`; otherwise `0`. -/
noncomputable def b (x : Λ) : Matrix (Λ → Bool) (Λ → Bool) ℂ := Matrix.of fun m n => if n x = true ∧ m = Function.update n x false then 1 else 0
/-- The number of particles. -/
noncomputable def Num : Matrix (Λ → Bool) (Λ → Bool) ℂ := ∑ x : Λ, (b x)ᴴ * b x
/-- Hopping over the edges of a graph, every edge once. -/
noncomputable def Hop (G : SimpleGraph Λ) [Fintype G.edgeSet] : Matrix (Λ → Bool) (Λ → Bool) ℂ :=
  -∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun x y => (b x)ᴴ * b y + (b y)ᴴ * b x, fun _ _ => add_comm _ _⟩ e

/-- Normalised, `N` particles, eigenvector of `H` with the lowest eigenvalue that occurs for `N` particles. -/
structure GroundState (H : Matrix (Λ → Bool) (Λ → Bool) ℂ) (N : ℕ) (ψ : (Λ → Bool) → ℂ) : Prop where
  normalised : star ψ ⬝ᵥ ψ = 1
  number : Num *ᵥ ψ = (N : ℂ) • ψ
  lowest : ∃ E : ℝ, H *ᵥ ψ = (E : ℂ) • ψ ∧
    ∀ (e : ℝ) (φ : (Λ → Bool) → ℂ), φ ≠ 0 → Num *ᵥ φ = (N : ℂ) • φ → H *ᵥ φ = (e : ℂ) • φ → E ≤ e

/-- The one-particle density matrix. -/
noncomputable def dm (ψ : (Λ → Bool) → ℂ) : Matrix Λ Λ ℂ := Matrix.of fun x y => star ψ ⬝ᵥ (((b x)ᴴ * b y) *ᵥ ψ)
/-- `l` is the largest eigenvalue of `A`. -/
def IsLargest (A : Matrix Λ Λ ℂ) (l : ℝ) : Prop := IsGreatest {e : ℝ | ∃ v : Λ → ℂ, v ≠ 0 ∧ A *ᵥ v = (e : ℂ) • v} l
end defs

/-- The cubic lattice with period `L`: `x` and `y` are different, agree in two coordinates and differ by one in the third. -/
def cubic (L : ℕ) : SimpleGraph (Fin 3 → ZMod L) :=
  SimpleGraph.fromRel fun x y => ∃ j, y j - x j = 1 ∧ ∀ i, i ≠ j → x i = y i

/-! ### 2. The operators -/
section ops
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

theorem b_act (x : Λ) (f : (Λ → Bool) → ℂ) (m : Λ → Bool) : (b x *ᵥ f) m = if m x = true then 0 else f (Function.update m x true) := by
  simp only [mulVec, dotProduct, b, of_apply]
  by_cases h : m x = true
  · rw [if_pos h]
    refine sum_eq_zero fun n _ => ?_
    rw [if_neg, zero_mul]
    rintro ⟨-, h2⟩
    rw [h2, Function.update_self] at h; exact absurd h (by decide)
  · rw [if_neg h, sum_eq_single (Function.update m x true)]
    · rw [if_pos, one_mul]
      refine ⟨Function.update_self .., ?_⟩
      rw [Function.update_idem, ← Bool.eq_false_iff.mpr h, Function.update_eq_self]
    · intro n _ hn
      rw [if_neg, zero_mul]
      rintro ⟨h1, h2⟩
      apply hn
      rw [h2, Function.update_idem, ← h1, Function.update_eq_self]
    · simp

theorem bH_act (x : Λ) (f : (Λ → Bool) → ℂ) (m : Λ → Bool) : ((b x)ᴴ *ᵥ f) m = if m x = true then f (Function.update m x false) else 0 := by
  simp only [mulVec, dotProduct, b, conjTranspose_apply, of_apply]
  by_cases h : m x = true
  · rw [if_pos h, sum_eq_single (Function.update m x false)]
    · simp [h]
    · intro n _ hn; simp [h, hn]
    · simp
  · rw [if_neg h]
    exact sum_eq_zero fun n _ => by simp [h]

theorem ext_vec {A B : Matrix (Λ → Bool) (Λ → Bool) ℂ} (h : ∀ f, A *ᵥ f = B *ᵥ f) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa using this

/-! The hard-core algebra. -/
theorem alg_sq (x : Λ) : b x * b x = 0 := ext_vec fun f => funext fun m => by
  rw [← mulVec_mulVec, b_act, zero_mulVec]
  split_ifs with h
  · rfl
  · rw [b_act, if_pos (Function.update_self ..)]; rfl
theorem alg_anti (x : Λ) : b x * (b x)ᴴ + (b x)ᴴ * b x = 1 := ext_vec fun f => funext fun m => by
  rw [add_mulVec, Pi.add_apply, ← mulVec_mulVec, ← mulVec_mulVec, b_act, bH_act, bH_act, one_mulVec]
  by_cases h : m x = true
  · rw [if_pos h, if_pos h, b_act, Function.update_self, if_neg (by decide), Function.update_idem, ← h, Function.update_eq_self, zero_add]
  · rw [if_neg h, if_neg h, Function.update_self, if_pos rfl, Function.update_idem, ← Bool.eq_false_iff.mpr h, Function.update_eq_self, add_zero]
theorem alg_comm {x y : Λ} (h : x ≠ y) : b x * b y = b y * b x := ext_vec fun f => funext fun m => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, b_act, b_act, b_act, b_act, Function.update_of_ne h.symm, Function.update_of_ne h, Function.update_comm h]
  split_ifs <;> rfl
theorem alg_comm' {x y : Λ} (h : x ≠ y) : b x * (b y)ᴴ = (b y)ᴴ * b x := ext_vec fun f => funext fun m => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, b_act, bH_act, bH_act, b_act, Function.update_of_ne h.symm, Function.update_of_ne h, Function.update_comm h]
  split_ifs <;> rfl

/-! ### 3. Translation to `Statement.lean` -/

/-- A set of occupied sites as occupation numbers. -/
def χ : Finset Λ ≃ (Λ → Bool) where
  toFun s := fun x => decide (x ∈ s)
  invFun m := univ.filter fun x => m x = true
  left_inv s := by ext x; simp
  right_inv m := by funext x; simp
theorem χ_ap (s : Finset Λ) (x : Λ) : (χ s x = true) = (x ∈ s) := by simp [χ]
theorem χ_ins (s : Finset Λ) (x : Λ) : Function.update (χ s) x true = χ (insert x s) := funext fun z => by
  by_cases h : z = x
  · subst h; simp [χ]
  · simp [χ, h]
theorem χ_era (s : Finset Λ) (x : Λ) : Function.update (χ s) x false = χ (s.erase x) := funext fun z => by
  by_cases h : z = x
  · subst h; simp [χ]
  · simp [χ, h]

/-- The same state as a function on finite sets. -/
def T (f : (Λ → Bool) → ℂ) : Finset Λ → ℂ := fun s => f (χ s)
/-- The inverse of `T`. -/
def T' (g : Finset Λ → ℂ) : (Λ → Bool) → ℂ := fun m => g (χ.symm m)
theorem T_T' (g : Finset Λ → ℂ) : T (T' g) = g := funext fun s => by simp [T, T']
theorem T_inj {f g : (Λ → Bool) → ℂ} (h : T f = T g) : f = g := funext fun m => by
  have := congrFun h (χ.symm m); simpa [T] using this
theorem T_ann (x : Λ) (f : (Λ → Bool) → ℂ) : T (b x *ᵥ f) = HardCore.ann x (T f) := funext fun s => by
  rw [T, b_act, χ_ins]; simp only [χ_ap]; rfl
theorem T_cre (x : Λ) (f : (Λ → Bool) → ℂ) : T ((b x)ᴴ *ᵥ f) = HardCore.cre x (T f) := funext fun s => by
  rw [T, bH_act, χ_era]; simp only [χ_ap]; rfl
theorem T_hop (x y : Λ) (f : (Λ → Bool) → ℂ) : T (((b x)ᴴ * b y) *ᵥ f) = HardCore.cre x (HardCore.ann y (T f)) := by
  rw [← mulVec_mulVec, T_cre, T_ann]
theorem T_ip (f g : (Λ → Bool) → ℂ) : HardCore.ip (T f) (T g) = star f ⬝ᵥ g := Equiv.sum_comp χ fun m => star (f m) * g m
theorem T_smul (c : ℂ) (f : (Λ → Bool) → ℂ) : T (c • f) = c • T f := rfl
theorem T_ne {f : (Λ → Bool) → ℂ} (h : f ≠ 0) : T f ≠ 0 := fun h' => h (T_inj h')

theorem T_num (f : (Λ → Bool) → ℂ) (s : Finset Λ) : T (Num *ᵥ f) s = (#s : ℂ) * T f s := by
  have e : ∀ x : Λ, (((b x)ᴴ * b x) *ᵥ f) (χ s) = if x ∈ s then T f s else 0 := fun x => by
    have := congrFun (T_hop x x f) s
    rw [T] at this
    rw [this]
    simp only [HardCore.cre, HardCore.ann]
    split_ifs with h h'
    · exact absurd h' (notMem_erase x s)
    · rw [insert_erase h]
    · rfl
  rw [T, Num, sum_mulVec, Finset.sum_apply]
  simp only [e]
  rw [← sum_filter, sum_const, nsmul_eq_mul]; simp
theorem number_iff (N : ℕ) (f : (Λ → Bool) → ℂ) : Num *ᵥ f = (N : ℂ) • f ↔ HardCore.Has N (T f) := by
  constructor
  · intro h s hs
    have h1 := T_num f s
    rw [h, T_smul, Pi.smul_apply, smul_eq_mul] at h1
    exact_mod_cast (mul_right_cancel₀ hs h1).symm
  · intro h
    refine T_inj (funext fun s => ?_)
    rw [T_num, T_smul, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : T f s = 0
    · rw [h0]; simp
    · rw [h s h0]

/-- Sum over the edges and sum over ordered pairs. -/
theorem edge_sum {M : Type*} [AddCommGroup M] (G : SimpleGraph Λ) [Fintype G.edgeSet] [DecidableRel G.Adj] (F : Λ → Λ → M) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun x y => F x y + F y x, fun _ _ => add_comm _ _⟩ e = ∑ x, ∑ y, if G.Adj x y then F x y else 0 := by
  have h1 : ∑ x, ∑ y, (if G.Adj x y then F x y else 0) = ∑ p ∈ (univ : Finset (Λ × Λ)).filter (fun p => G.Adj p.1 p.2), F p.1 p.2 := by
    rw [sum_filter, Fintype.sum_prod_type]
  rw [h1, ← sum_fiberwise_of_maps_to (t := G.edgeFinset) (g := fun p : Λ × Λ => s(p.1, p.2)) (fun p hp => by
    rw [SimpleGraph.mem_edgeFinset]; exact (mem_filter.mp hp).2)]
  refine sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : G.Adj x y := by rwa [SimpleGraph.mem_edgeFinset] at he
    have h2 : ((univ : Finset (Λ × Λ)).filter fun p => G.Adj p.1 p.2).filter (fun p => s(p.1, p.2) = s(x, y)) = {(x, y), (y, x)} := by
      ext ⟨u, v⟩
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · exact fun h => h.2
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hxy, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hxy.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [h2, sum_pair (fun h => hxy.ne (Prod.mk.inj h).1)]
    rfl
end ops

section torus
variable {L : ℕ} [NeZero L]
open HardCore BoseHubbard Classical

theorem adj_iff (hL : 3 ≤ L) (x y : Site L) : (cubic L).Adj x y ↔ Nbr x y := by
  have key : ∀ u v : Site L, (∃ j, v j - u j = 1 ∧ ∀ i, i ≠ j → u i = v i) ↔ ∃ j : Fin 3, v = u + Pi.single j 1 := fun u v => by
    refine exists_congr fun j => ⟨fun ⟨h1, h2⟩ => funext fun i => ?_, fun h => ⟨by rw [h]; simp, fun i hi => by rw [h]; simp [hi]⟩⟩
    by_cases hi : i = j
    · subst hi; rw [Pi.add_apply, Pi.single_eq_same, ← h1]; ring
    · rw [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero, h2 i hi]
  rw [cubic, SimpleGraph.fromRel_adj, key, key, ← exists_or]
  exact ⟨fun h => h.2, fun h => ⟨nbr_ne hL h, h⟩⟩

/-- The Hamiltonian of `Statement.lean` is the sum over the edges of the cubic lattice. -/
theorem T_ham (hL : 3 ≤ L) (f : (Site L → Bool) → ℂ) : T (Hop (cubic L) *ᵥ f) = HardCore.Ham (T f) := funext fun s => by
  have h1 := edge_sum (cubic L) fun x y : Site L => (b x)ᴴ * b y
  rw [Hop, h1, T, neg_mulVec, Pi.neg_apply, HardCore.Ham, sum_mulVec, Finset.sum_apply]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mulVec, Finset.sum_apply]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : Nbr x y
  · rw [if_pos h, if_pos ((adj_iff hL x y).mpr h)]; exact congrFun (T_hop x y f) s
  · rw [if_neg h, if_neg fun h' => h ((adj_iff hL x y).mp h'), zero_mulVec]; rfl

theorem mem_hs {N : ℕ} {f : Finset (Site L) → ℂ} : Has N f ↔ vec f ∈ hs (Tor 3 L) N :=
  ⟨fun h s hs => by_contra fun h0 => hs (h s h0), fun h s hs => by_contra fun h0 => hs (h s h0)⟩

/-- Eigenvectors of the matrix and of the library's operator. -/
theorem eig_iff (hL : 3 ≤ L) (e : ℝ) (f : (Site L → Bool) → ℂ) : Hop (cubic L) *ᵥ f = (e : ℂ) • f ↔ (xy hL).H (vec (T f)) = (e : ℂ) • vec (T f) := by
  rw [← ham_vec hL, ← T_ham hL]
  constructor
  · intro h; rw [h, T_smul]; rfl
  · intro h
    refine T_inj (funext fun s => ?_)
    exact congrArg (fun g : Hc (Tor 3 L) => g s) h

theorem unit_iff (f : (Site L → Bool) → ℂ) : star f ⬝ᵥ f = 1 ↔ ‖vec (T f)‖ = 1 := by
  rw [← T_ip, ip_vec, hc_self]
  constructor
  · intro h
    have h2 : ‖vec (T f)‖ ^ 2 = 1 := by exact_mod_cast h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  · intro h; rw [h]; norm_num

/-- **The ground states are the same.** -/
theorem ground_iff (hL : 3 ≤ L) {N : ℕ} (hN : N ≤ L ^ 3) (ψ : (Site L → Bool) → ℂ) : GroundState (Hop (cubic L)) N ψ ↔ IsGround N (T ψ) := by
  have hN' : N ≤ Fintype.card (Tor 3 L) := by rwa [card_tor]
  constructor
  · rintro ⟨h1, h2, E, h3, h4⟩
    refine ⟨(number_iff N ψ).mp h2, by rw [T_ip]; exact h1, fun f hf hf1 => ?_⟩
    obtain ⟨φ, m, n, e⟩ := (xy hL).E_least hN'
    have a : E ≤ (xy hL).E N := by
      have hv : vec (T (T' fun s => φ s)) = φ := by rw [T_T']; rfl
      refine h4 _ (T' fun s => φ s) (fun h0 => n ?_) ((number_iff N _).mpr (mem_hs.mpr (by rw [hv]; exact m))) ((eig_iff hL _ _).mpr (by rw [hv]; exact e))
      rw [← hv, h0]; rfl
    have c := en_eig ((eig_iff hL E ψ).mp h3)
    rw [(unit_iff ψ).mp h1] at c
    have d := (xy hL).E_le hN' (vec f) (mem_hs.mp hf)
    have hf2 : ‖vec f‖ = 1 := by have := (unit_iff (T' f)).mp (by rw [← T_ip, T_T']; exact hf1); rwa [T_T'] at this
    rw [hf2] at d
    rw [ip_vec, ip_vec, ham_vec hL, ham_vec hL]
    show en (xy hL).H (vec (T ψ)) ≤ en (xy hL).H (vec f)
    rw [c]; linarith
  · intro h
    have h1 : star ψ ⬝ᵥ ψ = 1 := by rw [← T_ip]; exact h.norm
    have hn := (unit_iff ψ).mp h1
    obtain ⟨φ, m, n, e⟩ := (xy hL).E_least hN'
    have hφ := norm_pos_iff.mpr n
    have e2 : en (xy hL).H (vec (T ψ)) ≤ (xy hL).E N := by
      let g : Hc (Tor 3 L) := ((‖φ‖⁻¹ : ℝ) : ℂ) • φ
      have g1 : ‖g‖ = 1 := by rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hφ.ne']
      have g2 : (xy hL).H g = ((xy hL).E N : ℂ) • g := by rw [map_smul, e, smul_comm]
      have g3 := h.least (fun s => g s) (mem_hs.mpr ((hs (Tor 3 L) N).smul_mem _ m)) (by
        rw [ip_vec]; show ⟪g, g⟫_ℂ = 1; rw [hc_self, g1]; norm_num)
      rw [ip_vec, ip_vec, ham_vec hL, ham_vec hL] at g3
      have g4 := en_eig g2
      rw [g1] at g4
      have g5 : en (xy hL).H (vec (T ψ)) ≤ en (xy hL).H g := g3
      rw [g4] at g5; linarith
    refine ⟨h1, (number_iff N ψ).mpr h.has, (xy hL).E N, (eig_iff hL _ ψ).mpr
      (((xy hL).inv N).eig_of_min ((xy hL).E_le hN') (mem_hs.mp h.has) (by rw [hn]; linarith)), fun e' f h0 hf he => ?_⟩
    have k := (xy hL).E_le hN' (vec (T f)) (mem_hs.mp ((number_iff N f).mp hf))
    rw [en_eig ((eig_iff hL e' f).mp he)] at k
    have k0 : 0 < ‖vec (T f)‖ := norm_pos_iff.mpr fun h' => T_ne h0 (funext fun s => congrArg (fun g : Hc (Tor 3 L) => g s) h')
    exact le_of_mul_le_mul_right k (by positivity)

/-! ### 4. The condensate -/

/-- A matrix with entries `≥ 0` and all row sums `R` has the largest eigenvalue `R`. -/
theorem largest_of_rows {Λ : Type*} [Fintype Λ] [Nonempty Λ] (A : Matrix Λ Λ ℂ) (R : ℝ) (h0 : ∀ x y, A x y = ((A x y).re : ℂ) ∧ 0 ≤ (A x y).re)
    (hR : ∀ x, ∑ y, (A x y).re = R) : IsLargest A R := by
  constructor
  · refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h (Classical.arbitrary Λ)), funext fun x => ?_⟩
    simp only [mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
    rw [← hR x]; push_cast; exact sum_congr rfl fun y _ => (h0 x y).1
  · rintro e ⟨v, hv, h⟩
    obtain ⟨x, hx⟩ := Finite.exists_max fun x => ‖v x‖
    have p : 0 < ‖v x‖ := by
      obtain ⟨z, hz⟩ := Function.ne_iff.mp hv
      exact (norm_pos_iff.mpr hz).trans_le (hx z)
    have h1 := congrFun h x
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : ‖∑ y, A x y * v y‖ ≤ ∑ y, (A x y).re * ‖v x‖ := (norm_sum_le _ _).trans (sum_le_sum fun y _ => by
      rw [norm_mul, (h0 x y).1, Complex.norm_real, Real.norm_of_nonneg (h0 x y).2, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_left (hx y) (h0 x y).2)
    rw [h1, norm_mul, Complex.norm_real, ← sum_mul, hR x] at h2
    exact (le_abs_self e).trans (le_of_mul_le_mul_right h2 p)

/-- **For a ground state `cond` is the largest eigenvalue of the one-particle density matrix, divided by the volume.** -/
theorem cond_largest (hL : 3 ≤ L) {N : ℕ} (hN : N ≤ L ^ 3) {ψ : (Site L → Bool) → ℂ} (h : GroundState (Hop (cubic L)) N ψ) :
    IsLargest (dm ψ) ((L : ℝ) ^ 3 * cond (T ψ)) := by
  haveI : Nonempty (Tor 3 L) := ⟨0⟩
  have hN' : N ≤ Fintype.card (Tor 3 L) := by rwa [card_tor]
  obtain ⟨φ, -, -, -, -, hφ, -⟩ := (xy hL).limit hN'
  have h' := (ground_iff hL hN ψ).mp h
  obtain ⟨h1, h2, E, h3, h4⟩ := (ground_iff hL hN ψ).mpr h'
  have eg : (xy hL).H (vec (T ψ)) = ((xy hL).E N : ℂ) • vec (T ψ) := by
    have a := (eig_iff hL E ψ).mp h3
    have hv : vec (T (T' fun s => φ s)) = φ := by rw [T_T']; rfl
    have n0 : φ ≠ 0 := norm_ne_zero_iff.mp (by rw [hφ.norm]; exact one_ne_zero)
    have a1 : E ≤ (xy hL).E N := h4 _ (T' fun s => φ s) (fun h0 => n0 (by rw [← hv, h0]; rfl))
      ((number_iff N _).mpr (mem_hs.mpr (by rw [hv]; exact hφ.mem))) ((eig_iff hL _ _).mpr (by rw [hv]; exact hφ.eig))
    have a2 := (xy hL).E_le hN' _ (mem_hs.mp h'.has)
    rw [en_eig a, (unit_iff ψ).mp h1] at a2
    rw [a, le_antisymm a1 (by linarith)]
  obtain ⟨r, hr1, hr2⟩ := (xy hL).gs_phase hN' hφ (mem_hs.mp h'.has) ((unit_iff ψ).mp h1) eg
  have r1 : conj r * r = 1 := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hr1]; norm_num
  have hop : ∀ x y : Site L, ip (T ψ) (cre x (ann y (T ψ))) = ⟪cB x φ, cB y φ⟫_ℂ := fun x y => by
    rw [ip_vec, hop_vec, ← hadj', hr2, map_smul, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, r1, one_mul]
  have g : ∀ x y : Site L, dm ψ x y = ⟪cB x φ, cB y φ⟫_ℂ := fun x y => by rw [← hop, ← T_hop, T_ip]; rfl
  have rows : ∀ x : Site L, ∑ y, (dm ψ x y).re = ∑ y, (⟪cB (0 : Tor 3 L) φ, cB y φ⟫_ℂ).re := fun x => by
    refine (Equiv.sum_comp (Equiv.addRight x) fun y => (dm ψ x y).re).symm.trans (sum_congr rfl fun y _ => ?_)
    have := inv_c hN' hφ x 0 y
    rw [zero_add] at this
    rw [g, Equiv.coe_addRight, this]
  have hV := Lp3 (L := L)
  have total : (L : ℝ) ^ 3 * cond (T ψ) = ∑ y, (⟪cB (0 : Tor 3 L) φ, cB y φ⟫_ℂ).re := by
    have e : (∑ x, ∑ y, ip (T ψ) (cre x (ann y (T ψ)))).re = (L : ℝ) ^ 3 * ∑ y, (⟪cB (0 : Tor 3 L) φ, cB y φ⟫_ℂ).re := by
      rw [Complex.re_sum]
      simp only [Complex.re_sum, hop, ← g, rows]
      rw [sum_const, card_univ, card_site, nsmul_eq_mul]; push_cast; ring
    rw [HardCore.cond, e]; field_simp
  rw [total]
  refine largest_of_rows _ _ (fun x y => ?_) rows
  rw [g]
  obtain ⟨i, r⟩ := A_real hN' hφ x y
  exact ⟨Complex.ext rfl (by rw [i, Complex.ofReal_im]), r⟩

/-! ### 5. The theorems for the textbook definitions -/

/-- The hypothesis forces `L ≥ 200000`: boxes with double bonds or self-neighbours (`L = 1, 2`) never occur. -/
theorem box {L N : ℕ} [NeZero L] (hR : 10 ^ 10 ≤ (L : ℝ) ^ 2 * ((N : ℝ) / (L : ℝ) ^ 3 * (1 - N / (L : ℝ) ^ 3))) : 200000 ≤ L ∧ 0 < N ∧ N < L ^ 3 := by
  have hV := Lp3 (L := L)
  set ρ := (N : ℝ) / (L : ℝ) ^ 3 with hρ
  have h4 : ρ * (1 - ρ) ≤ 1 / 4 := by nlinarith [sq_nonneg (ρ - 1 / 2)]
  have h5 : (200000 : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (L : ℝ))]
  have h6 : (200000 : ℝ) ≤ L := (sq_le_sq₀ (by norm_num) (Nat.cast_nonneg _)).mp h5
  have h0 : 0 < ρ * (1 - ρ) := by
    by_contra hc
    nlinarith [mul_nonneg (sq_nonneg (L : ℝ)) (neg_nonneg.mpr (not_lt.mp hc))]
  have hρ0 : 0 ≤ ρ := by positivity
  refine ⟨by exact_mod_cast h6, Nat.pos_of_ne_zero fun h => ?_, ?_⟩
  · rw [hρ, h] at h0; simp at h0
  · have : ρ < 1 := by nlinarith
    rw [hρ, div_lt_one hV] at this; exact_mod_cast this

/-- **Condensation.** Every ground state of `N` hard-core bosons on the cubic lattice: the largest eigenvalue `l` of the one-particle density matrix satisfies
`l / V ≥ ρ (1 - ρ) / 100` if `L² ρ (1 - ρ) ≥ 10¹⁰`. -/
theorem condensation (L N : ℕ) [NeZero L] (hR : 10 ^ 10 ≤ (L : ℝ) ^ 2 * ((N : ℝ) / (L : ℝ) ^ 3 * (1 - N / (L : ℝ) ^ 3)))
    (ψ : (Site L → Bool) → ℂ) (h : GroundState (Hop (cubic L)) N ψ) :
    ∃ l : ℝ, IsLargest (dm ψ) l ∧ 1 / 100 * ((N : ℝ) / (L : ℝ) ^ 3 * (1 - N / (L : ℝ) ^ 3)) ≤ l / (L : ℝ) ^ 3 := by
  obtain ⟨h1, -, h2⟩ := box hR
  refine ⟨_, cond_largest (by omega) h2.le h, ?_⟩
  rw [mul_div_cancel_left₀ _ (Lp3 (L := L)).ne']
  exact HardCore.condensation L N hR _ ((ground_iff (by omega) h2.le ψ).mp h)

/-- **Small densities.** -/
theorem dilute (L N : ℕ) [NeZero L] (h1 : 2 * 10 ^ 10 * L ≤ N) (h2 : 2 * N ≤ L ^ 3) (ψ : (Site L → Bool) → ℂ) (h : GroundState (Hop (cubic L)) N ψ) :
    ∃ l : ℝ, IsLargest (dm ψ) l ∧ 1 / 200 * ((N : ℝ) / (L : ℝ) ^ 3) ≤ l / (L : ℝ) ^ 3 := by
  have hL : 3 ≤ L := by
    by_contra hc
    have h0 := NeZero.pos L
    have h3 : L ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hN : N ≤ L ^ 3 := by omega
  refine ⟨_, cond_largest hL hN h, ?_⟩
  rw [mul_div_cancel_left₀ _ (Lp3 (L := L)).ne']
  exact HardCore.dilute L N h1 h2 _ ((ground_iff hL hN ψ).mp h)

/-- **The thermodynamic limit.** If `L → ∞` and `N / L³ → ρ` with `0 < ρ < 1`, then for every `c < ρ (1 - ρ) / 100` and all large boxes the condensate of
every ground state has at least the density `c`. -/
theorem thermodynamic (L N : ℕ → ℕ) [∀ n, NeZero (L n)] (ψ : ∀ n, (Site (L n) → Bool) → ℂ) (h : ∀ n, GroundState (Hop (cubic (L n))) (N n) (ψ n))
    (hL : Filter.Tendsto L .atTop .atTop) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    (hρ : Filter.Tendsto (fun n => (N n : ℝ) / (L n : ℝ) ^ 3) .atTop (nhds ρ)) {c : ℝ} (hc : c < ρ * (1 - ρ) / 100) :
    ∀ᶠ n in .atTop, ∃ l : ℝ, IsLargest (dm (ψ n)) l ∧ c ≤ l / (L n : ℝ) ^ 3 := by
  have p : 0 < ρ * (1 - ρ) := mul_pos h0 (by linarith)
  have t : Filter.Tendsto (fun n => (N n : ℝ) / (L n : ℝ) ^ 3 * (1 - (N n : ℝ) / (L n : ℝ) ^ 3)) .atTop (nhds (ρ * (1 - ρ))) := hρ.mul (tendsto_const_nhds.sub hρ)
  have a1 := t.eventually (lt_mem_nhds (show max (100 * c) (ρ * (1 - ρ) / 2) < ρ * (1 - ρ) from max_lt (by linarith) (by linarith)))
  obtain ⟨K, hK⟩ := exists_nat_ge (10 ^ 10 / (ρ * (1 - ρ) / 2))
  filter_upwards [a1, hL.eventually_ge_atTop (K + 1)] with n b1 b2
  have b3 := (le_max_left _ _).trans b1.le
  have b4 := (le_max_right _ _).trans b1.le
  have b5 : (K : ℝ) + 1 ≤ L n := by exact_mod_cast b2
  have b6 : (L n : ℝ) ≤ (L n : ℝ) ^ 2 := by nlinarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  rw [div_le_iff₀ (by linarith)] at hK
  obtain ⟨l, hl, hl2⟩ := condensation (L n) (N n) (hK.trans (mul_le_mul (by linarith) b4 (by linarith) (sq_nonneg _))) (ψ n) (h n)
  exact ⟨l, hl, by linarith⟩

/-! ### 6. Controls -/

/-- The theorem is not empty: at `L = 200000` and half filling the hypothesis holds (with equality) and there is a ground state. -/
theorem not_empty : ∃ (L N : ℕ) (_ : NeZero L), 10 ^ 10 ≤ (L : ℝ) ^ 2 * ((N : ℝ) / (L : ℝ) ^ 3 * (1 - N / (L : ℝ) ^ 3)) ∧
    ∃ ψ : (Site L → Bool) → ℂ, GroundState (Hop (cubic L)) N ψ := by
  haveI : NeZero 200000 := ⟨by norm_num⟩
  refine ⟨200000, 4000000000000000, inferInstance, by norm_num, ?_⟩
  obtain ⟨φ, hφ⟩ := exists_ground (L := 200000) (N := 4000000000000000) (by norm_num) (by norm_num)
  exact ⟨T' φ, (ground_iff (by norm_num) (by norm_num) _).mpr (by rw [T_T']; exact hφ)⟩

/-- The statement with the constant `3` instead of `1/100` is false. -/
theorem three_false : ¬ ∀ (L : ℕ) [NeZero L] (N : ℕ), 10 ^ 10 ≤ (L : ℝ) ^ 2 * ((N : ℝ) / (L : ℝ) ^ 3 * (1 - N / (L : ℝ) ^ 3)) →
    ∀ ψ : Finset (Site L) → ℂ, IsGround N ψ → 3 * ((N : ℝ) / (L : ℝ) ^ 3 * (1 - N / (L : ℝ) ^ 3)) ≤ cond ψ := by
  intro h
  have : NeZero 200000 := ⟨by norm_num⟩
  obtain ⟨φ, hφ⟩ := exists_ground (L := 200000) (N := 4000000000000000) (by norm_num) (by norm_num)
  have h1 := (h 200000 4000000000000000 (by norm_num) φ hφ).trans (cond_le hφ.has hφ.norm)
  norm_num at h1

/-- The state with bosons at the places `t`: a ground state for the Hamiltonian `0`. -/
theorem product_ground (t : Finset (Site L)) : GroundState 0 #t (T' (Pi.single t 1)) := by
  refine ⟨by rw [← T_ip, T_T', single_ip]; simp, (number_iff _ _).mpr (by rw [T_T']; exact single_has t), 0, by simp, fun e φ h0 _ h2 => ?_⟩
  rw [zero_mulVec] at h2
  have := (smul_eq_zero.mp h2.symm).resolve_right h0
  exact (Complex.ofReal_eq_zero.mp this).ge
theorem product_dm (t : Finset (Site L)) (x y : Site L) : dm (T' (Pi.single t 1)) x y = if x = y then (if x ∈ t then 1 else 0) else 0 := by
  have : dm (T' (Pi.single t 1)) x y = ip (T (T' (Pi.single t 1))) (cre x (ann y (T (T' (Pi.single t 1))))) := by rw [← T_hop, T_ip]; rfl
  rw [this, T_T', single_ip]
  simp only [cre, ann]
  by_cases hx : x ∈ t
  · by_cases hxy : x = y
    · subst hxy; simp [insert_erase hx, hx]
    · have h3 : insert y (t.erase x) ≠ t := fun h => by have := h ▸ hx; simp [hxy] at this
      simp [hx, hxy, h3]
  · simp [hx]
/-- Its one-particle density matrix has the largest eigenvalue 1: no condensate. -/
theorem product_largest {t : Finset (Site L)} (ht : t.Nonempty) : IsLargest (dm (T' (Pi.single t 1))) 1 := by
  obtain ⟨x0, hx0⟩ := ht
  constructor
  · refine ⟨Pi.single x0 1, by simp, funext fun x => ?_⟩
    rw [mulVec_single_one]
    show dm (T' (Pi.single t 1)) x x0 = _
    rw [product_dm]
    by_cases hx : x = x0
    · subst hx; simp [hx0]
    · simp [hx]
  · rintro e ⟨v, hv, h2⟩
    obtain ⟨z, hz⟩ := Function.ne_iff.mp hv
    have h3 := congrFun h2 z
    simp only [mulVec, dotProduct, product_dm, ite_mul, zero_mul, one_mul, sum_ite_eq, mem_univ, ite_true, Pi.smul_apply, smul_eq_mul] at h3
    split_ifs at h3
    · have h4 : (1 : ℂ) = e := mul_right_cancel₀ hz ((one_mul _).trans h3)
      exact (Complex.ofReal_eq_one.mp h4.symm).le
    · exact (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h3.symm).resolve_right hz)).le.trans zero_le_one

/-- Without hopping the statement is false, already with the constant `1/100` and in one box. -/
theorem no_hopping_false : ¬ ∀ (L N : ℕ) [NeZero L], 10 ^ 10 ≤ (L : ℝ) ^ 2 * ((N : ℝ) / (L : ℝ) ^ 3 * (1 - N / (L : ℝ) ^ 3)) →
    ∀ ψ : (Site L → Bool) → ℂ, GroundState 0 N ψ → ∀ l : ℝ, IsLargest (dm ψ) l → 1 / 100 * ((N : ℝ) / (L : ℝ) ^ 3 * (1 - N / (L : ℝ) ^ 3)) ≤ l / (L : ℝ) ^ 3 := by
  intro h
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 200000 := ⟨_, rfl⟩
  haveI : NeZero k := ⟨by omega⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 4000000000000000 := ⟨_, rfl⟩
  obtain ⟨t, -, ht⟩ := exists_subset_card_eq (s := (univ : Finset (Site k))) (n := n) (by rw [card_univ, card_site, hk, hn]; norm_num)
  have h1 := h k #t (by rw [ht, hk, hn]; norm_num) _ (product_ground t) 1 (product_largest (card_pos.mp (by omega)))
  rw [ht, hk, hn] at h1
  norm_num at h1
end torus
end Textbook
