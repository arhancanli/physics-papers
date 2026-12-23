/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.Positivity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The Bose-Hubbard Hamiltonian on a finite connected graph

`H = -∑_{x,y} t_xy a_x^* a_y + ∑_x (u_x/2) a_x^* a_x^* a_x a_x + ∑_x w_x a_x^* a_x` with a symmetric connected hopping `t ≥ 0`, a repulsion `u ≥ 0`
and any real potential `w`. `E N` is its lowest eigenvalue on the space of `N` bosons. Proved here: `E N` is attained, a ground state has no zero
amplitude, the ground state is unique up to a factor, and it can be chosen with strictly positive amplitudes.
-/

namespace BoseHubbard
open Finset
open scoped ComplexConjugate InnerProductSpace

/-- `-∑_{x,y} t_xy d_x c_y + ∑_x (u_x/2) d_x d_x c_x c_x + ∑_x w_x d_x c_x` (sum over ordered pairs). -/
noncomputable def Ham {Λ A : Type*} [Fintype Λ] [Ring A] [Algebra ℂ A] (t : Λ → Λ → ℝ) (u w : Λ → ℝ) (c d : Λ → A) : A :=
  -(∑ x, ∑ y, (t x y : ℂ) • (d x * c y)) + ∑ x, ((u x / 2 : ℝ) : ℂ) • (d x * d x * c x * c x)
    + ∑ x, (w x : ℂ) • (d x * c x)

/-- The data of a Bose-Hubbard model on the finite set `Λ`: hopping `t ≥ 0`, symmetric and connected, on-site repulsion `u ≥ 0`,
and a site potential `w`. -/
structure BH (Λ : Type*) where
  t : Λ → Λ → ℝ
  u : Λ → ℝ
  w : Λ → ℝ
  t_symm : ∀ x y, t x y = t y x
  t_nonneg : ∀ x y, 0 ≤ t x y
  u_nonneg : ∀ x, 0 ≤ u x
  conn : ∀ x y, Relation.ReflTransGen (fun a b => 0 < t a b) x y

/-- The model of the paper on a connected graph: `H = -∑_{⟨xy⟩} (a_x^* a_y + a_y^* a_x) + (U/2) ∑_x n_x (n_x - 1) + ∑_x w_x n_x`. -/
noncomputable def BH.ofGraph {Λ : Type*} (G : SimpleGraph Λ) (hG : G.Connected) (U : ℝ) (hU : 0 ≤ U) (w : Λ → ℝ) : BH Λ := by
  classical exact
  { t := fun x y => if G.Adj x y then 1 else 0
    u := fun _ => U
    w := w
    t_symm := fun x y => by simp only [G.adj_comm]
    t_nonneg := fun x y => by split_ifs <;> norm_num
    u_nonneg := fun _ => hU
    conn := fun x y => by
      have h := (SimpleGraph.reachable_iff_reflTransGen x y).mp (hG.preconnected x y)
      exact Relation.ReflTransGen.mono (fun a b (hab : G.Adj a b) => by
        show (0 : ℝ) < if G.Adj a b then 1 else 0
        rw [if_pos hab]; norm_num) _ _ h }

section Ham
variable {Λ ι κ : Type*} [Fintype Λ] {t : Λ → Λ → ℝ} {u w : Λ → ℝ}

theorem Ham_int (T : Fock ι →ₗ[ℂ] Fock κ) {c d : Λ → Module.End ℂ (Fock ι)} {c' d' : Λ → Module.End ℂ (Fock κ)}
    (hc : ∀ x f, T (c x f) = c' x (T f)) (hd : ∀ x f, T (d x f) = d' x (T f)) (f : Fock ι) :
    T (Ham t u w c d f) = Ham t u w c' d' (T f) := by
  simp only [Ham, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    map_add, map_neg, map_sum, map_smul, hc, hd]

theorem Ham_sym [Fintype ι] (ht : ∀ x y, t x y = t y x) {c d : Λ → Module.End ℂ (Fock ι)}
    (hd : ∀ x f g, ⟪d x f, g⟫_ℂ = ⟪f, c x g⟫_ℂ) (hc : ∀ x f g, ⟪c x f, g⟫_ℂ = ⟪f, d x g⟫_ℂ) (f g : Fock ι) :
    ⟪Ham t u w c d f, g⟫_ℂ = ⟪f, Ham t u w c d g⟫_ℂ := by
  simp only [Ham, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    hc, hd, Complex.conj_ofReal]
  congr 3
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [ht]

theorem Ham_sh {G : Type*} [AddCommGroup G] {h : (ι →₀ ℕ) →+ G} {g : G} {c d : Λ → Module.End ℂ (Fock ι)}
    (hc : ∀ x, Sh h (-g) (c x)) (hd : ∀ x, Sh h g (d x)) : Sh h 0 (Ham t u w c d) := by
  refine Sh.add (Sh.add (Sh.neg (Sh.sum fun x _ => Sh.sum fun y _ => Sh.smul _ ?_)) (Sh.sum fun x _ => Sh.smul _ ?_))
    (Sh.sum fun x _ => Sh.smul _ ?_)
  · exact ((hd x).mul (hc y)).congr (by abel)
  · exact ((((hd x).mul (hd x)).mul (hc x)).mul (hc x)).congr (by abel)
  · exact ((hd x).mul (hc x)).congr (by abel)
end Ham

section Coef
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem d_mul_self (i : ι) : (dF i * dF i * cF i * cF i : Module.End ℂ (Fock ι)) = (dF i * cF i) * (dF i * cF i) - dF i * cF i := by
  have h := fock_ccr.cd i i (ι := ι)
  rw [if_pos rfl] at h
  have : (dF i * cF i) * (dF i * cF i) = dF i * (cF i * dF i) * (cF i : Module.End ℂ (Fock ι)) := by noncomm_ring
  rw [this, h]; noncomm_ring

theorem co_nn (i : ι) (m) (f : Fock ι) :
    co m ((dF i * dF i * cF i * cF i : Module.End ℂ (Fock ι)) f) = ((m i : ℂ) * ((m i : ℂ) - 1)) * co m f := by
  rw [d_mul_self, LinearMap.sub_apply, map_sub]
  simp only [Module.End.mul_apply, co_n]; ring
end Coef

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (M : BH Λ)

/-- The Hamiltonian on the Fock space of `Λ`. -/
noncomputable def BH.H : Module.End ℂ (Fock Λ) := Ham M.t M.u M.w cF dF

/-- `E_N`: the lowest eigenvalue of `H` on the space of `N` bosons. -/
noncomputable def BH.E (N : ℕ) : ℝ := low M.H (particles Λ N)

theorem ch_one (m : Λ →₀ ℕ) (N : ℕ) : ch (fun _ => (1 : ℤ)) m = N ↔ ∑ i, m i = N := by
  show ∑ i, (m i : ℤ) * 1 = N ↔ _
  rw [← Nat.cast_inj (R := ℤ)]; push_cast; simp

theorem particles_eq (N : ℕ) : particles Λ N = sec {m | ch (fun _ => (1 : ℤ)) m = N} := by
  rw [particles]; congr 1; ext m; exact (ch_one m N).symm

theorem BH.inv (N : ℕ) : Inv M.H (particles Λ N) where
  sym := Ham_sym M.t_symm adj_d adj_c
  inv f hf := by
    rw [particles_eq] at hf ⊢
    refine Sh.mem0 (Ham_sh (g := 1) (fun x => ?_) fun x => ?_) hf
    · exact (sh_c x).congr (by rw [ch_single])
    · exact (sh_d x).congr (by rw [ch_single])
  fin := sec_fin (finite_total N)

theorem particles_ne [Nonempty Λ] (N : ℕ) : ∃ f ∈ particles Λ N, f ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty Λ›
  refine ⟨mon (Finsupp.single x N), fun m hm => ?_, fun h => ?_⟩
  · rw [co_mon, if_neg fun e => hm ?_]
    subst e; simp [Finsupp.single_apply]
  · have := congrArg (co (Finsupp.single x N)) h
    rw [co_mon, if_pos rfl, map_zero] at this; exact one_ne_zero this

/-- `E N` is attained: it is the least eigenvalue. -/
theorem BH.E_least [Nonempty Λ] (N : ℕ) : IsLeast {e : ℝ | ∃ f ∈ particles Λ N, f ≠ 0 ∧ M.H f = (e : ℂ) • f} (M.E N) :=
  ((M.inv N).low_spec (particles_ne N)).1
theorem BH.E_le [Nonempty Λ] (N : ℕ) : ∀ f ∈ particles Λ N, M.E N * ‖f‖ ^ 2 ≤ en M.H f :=
  ((M.inv N).low_spec (particles_ne N)).2

/-- The hopping part, with non-negative amplitudes. -/
noncomputable def BH.hop : Module.End ℂ (Fock Λ) := ∑ x, ∑ y, (M.t x y : ℂ) • (dF x * cF y)

theorem BH.split : Split M.H M.hop fun m => ∑ x, (M.u x / 2 * (m x * (m x - 1)) + M.w x * m x) := fun f m => by
  simp only [BH.H, Ham, BH.hop, LinearMap.add_apply, LinearMap.neg_apply, map_add, map_neg]
  have h1 : co m ((∑ x, ((M.u x / 2 : ℝ) : ℂ) • (dF x * dF x * cF x * cF x) : Module.End ℂ (Fock Λ)) f)
      = ∑ x, ((M.u x / 2 * (m x * (m x - 1)) : ℝ) : ℂ) * co m f := by
    rw [LinearMap.sum_apply, map_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [LinearMap.smul_apply, map_smul, co_nn, smul_eq_mul]; push_cast; ring
  have h2 : co m ((∑ x, (M.w x : ℂ) • (dF x * cF x) : Module.End ℂ (Fock Λ)) f)
      = ∑ x, ((M.w x * m x : ℝ) : ℂ) * co m f := by
    rw [LinearMap.sum_apply, map_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [LinearMap.smul_apply, map_smul, Module.End.mul_apply, co_n, smul_eq_mul]; push_cast; ring
  rw [h1, h2, ← sum_mul, ← sum_mul, sum_add_distrib]; push_cast; ring

theorem maj_dc {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ) (hr : 0 ≤ r) (i j : ι) :
    Maj ((r : ℂ) • (dF i * cF j) : Module.End ℂ (Fock ι)) ((r : ℂ) • (dF i * cF j)) :=
  ((maj_d i).mul (maj_c j)).smul (by rw [Complex.norm_real, Real.norm_of_nonneg hr])

/-- **Perron-Frobenius**: a ground state of `N` bosons has no zero amplitude. -/
theorem BH.ground_ne_zero [Nonempty Λ] {N : ℕ} {f : Fock Λ} (hf : f ∈ particles Λ N) (h0 : f ≠ 0)
    (hE : M.H f = (M.E N : ℂ) • f) (m : Λ →₀ ℕ) (hm : ∑ i, m i = N) : co m f ≠ 0 := by
  have hB : Maj M.hop M.hop := Maj.sum fun x _ => Maj.sum fun y _ => maj_dc _ (M.t_nonneg x y) _ _
  have hz := (zero_of_min (M.inv N) M.split hB (M.E_le N) hf (en_eig hE).le).2
  have step : ∀ a x y, 0 < M.t x y → co (a + Finsupp.single x 1) f = 0 → co (a + Finsupp.single y 1) f = 0 := by
    intro a x y ht hx
    have h1 := hz ((M.t x y : ℂ) • (dF x * cF y))
      (∑ p ∈ (univ ×ˢ univ).erase (x, y), (M.t p.1 p.2 : ℂ) • (dF p.1 * cF p.2)) (by
        rw [BH.hop, ← sum_product', ← add_sum_erase _ _ (show (x, y) ∈ (univ ×ˢ univ : Finset (Λ × Λ)) by simp)])
      (maj_dc _ (M.t_nonneg x y) _ _) (Maj.sum fun p _ => maj_dc _ (M.t_nonneg _ _) _ _) _ hx
    rw [LinearMap.smul_apply, map_smul, Module.End.mul_apply, co_d_add, co_c, co_ab, smul_eq_mul] at h1
    have h2 : ((a y : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
    have h3 : (M.t x y : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    simpa [h2, h3] using h1
  intro hzero
  obtain ⟨x0⟩ := ‹Nonempty Λ›
  have sp := spread (Z := fun m => co m f = 0) (r := fun _ => x0)
    fun a i => spread_path (Z := fun m => co m f = 0) M.conn (fun x => x) step a i x0
  have all : ∀ k : Λ →₀ ℕ, ∑ i, k i = N → k.mapDomain (fun _ => x0) = Finsupp.single x0 N := fun k hk => by
    rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp), ← hk]
    exact (map_sum (Finsupp.singleAddHom x0) _ _).symm
  refine h0 (ext_co fun k => ?_)
  rw [map_zero]
  by_cases hk : ∑ i, k i = N
  · have h1 := (sp m 0).mp (by simpa using hzero)
    have h2 := (sp k 0).mpr (by rw [all k hk, ← all m hm]; exact h1)
    simpa using h2
  · exact hf k hk

/-- The ground state is unique up to a factor. -/
theorem BH.ground_unique [Nonempty Λ] {N : ℕ} {f g : Fock Λ} (hf : f ∈ particles Λ N) (hg : g ∈ particles Λ N) (h0 : g ≠ 0)
    (hE : M.H f = (M.E N : ℂ) • f) (hE' : M.H g = (M.E N : ℂ) • g) : ∃ r : ℂ, f = r • g := by
  obtain ⟨x0⟩ := ‹Nonempty Λ›
  let m := Finsupp.single x0 N
  have hm : ∑ i, m i = N := by simp [m, Finsupp.single_apply]
  have hgm := M.ground_ne_zero hg h0 hE' m hm
  refine ⟨co m f / co m g, ?_⟩
  by_contra hne
  have h1 : f - (co m f / co m g) • g ≠ 0 := sub_ne_zero.mpr hne
  refine M.ground_ne_zero ((particles Λ N).sub_mem hf ((particles Λ N).smul_mem _ hg)) h1 ?_ m hm ?_
  · rw [map_sub, map_smul, hE, hE', smul_sub, smul_comm]
  · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hgm, sub_self]

/-- There is a normalised ground state with strictly positive amplitudes. -/
theorem BH.exists_pos_ground [Nonempty Λ] (N : ℕ) : ∃ ψ ∈ particles Λ N, ‖ψ‖ = 1 ∧ M.H ψ = (M.E N : ℂ) • ψ ∧
    ∀ m, (co m ψ).im = 0 ∧ 0 ≤ (co m ψ).re ∧ (∑ i, m i = N → 0 < (co m ψ).re) := by
  obtain ⟨f, hf, h0, hE⟩ := (M.E_least N).1
  have hB : Maj M.hop M.hop := Maj.sum fun x _ => Maj.sum fun y _ => maj_dc _ (M.t_nonneg x y) _ _
  have h1 := (zero_of_min (M.inv N) M.split hB (M.E_le N) hf (en_eig hE).le).1
  have hn : ‖ab f‖ = ‖f‖ := by
    have := norm_ab f
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
  have hf0 : 0 < ‖f‖ := norm_pos_iff.mpr h0
  refine ⟨((‖f‖⁻¹ : ℝ) : ℂ) • ab f, (particles Λ N).smul_mem _ (ab_mem hf), ?_, ?_, fun m => ?_⟩
  · rw [norm_smul, hn]; simp [hf0.ne']
  · rw [map_smul, h1, smul_comm]
  · rw [map_smul, co_ab, smul_eq_mul, Complex.im_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_im, Complex.ofReal_re,
      mul_zero]
    exact ⟨rfl, by positivity, fun hm => mul_pos (inv_pos.mpr hf0) (norm_pos_iff.mpr (M.ground_ne_zero hf h0 hE m hm))⟩

end BoseHubbard
