import Mathlib
import Laws.Exchange

/-!
# The odd sector: an odd number of `M`-particles

`2N` particles in total, `N = K + 1`. The ground state of the folded Hamiltonian in this sector is unique and has no zero amplitude
(`BH.odd_ne_zero`), it lies in the sectors with `(N + 1, N - 1)` and `(N - 1, N + 1)` particles in the copies, so its energy is at least
`E (N + 1) + E (N - 1)` (`BH.odd_main`).
-/

namespace BoseHubbard
open Finset Sum
open scoped ComplexConjugate InnerProductSpace

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- `2N` particles in total, an odd number of them of the second kind (`M`). -/
def So (N : ℕ) : Set (Λ ⊕ Λ →₀ ℕ) := {m | nL m + nR m = 2 * N ∧ Odd (nR m)}

omit [DecidableEq Λ] in
theorem par_one (m : Λ ⊕ Λ →₀ ℕ) : par m = 1 ↔ Odd (nR m) := by
  have h : ∀ a : ZMod 2, a = 1 ↔ a ≠ 0 := by decide
  rw [h, Ne, par_eq, Nat.not_even_iff_odd]

omit [DecidableEq Λ] in
theorem So_eq (N : ℕ) : sec (So N : Set (Λ ⊕ Λ →₀ ℕ)) = sec {m | ch sT m = ((2 * N : ℕ) : ℤ)} ⊓ sec {m | par m = 1} := by
  ext f; rw [Submodule.mem_inf]
  refine ⟨fun h => ⟨fun m hm => h m fun h1 => hm ((sT_eq m N).mpr h1.1), fun m hm => h m fun h1 => hm ((par_one m).mpr h1.2)⟩, ?_⟩
  rintro ⟨h1, h2⟩ m hm
  by_cases h3 : nL m + nR m = 2 * N
  · exact h2 m fun h4 => hm ⟨h3, (par_one m).mp h4⟩
  · exact h1 m fun h4 => h3 ((sT_eq m N).mp h4)

variable (M : BH Λ)

theorem BH.inv_So (N : ℕ) : Inv (M.Kz fun _ _ => 1) (sec (So N)) where
  sym := M.Kz_sym
  inv f hf := by
    rw [So_eq, Submodule.mem_inf] at hf ⊢
    exact ⟨(M.Kz_sh (a := 1) (b := 1) (fun x => ch_single _ _) (fun x => ch_single _ _) rfl _).mem0 hf.1,
      (M.Kz_sh (a := 0) (b := 1) (fun x => ch_single _ _) (fun x => ch_single _ _) (by decide) _).mem0 hf.2⟩
  fin := sec_fin ((T2_fin N).subset fun _ h => h.1)

/-- `2K + 1` particles of the first kind and one of the second kind at the site `x`. -/
noncomputable def m1 (x : Λ) (K : ℕ) : Λ ⊕ Λ →₀ ℕ :=
  Finsupp.single (inl x) (2 * K) + Finsupp.single (inr x) 1 + Finsupp.single (inl x) 1

theorem m1_mem (x : Λ) (K : ℕ) : m1 x K ∈ (So (K + 1) : Set (Λ ⊕ Λ →₀ ℕ)) := by
  have h1 : nL (m1 x K) = 2 * K + 1 := by simp [nL, m1, sum_add_distrib, Finsupp.single_apply]
  have h2 : nR (m1 x K) = 1 := by simp [nR, m1, sum_add_distrib, Finsupp.single_apply]
  exact ⟨by rw [h1, h2]; ring, by rw [h2]; exact odd_one⟩

/-- **Irreducibility of the odd sector**: a ground state there has no zero amplitude. -/
theorem BH.odd_ne_zero {x0 : Λ} (hx0 : 0 < M.u x0) {K : ℕ} {e : ℝ}
    (hpos : ∀ g ∈ sec (So (K + 1)), e * ‖g‖ ^ 2 ≤ en (M.Kz fun _ _ => 1) g) {g : Two Λ} (hg : g ∈ sec (So (K + 1))) (h0 : g ≠ 0)
    (hE : M.Kz (fun _ _ => 1) g = (e : ℂ) • g) : ∀ m ∈ (So (K + 1) : Set (Λ ⊕ Λ →₀ ℕ)), co m g ≠ 0 := by
  have hB := M.maj_B (z := fun _ _ => 1) (fun _ _ => by simp)
  have hz : ∀ m, co m g = 0 → co m (M.Bz (fun _ _ => 1) (ab g)) = 0 :=
    (zero_of_min (M.inv_So (K + 1)) (M.split_Kz _) hB hpos hg (en_eig hE).le).2 _ 0 (add_zero _).symm hB (fun f g _ => Dom.zero)
  obtain ⟨sL, sR, pq'⟩ := M.zero_steps hz
  have pq := fun a => pq' a x0 hx0
  have sp := spread (Z := fun m => co m g = 0) (r := Sum.elim (fun _ => inl x0) (fun _ => inr x0)) fun a i => by
    rcases i with i | i
    · exact spread_path (Z := fun m => co m g = 0) M.conn inl sL a i x0
    · exact spread_path (Z := fun m => co m g = 0) M.conn inr sR a i x0
  have collapse : ∀ k p, co (Finsupp.single (inl x0) p + Finsupp.single (inr x0) (k + k + 1)) g = 0 ↔
      co (Finsupp.single (inl x0) (p + (k + k)) + Finsupp.single (inr x0) 1) g = 0 := by
    intro k
    induction k with
    | zero => intro p; simp
    | succ k ih =>
      intro p
      have e1 : Finsupp.single (inl x0) p + Finsupp.single (inr x0) (k + 1 + (k + 1) + 1)
          = Finsupp.single (inl x0) p + Finsupp.single (inr x0) (k + k + 1) + Finsupp.single (inr x0) 1 + Finsupp.single (inr x0) 1 := by
        rw [show k + 1 + (k + 1) + 1 = k + k + 1 + 1 + 1 by ring, Finsupp.single_add, Finsupp.single_add]; abel
      have e2 : Finsupp.single (inl x0) p + Finsupp.single (inr x0) (k + k + 1) + Finsupp.single (inl x0) 1 + Finsupp.single (inl x0) 1
          = Finsupp.single (inl x0) (p + 1 + 1) + Finsupp.single (inr x0) (k + k + 1) := by
        rw [show (Finsupp.single (inl x0) (p + 1 + 1) : Λ ⊕ Λ →₀ ℕ)
          = Finsupp.single (inl x0) p + Finsupp.single (inl x0) 1 + Finsupp.single (inl x0) 1 by
            rw [← Finsupp.single_add, ← Finsupp.single_add]]
        abel
      rw [e1, pq, e2, ih, show p + 1 + 1 + (k + k) = p + (k + 1 + (k + 1)) by ring]
  have all : ∀ m ∈ (So (K + 1) : Set (Λ ⊕ Λ →₀ ℕ)), (co m g = 0 ↔ co (m1 x0 K) g = 0) := by
    intro m hm
    have h2 : m.mapDomain (Sum.elim (fun _ => inl x0) (fun _ => inr x0)) = Finsupp.single (inl x0) (nL m) + Finsupp.single (inr x0) (nR m) := by
      rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
      exact congrArg₂ (· + ·) (map_sum (Finsupp.singleAddHom (inl x0)) _ _).symm (map_sum (Finsupp.singleAddHom (inr x0)) _ _).symm
    obtain ⟨k, hk⟩ := hm.2
    have h3 := sp m 0
    have h4 : nL m + (k + k) = 2 * K + 1 := by have := hm.1; omega
    have h5 : (Finsupp.single (inl x0) (2 * K + 1) + Finsupp.single (inr x0) 1 : Λ ⊕ Λ →₀ ℕ) = m1 x0 K := by
      rw [m1, Finsupp.single_add]; abel
    simp only [zero_add, h2] at h3
    rw [h3, hk, two_mul, collapse, h4, h5]
  intro m hm hzero
  refine h0 (ext_co fun k => ?_)
  rw [map_zero]
  by_cases hk : k ∈ (So (K + 1) : Set (Λ ⊕ Λ →₀ ℕ))
  · exact (all k hk).mpr ((all m hm).mp hzero)
  · exact hg k hk

/-- Two states with nonnegative amplitudes and a common non-zero amplitude are not orthogonal. -/
theorem inner_ne_zero_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {v f : Fock ι} (hv : Dom 0 v) (m : ι →₀ ℕ)
    (h1 : co m v ≠ 0) (h2 : co m f ≠ 0) : ⟪v, ab f⟫_ℂ ≠ 0 := by
  intro h
  have h4 := congrArg Complex.re h
  rw [inner_eq _ _ (s := sup v) fun m hm => notMem_sup.mp hm, Complex.re_sum, Complex.zero_re] at h4
  have h5 : ∀ m, (conj (co m v) * co m (ab f) * (wt m : ℂ)).re = (co m v).re * ‖co m f‖ * wt m := by
    intro m
    rw [Complex.re_mul_ofReal, co_ab, Complex.re_mul_ofReal, Complex.conj_re]
  have h0 : ∀ m, 0 ≤ (co m v).re := fun m => (norm_nonneg _).trans (hv m).2
  have h6 := (sum_eq_zero_iff_of_nonneg fun m _ => by
    rw [h5]; exact mul_nonneg (mul_nonneg (h0 m) (norm_nonneg _)) (wt_pos m).le).mp h4 m (by_contra fun h7 => h1 (notMem_sup.mp h7))
  rw [h5] at h6
  have h7 : 0 < (co m v).re := lt_of_le_of_ne (h0 m) fun h8 => h1 (Complex.ext h8.symm (hv m).1)
  have h8 : 0 < ‖co m f‖ := norm_pos_iff.mpr h2
  have h9 := wt_pos m
  have : 0 < (co m v).re * ‖co m f‖ * wt m := by positivity
  exact this.ne' h6

/-- `(a*_{1x}² - a*_{2x}²) (a*_{1x} a*_{2x})^K |0⟩`. -/
noncomputable def trial (x : Λ) (K : ℕ) : Two Λ := dF (inl x) (dF (inl x) (pairs x K)) - dF (inr x) (dF (inr x) (pairs x K))

theorem trial_D (x : Λ) (K : ℕ) : Num sD (Num sD (trial x K)) = (4 : ℂ) • trial x K := by
  have h0 : pairs x K ∈ sec {m | ch (sD : Λ ⊕ Λ → ℤ) m = 0} := mem_iff_Num.mpr (by rw [pairs_D]; simp)
  have h1 := mem_iff_Num.mp (((sh_d (inl x)).congr (ch_single sD _)).mem (((sh_d (inl x)).congr (ch_single sD _)).mem h0))
  have h2 := mem_iff_Num.mp (((sh_d (inr x)).congr (ch_single sD _)).mem (((sh_d (inr x)).congr (ch_single sD _)).mem h0))
  simp only [sD, Sum.elim_inl, Sum.elim_inr] at h1 h2
  rw [show (0 + 1 + 1 : ℤ) = 2 by norm_num] at h1
  rw [show (0 + -1 + -1 : ℤ) = -2 by norm_num] at h2
  rw [trial, map_sub, map_sub]
  change Num _ (Num (Sum.elim (fun _ => 1) (fun _ => -1)) _) - Num _ (Num (Sum.elim (fun _ => 1) (fun _ => -1)) _) = _
  rw [h1, h2, map_smul, map_smul]
  change (_ : ℂ) • Num (Sum.elim (fun _ => 1) (fun _ => -1)) _ - (_ : ℂ) • Num (Sum.elim (fun _ => 1) (fun _ => -1)) _ = _
  rw [h1, h2]
  push_cast
  module

theorem rot_trial (x : Λ) (K : ℕ) : rot (trial x K) = (-2 * Complex.I) • dF (inl x) (dF (inr x) (rot (pairs x K))) := by
  have hd := (fock_ccr (ι := Λ ⊕ Λ)).dd (inr x) (inl x)
  have h : (rd (inl x) * rd (inl x) - rd (inr x) * rd (inr x) : Module.End ℂ (Two Λ)) = (-2 * Complex.I) • (dF (inl x) * dF (inr x)) := by
    simp only [rd, Sum.elim_inl, Sum.elim_inr, rt, mul_exp, nInI, Complex.I_mul_I, Function.comp, hd]; module
  have h2 := congrArg (fun A : Module.End ℂ (Two Λ) => A (rot (pairs x K))) h
  rw [trial, map_sub, rot_d, rot_d, rot_d, rot_d]
  exact h2

/-- In the odd sector a state of energy at most `E (K + 2) + E K` is an eigenvector of `D²` with the eigenvalue 4. -/
theorem BH.odd_main [Nonempty Λ] {x0 : Λ} (hx0 : 0 < M.u x0) (K : ℕ) :
    ∀ g ∈ sec (So (K + 1)), en (M.Kz fun _ _ => 1) g ≤ (M.E (K + 2) + M.E K) * ‖g‖ ^ 2 → Dr (Dr g) = (4 : ℂ) • g := by
  have hm1S := m1_mem x0 K
  have hI := M.inv_So (K + 1)
  obtain ⟨e, ⟨f0, hf0, hf0n, hf0e⟩, hpos⟩ := hI.exists_min ⟨mon (m1 x0 K), fun m hm => by
      rw [co_mon, if_neg fun e : m1 x0 K = m => hm (e ▸ hm1S)], fun h => by
      have := congrArg (co (m1 x0 K)) h; rw [co_mon, if_pos rfl, map_zero] at this; exact one_ne_zero this⟩
  have hne := fun g hg h0 hE => M.odd_ne_zero hx0 (K := K) (e := e) hpos (g := g) hg h0 hE
  -- the positive ground state
  set g0 := ab f0 with hg0
  have hB := M.maj_B (z := fun _ _ => 1) (fun _ _ => by simp)
  have hg0e : M.Kz (fun _ _ => 1) g0 = (e : ℂ) • g0 := (zero_of_min hI (M.split_Kz _) hB hpos hf0 (en_eig hf0e).le).1
  have hg0S : g0 ∈ sec (So (K + 1)) := ab_mem hf0
  have hf0m : co (m1 x0 K) f0 ≠ 0 := hne f0 hf0 hf0n hf0e _ hm1S
  have hg0m : co (m1 x0 K) g0 ≠ 0 := by rw [hg0, co_ab]; exact_mod_cast norm_ne_zero_iff.mpr hf0m
  have uniq : ∀ g ∈ sec (So (K + 1)), M.Kz (fun _ _ => 1) g = (e : ℂ) • g → ∃ r : ℂ, g = r • g0 := by
    intro g hg hge
    refine ⟨co (m1 x0 K) g / co (m1 x0 K) g0, ?_⟩
    by_contra h
    refine hne _ ((sec (So (K + 1))).sub_mem hg ((sec (So (K + 1))).smul_mem _ hg0S)) (sub_ne_zero.mpr h) ?_ _ hm1S ?_
    · rw [map_sub, map_smul, hge, hg0e, smul_sub, smul_comm]
    · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hg0m, sub_self]
  have DD : ∀ F : Two Λ, Dr (Dr (rot F)) = rot (Num sD (Num sD F)) := fun F => by rw [rot_D, rot_D]
  have DS : ∀ g : Two Λ, g ∈ sec (So (K + 1)) → Dr (Dr g) ∈ sec (So (K + 1)) := by
    intro g hg
    rw [So_eq, Submodule.mem_inf] at hg ⊢
    have s1 : Sh (ch (sT : Λ ⊕ Λ → ℤ)) 0 (Dr (Λ := Λ)) := Dr_sh (a := 1) (b := 1) (fun x => ch_single _ _) (fun x => ch_single _ _) rfl rfl
    have s2 : Sh (par (Λ := Λ)) 1 (Dr (Λ := Λ)) := Dr_sh (a := 0) (b := 1) (fun x => ch_single _ _) (fun x => ch_single _ _) (by decide) (by decide)
    refine ⟨s1.mem0 (s1.mem0 hg.1), ?_⟩
    have := s2.mem (s2.mem hg.2)
    rwa [show (1 : ZMod 2) + 1 + 1 = 1 by decide] at this
  obtain ⟨F, hF⟩ := rot_surj g0
  have hKF : M.K F = (e : ℂ) • F := by
    have : rot (M.K F) = rot ((e : ℂ) • F) := by rw [M.rot_K, hF, hg0e, map_smul, hF]
    exact sub_eq_zero.mp (rot_inj (by rw [map_sub, this, sub_self]))
  -- D² = 4 on the ground state
  have h1 : Dr (Dr g0) = (4 : ℂ) • g0 := by
    obtain ⟨r, hr⟩ := uniq _ (DS g0 hg0S) (by
      rw [← hF, DD, ← M.rot_K, M.K_D, M.K_D, hKF, map_smul, map_smul, map_smul])
    have h2 : ⟪rot (trial x0 K), Dr (Dr g0)⟫_ℂ = 4 * ⟪rot (trial x0 K), g0⟫_ℂ := by
      rw [← hF, DD, rot_inner, rot_inner, ← Num_sym, ← Num_sym, trial_D, inner_smul_left, show (starRingEnd ℂ) 4 = 4 from map_ofNat _ 4]
    have h3 : ⟪rot (trial x0 K), g0⟫_ℂ ≠ 0 := by
      have hp := rot_pairs x0 K
      rw [rot_trial, inner_smul_left]
      refine mul_ne_zero (by simp) (inner_ne_zero_of_nonneg (m := m1 x0 K) ?_ ?_ hf0m)
      · have := (maj_d (inl x0)) _ _ ((maj_d (inr x0)) _ _ hp.1)
        simpa using this
      · rw [m1, co_d_add, co_d_add, hp.2]
        exact pow_ne_zero _ (by norm_num)
    rw [hr, inner_smul_right] at h2
    rw [hr, mul_right_cancel₀ h3 h2]
  -- hence `(K + 2, K)` or `(K, K + 2)` particles in the copies, and `e ≥ E (K + 2) + E K`
  have h2 : Num sD (Num sD F) = (4 : ℂ) • F := by
    have : rot (Num sD (Num sD F)) = rot ((4 : ℂ) • F) := by rw [← DD, hF, h1, map_smul, hF]
    exact sub_eq_zero.mp (rot_inj (by rw [map_sub, this, sub_self]))
  have hFT : F ∈ sec {m | ch (sT : Λ ⊕ Λ → ℤ) m = ((2 * (K + 1) : ℕ) : ℤ)} := by
    refine mem_iff_Num.mpr (sub_eq_zero.mp (rot_inj ?_))
    have h6 := mem_iff_Num.mp (Submodule.mem_inf.mp (So_eq (Λ := Λ) (K + 1) ▸ hg0S)).1
    rw [map_sub, rot_T, hF, h6, map_smul, hF, sub_self]
  obtain ⟨k, hk⟩ : ∃ k, co k F ≠ 0 := by
    by_contra h'
    push Not at h'
    refine hg0m ?_
    rw [← hF, show F = 0 from ext_co fun m => by rw [h' m, map_zero], map_zero, map_zero]
  have hkT : nL k + nR k = 2 * (K + 1) := (sT_eq k (K + 1)).mp (by_contra fun h' => hk (hFT k h'))
  have hkD : ch (sD : Λ ⊕ Λ → ℤ) k * ch (sD : Λ ⊕ Λ → ℤ) k = 4 := by
    have h3 := congrArg (co k) h2
    rw [co_Num, co_Num, map_smul, smul_eq_mul, ← mul_assoc] at h3
    exact_mod_cast mul_right_cancel₀ hk h3
  set F' := pr (ch (sD : Λ ⊕ Λ → ℤ)) (ch sD k) F with hF'
  have hF'0 : F' ≠ 0 := fun h => hk (by have := congrArg (co k) h; rwa [hF', co_pr, if_pos rfl, map_zero] at this)
  have hKF' : M.K F' = (e : ℂ) • F' := by
    have hs : Sh (ch (sD : Λ ⊕ Λ → ℤ)) 0 M.K := M.K_sh 1 (-1)
    rw [hF', ← pr_comm hs, hKF]
    exact ext_co fun m => by
      have a1 := co_pr (ch (sD : Λ ⊕ Λ → ℤ)) (ch sD k) ((e : ℂ) • F) m
      have a2 := co_pr (ch (sD : Λ ⊕ Λ → ℤ)) (ch sD k) F m
      rw [map_smul, a2]
      refine a1.trans ?_
      rw [map_smul]; split_ifs <;> simp
  have hbi : F' ∈ sec (bi (nL k) (nR k)) := fun m hm => by
    rw [hF', co_pr]
    split_ifs with h3
    · refine hFT m fun h4 => hm ?_
      have h4 := (sT_eq m (K + 1)).mp h4
      rw [sD, ch_elim, ch_elim] at h3
      exact ⟨by omega, by omega⟩
    · rfl
  have h4 : M.E (K + 2) + M.E K ≤ e := by
    have h5 := M.two_bound hbi
    rw [en_eig hKF'] at h5
    have h6 : M.E (nL k) + M.E (nR k) ≤ e := le_of_mul_le_mul_right h5 (by positivity)
    rw [sD, ch_elim] at hkD
    have h7 : ((nL k : ℤ) - nR k - 2) * ((nL k : ℤ) - nR k + 2) = 0 := by linear_combination hkD
    rcases mul_eq_zero.mp h7 with h8 | h8
    · rwa [show nL k = K + 2 by omega, show nR k = K by omega] at h6
    · rwa [show nL k = K by omega, show nR k = K + 2 by omega, add_comm] at h6
  intro g hg hle
  have h5 : M.Kz (fun _ _ => 1) g = (e : ℂ) • g :=
    hI.eig_of_min hpos hg (hle.trans (mul_le_mul_of_nonneg_right h4 (sq_nonneg _)))
  obtain ⟨r, hr⟩ := uniq g hg h5
  rw [hr, map_smul, map_smul, h1, smul_comm]

end BoseHubbard
