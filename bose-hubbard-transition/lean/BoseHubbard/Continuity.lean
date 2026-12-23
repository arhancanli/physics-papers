/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.SumRules

/-!
# The ground state as a function of the repulsion

For a closed condition on the state the set of the `U ∈ [0, U_0]` that have a ground state with this condition is closed, since the unit sphere of the
`N`-particle space is compact (`closed_img`). At `U = 0` all particles have momentum zero (`gam_free`). Since `[0, U_0]` is connected: if `γ_0 = s N` is
impossible for `0 < U ≤ U_0` and `s < 1`, then `γ_0 > s N` for all these `U` (`no_value`).
-/

namespace BoseHubbard
open Finset Sum
open scoped ComplexConjugate InnerProductSpace

variable {d L : ℕ} [NeZero L] {N : ℕ}
local notation "s₀" => (((Real.sqrt (Vol d L))⁻¹ : ℝ) : ℂ)

section free
theorem tn_sum (x : Tor d L) : ∑ y, (tn x y : ℂ) = 2 * d := by
  have h1 : ∀ y, (tn x y : ℂ) = ∑ j : Fin d, ((if y = x + ev j then 1 else 0) + if y = x - ev j then 1 else 0) := fun y => by
    rw [tn, Nat.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.cast_add, Nat.cast_ite, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    congr 1
    exact if_congr (by rw [eq_sub_iff_add_eq, eq_comm]) rfl rfl
  simp only [h1]
  rw [sum_comm]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Without repulsion `a_0^*` lowers the energy by `2d`. -/
theorem cmt_free (h : (0 : ℝ) ≤ 0) : cmt (torus d L 0 h).H (adk (0 : Tor d L)) = (-(2 * d : ℂ)) • adk (0 : Tor d L) := by
  have hw : ∀ x : Tor d L, wv 0 x = s₀ := fun x => by rw [wv, chr_zero, mul_one]
  have hc : ∀ y, cmt (torus d L 0 h).H (dF y) = -(∑ x, (tn x y : ℂ) • dF x) := fun y => by
    rw [BH.cmt_H_d]
    have h1 : (((torus d L 0 h).u y : ℝ) : ℂ) = 0 := Complex.ofReal_zero
    have h2 : (((torus d L 0 h).w y : ℝ) : ℂ) = 0 := Complex.ofReal_zero
    have h3 : ∀ x, (((torus d L 0 h).t x y : ℝ) : ℂ) = (tn x y : ℂ) := fun x => by
      show (((tn x y : ℕ) : ℝ) : ℂ) = _; push_cast; rfl
    rw [h1, h2]; simp only [h3, zero_smul, add_zero]
  have e : ∑ y : Tor d L, ∑ x, (s₀ * (tn x y : ℂ)) • (dF x : Module.End ℂ (Fock (Tor d L))) = ∑ x, (s₀ * (2 * d)) • dF x := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by rw [← sum_smul, ← mul_sum, tn_sum]
  have e2 : adk (0 : Tor d L) = ∑ x, s₀ • (dF x : Module.End ℂ (Fock (Tor d L))) := by
    rw [adk, ap]; exact sum_congr rfl fun x _ => by rw [hw]
  rw [e2, map_sum]
  simp only [map_smul, hc, smul_neg, smul_sum, smul_smul]
  rw [sum_neg_distrib, e, ← sum_neg_distrib]
  exact sum_congr rfl fun x _ => by rw [← neg_smul]; congr 1; ring

theorem E_free (h : (0 : ℝ) ≤ 0) (N : ℕ) : (torus d L 0 h).E N ≤ -(2 * d * N) := by
  induction N with
  | zero =>
    obtain ⟨ψ, hψ⟩ := (torus d L 0 h).exists_gs 0
    have h1 := num_re hψ.mem hψ.norm
    rw [Nat.cast_zero] at h1
    have h2 : ∀ x, cF x ψ = 0 := fun x => by
      have := (sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg ‖cF x ψ‖)).mp h1 x (mem_univ x)
      simpa using this
    have h3 : (torus d L 0 h).E 0 = en (torus d L 0 h).H ψ := by rw [en_eig hψ.eig, hψ.norm]; ring
    rw [h3, BH.en_split, BH.intr]
    simp [h2]
  | succ n ih =>
    obtain ⟨ψ, hψ⟩ := (torus d L 0 h).exists_gs n
    have h1 : (torus d L 0 h).H (adk 0 ψ) = (((torus d L 0 h).E n - 2 * d : ℝ) : ℂ) • adk 0 ψ := by
      have h2 := LinearMap.congr_fun (cmt_free (d := d) (L := L) h) ψ
      rw [cmt_eq, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hψ.eig, map_smul, LinearMap.smul_apply] at h2
      rw [sub_eq_iff_eq_add.mp h2, ← add_smul]; congr 1; push_cast; ring
    have h2 := (torus d L 0 h).E_le (n + 1) (adk 0 ψ) (ap_mem hψ.mem)
    rw [en_eig h1, adk_norm hψ.norm] at h2
    have h3 : 0 < gam ψ 0 + 1 := by linarith [gam_nonneg (ψ := ψ) 0]
    have h4 := le_of_mul_le_mul_right h2 h3
    push_cast; linarith

/-- At `U = 0` all particles have momentum zero. -/
theorem gam_free {h : (0 : ℝ) ≤ 0} {ψ : Fock (Tor d L)} (hψ : (torus d L 0 h).GS N ψ) (j : Fin d) : gam ψ 0 = N := by
  have h1 := sum_kin hψ 0 j
  have h2 := en_bond hψ 0 j
  have h3 : (torus d L 0 h).intr ψ = 0 := sum_eq_zero fun x _ => by
    rw [show (torus d L 0 h).u x = 0 from rfl]; ring
  have h4 : ∑ p, eps p * gam ψ p ≤ 0 := by rw [h1]; linarith [E_free (d := d) (L := L) h N]
  have h5 : ∑ p, eps p * gam ψ p = 0 := le_antisymm h4 (sum_nonneg fun p _ => mul_nonneg (eps_nonneg p) (gam_nonneg p))
  have h6 := (sum_eq_zero_iff_of_nonneg (fun p _ => mul_nonneg (eps_nonneg p) (gam_nonneg (ψ := ψ) p))).mp h5
  rw [← sum_gam hψ]
  exact (sum_eq_single 0 (fun p _ hp => (mul_eq_zero.mp (h6 p (mem_univ p))).resolve_left (eps_pos hp).ne') (by simp)).symm
end free

section closed
noncomputable def kin (f : Fock (Tor d L)) : ℝ := -(∑ x, ∑ y, (tn x y : ℝ) * (⟪cF x f, cF y f⟫_ℂ).re)
noncomputable def int1 (f : Fock (Tor d L)) : ℝ := ∑ x, ‖cF x (cF x f)‖ ^ 2 / 2
/-- The energy is linear in `U`. -/
theorem en_lin {U : ℝ} (hU : 0 ≤ U) (f : Fock (Tor d L)) : en (torus d L U hU).H f = kin f + U * int1 f := by
  rw [BH.en_split, BH.intr, kin, int1, mul_sum]
  have h0 : ∀ x, (torus d L U hU).w x = 0 := fun _ => rfl
  have h1 : ∀ x, (torus d L U hU).u x = U := fun _ => rfl
  have h2 : ∀ x y, (torus d L U hU).t x y = (tn x y : ℝ) := fun _ _ => rfl
  simp only [h0, h1, h2, zero_mul, sum_const_zero, add_zero]
  congr 1; exact sum_congr rfl fun x _ => by ring

/-- `f` minimises the energy on the `N`-particle space (for `‖f‖ = 1`). -/
def Vari (U : ℝ) (N : ℕ) (f : Fock (Tor d L)) : Prop :=
  ∀ φ ∈ particles (Tor d L) N, (kin f + U * int1 f) * ‖φ‖ ^ 2 ≤ kin φ + U * int1 φ

theorem vari_of_gs {U : ℝ} {hU : 0 ≤ U} {ψ : Fock (Tor d L)} (hψ : (torus d L U hU).GS N ψ) : Vari U N ψ := fun φ hφ => by
  have h := (torus d L U hU).E_le N φ hφ
  rw [← en_lin hU, ← en_lin hU, en_eig hψ.eig, hψ.norm, one_pow, mul_one]; exact h
theorem gam_of_vari {U : ℝ} {hU : 0 ≤ U} {ψ f : Fock (Tor d L)} (hψ : (torus d L U hU).GS N ψ) (hf : f ∈ particles (Tor d L) N)
    (hn : ‖f‖ = 1) (hv : Vari U N f) (p : Tor d L) : gam f p = gam ψ p := by
  have h1 := hv ψ hψ.mem
  rw [← en_lin hU, ← en_lin hU, hψ.norm, one_pow, mul_one, en_eig hψ.eig, hψ.norm, one_pow, mul_one] at h1
  have h3 : (torus d L U hU).H f = ((torus d L U hU).E N : ℂ) • f :=
    ((torus d L U hU).inv N).eig_of_min ((torus d L U hU).E_le N) hf (by rw [hn]; linarith)
  obtain ⟨r, hr, rfl⟩ := BH.gs_phase _ hψ hf hn h3
  rw [gam, gam, map_smul, norm_smul, hr, one_mul]

/-- The set of `U ∈ [0, U_0]` with a ground state on which a continuous `q` is `≥ 0` is closed (compactness of the unit sphere). -/
theorem closed_img (N : ℕ) (U0 : ℝ) {q : Fock (Tor d L) → ℝ} (hq : Continuous fun f : particles (Tor d L) N => q f) :
    IsClosed {U : ℝ | U ∈ Set.Icc 0 U0 ∧ ∃ f ∈ particles (Tor d L) N, ‖f‖ = 1 ∧ Vari U N f ∧ 0 ≤ q f} := by
  haveI : FiniteDimensional ℂ (particles (Tor d L) N) := sec_fin (finite_total N)
  haveI : ProperSpace (particles (Tor d L) N) := FiniteDimensional.proper ℂ _
  have hc : ∀ A : Module.End ℂ (Fock (Tor d L)), Continuous fun f : particles (Tor d L) N => A f := fun A =>
    LinearMap.continuous_of_finiteDimensional (A ∘ₗ (particles (Tor d L) N).subtype)
  have hk : Continuous fun f : particles (Tor d L) N => kin (f : Fock (Tor d L)) := by
    unfold kin
    exact (continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun y _ =>
      continuous_const.mul (Complex.continuous_re.comp ((hc (cF x)).inner (hc (cF y))))).neg
  have hi : Continuous fun f : particles (Tor d L) N => int1 (f : Fock (Tor d L)) := by
    unfold int1
    exact continuous_finset_sum _ fun x _ => (((hc (cF x * cF x)).norm).pow 2).div_const 2
  let K : Set (ℝ × particles (Tor d L) N) :=
    {p | p.1 ∈ Set.Icc 0 U0 ∧ ‖p.2‖ = 1 ∧ Vari p.1 N (p.2 : Fock (Tor d L)) ∧ 0 ≤ q p.2}
  have hV : IsClosed {p : ℝ × particles (Tor d L) N | Vari p.1 N (p.2 : Fock (Tor d L))} := by
    simp only [Vari, Set.setOf_forall]
    exact isClosed_iInter fun φ => isClosed_iInter fun _ => isClosed_le
      (((hk.comp continuous_snd).add (continuous_fst.mul (hi.comp continuous_snd))).mul continuous_const)
      (continuous_const.add (continuous_fst.mul continuous_const))
  have hKc : IsClosed K := (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_eq continuous_snd.norm continuous_const).inter (hV.inter (isClosed_le continuous_const (hq.comp continuous_snd))))
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_sphere (0 : particles (Tor d L) N) 1)).of_isClosed_subset hKc
    fun p hp => ⟨hp.1, by rw [mem_sphere_zero_iff_norm]; exact hp.2.1⟩
  have h2 : {U : ℝ | U ∈ Set.Icc 0 U0 ∧ ∃ f ∈ particles (Tor d L) N, ‖f‖ = 1 ∧ Vari U N f ∧ 0 ≤ q f} = Prod.fst '' K := by
    ext V; constructor
    · rintro ⟨h1, f, hf, h3, h4, h5⟩; exact ⟨(V, ⟨f, hf⟩), ⟨h1, h3, h4, h5⟩, rfl⟩
    · rintro ⟨⟨V', f⟩, ⟨h1, h3, h4, h5⟩, rfl⟩; exact ⟨h1, f, f.2, h3, h4, h5⟩
  rw [h2]; exact (hK.image continuous_fst).isClosed

/-- **Intermediate value argument in `U`.**  If `γ_0 = s N` is impossible for `0 < U ≤ U_0` and `s < 1`, then `γ_0 > s N` there. -/
theorem no_value (j : Fin d) (hN : 1 ≤ N) {s U0 : ℝ} (hs : s < 1)
    (hex : ∀ (U : ℝ) (hU : 0 ≤ U) (ψ : Fock (Tor d L)), 0 < U → U ≤ U0 → (torus d L U hU).GS N ψ → gam ψ 0 ≠ s * N)
    {U : ℝ} {hU : 0 ≤ U} {ψ : Fock (Tor d L)} (hU0 : U ≤ U0) (hψ : (torus d L U hU).GS N ψ) : s * N < gam ψ 0 := by
  by_contra hcon
  rw [not_lt] at hcon
  haveI : FiniteDimensional ℂ (particles (Tor d L) N) := sec_fin (finite_total N)
  have hg : Continuous fun f : particles (Tor d L) N => gam (f : Fock (Tor d L)) 0 :=
    ((LinearMap.continuous_of_finiteDimensional ((ak 0) ∘ₗ (particles (Tor d L) N).subtype)).norm).pow 2
  have hA := closed_img (d := d) (L := L) N U0 (q := fun f => gam f 0 - s * N) (hg.sub continuous_const)
  have hB := closed_img (d := d) (L := L) N U0 (q := fun f => s * N - gam f 0) (continuous_const.sub hg)
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h00 : (0 : ℝ) ≤ 0 := le_rfl
  obtain ⟨ψ0, hψ0⟩ := (torus d L 0 h00).exists_gs N
  have h0 := gam_free hψ0 j
  obtain ⟨V, hV, ⟨-, f, hf, f1, f2, f3⟩, -, g, hg', g1, g2, g3⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc _ _ hA hB
    (fun V hV => by
      obtain ⟨φ, hφ⟩ := (torus d L V hV.1).exists_gs N
      rcases le_total (s * N) (gam φ 0) with h | h
      · exact Or.inl ⟨hV, φ, hφ.mem, hφ.norm, vari_of_gs hφ, sub_nonneg.mpr h⟩
      · exact Or.inr ⟨hV, φ, hφ.mem, hφ.norm, vari_of_gs hφ, sub_nonneg.mpr h⟩)
    ⟨0, ⟨le_rfl, hU.trans hU0⟩, ⟨le_rfl, hU.trans hU0⟩, ψ0, hψ0.mem, hψ0.norm, vari_of_gs hψ0, by rw [h0]; nlinarith⟩
    ⟨U, ⟨hU, hU0⟩, ⟨hU, hU0⟩, ψ, hψ.mem, hψ.norm, vari_of_gs hψ, sub_nonneg.mpr hcon⟩
  obtain ⟨φ, hφ⟩ := (torus d L V hV.1).exists_gs N
  have e1 := gam_of_vari hφ hf f1 f2 0
  have e2 := gam_of_vari hφ hg' g1 g2 0
  have e3 : gam φ 0 = s * N := le_antisymm (by rw [← e2]; exact sub_nonneg.mp g3) (by rw [← e1]; exact sub_nonneg.mp f3)
  rcases hV.1.eq_or_lt with h | h
  · subst h
    rw [gam_free hφ j] at e3; nlinarith
  · exact hex V hV.1 φ h hV.2 hφ e3
end closed
end BoseHubbard
