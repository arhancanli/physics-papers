import Doped.Final
import Doped.Symmetry

/-!
# Controls

* `ham_number`: the Hamiltonian conserves the number of electrons.
* `hop_state`: an explicit normalised state that `hop` sends to another normalised state, with the coefficient `1`.
* `undoped_zero`: without doping the correlation is zero in every ground state.
* `no_hopping_zero`: for `t = 0` there are ground states with correlation zero at every doping.
* `exists_ground`: a normalised ground state exists for every number of electrons that occurs, if the space has finite dimension.
-/

open Finset
open scoped ComplexConjugate InnerProductSpace symmDiff
open PairOrder (Electrons hole)

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 4000

namespace Doped
open Slot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {L : ℕ} [NeZero L] {c : Orb L × Bool → H →L[ℂ] H} {vac : H}

section
variable (he : Electrons c vac)
include he

/-- **The Hamiltonian conserves the number of electrons.** -/
theorem ham_number (hL : 3 ≤ L) (J U K t : ℝ) : Commute (total c) (ham c J U K t) := by
  have b : ∀ v j, Commute (total c) (bond c v j - 1) := fun v j =>
    (Commute.sum_left _ _ _ fun a _ => (num_comm he _ _).add_right (num_comm he _ _)).sub_right (Commute.one_right _)
  have f : ∀ v i j, Commute (total c) (if i < j then faceOne c v i j - faceTurn c v i j else 0) := fun v i j => by
    by_cases h : i < j
    · rw [if_pos h]
      have h1 := faceTurn_number he v h.ne
      have h2 := h1.mul_right h1
      rw [(faceTurn_sq he hL v h.ne).1] at h2
      exact h2.sub_right h1
    · rw [if_neg h]; exact Commute.zero_right _
  have p : ∀ v j, Commute (total c) (hop c v j + star (hop c v j)) := fun v j =>
    (hop_number he v j).add_right (commute_star (by rw [star_total]; exact hop_number he v j))
  rewrite [ham]
  refine Commute.sub_right (Commute.add_right (Commute.add_right ?_ ?_) ?_) ?_ <;> refine Commute.smul_right ?_ _
  · exact Commute.sum_right _ _ _ fun v _ => (Commute.one_right _).sub_right (good_number he v)
  · exact Commute.sum_right _ _ _ fun v _ => Commute.sum_right _ _ _ fun j _ => (b v j).pow_right 2
  · exact Commute.sum_right _ _ _ fun v _ => Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => f v i j
  · exact Commute.sum_right _ _ _ fun v _ => Commute.sum_right _ _ _ fun j _ => p v j

omit he in
/-- The states of `Ne` electrons. -/
def sec (c : Orb L × Bool → H →L[ℂ] H) (Ne : ℕ) : Submodule ℂ H where
  carrier := {ψ | total c ψ = (Ne : ℂ) • ψ}
  add_mem' := fun {a b} ha hb => by
    have ha : total c a = (Ne : ℂ) • a := ha
    have hb : total c b = (Ne : ℂ) • b := hb
    show total c (a + b) = (Ne : ℂ) • (a + b)
    rw [map_add, ha, hb, smul_add]
  zero_mem' := by show total c 0 = (Ne : ℂ) • (0 : H); rw [map_zero, smul_zero]
  smul_mem' := fun r a ha => by
    have ha : total c a = (Ne : ℂ) • a := ha
    show total c (r • a) = (Ne : ℂ) • (r • a)
    rw [map_smul, ha, smul_comm]

/-- **A normalised ground state exists** whenever there is a state of `Ne` electrons, if the space has finite dimension. -/
theorem exists_ground [FiniteDimensional ℂ H] (hL : 3 ≤ L) (J U K t : ℝ) {Ne : ℕ} (hne : ∃ f ∈ sec c Ne, f ≠ 0) : ∃ Ψ, IsGround c (ham c J U K t) Ne Ψ := by
  have hs := ham_star he hL J U K t
  have hc := ham_number he hL J U K t
  generalize ham c J U K t = h at hs hc ⊢
  have iv : BoseHubbard.Inv (h : H →ₗ[ℂ] H) (sec c Ne) :=
    { sym := fun f g => by
        show ⟪h f, g⟫_ℂ = ⟪f, h g⟫_ℂ
        have := star_inner h f g
        rwa [hs] at this
      inv := fun f hf => by
        have hf : total c f = (Ne : ℂ) • f := hf
        show total c (h f) = (Ne : ℂ) • h f
        rw [← ContinuousLinearMap.mul_apply, hc.eq, ContinuousLinearMap.mul_apply, hf, map_smul]
      fin := inferInstance }
  have sp := iv.low_spec hne
  generalize BoseHubbard.low (h : H →ₗ[ℂ] H) (sec c Ne) = e at sp
  obtain ⟨⟨⟨f, f1, f2, f3⟩, -⟩, sp⟩ := sp
  have f1 : total c f = (Ne : ℂ) • f := f1
  have f3 : h f = (e : ℂ) • f := f3
  have n0 : 0 < ‖f‖ := norm_pos_iff.mpr f2
  refine ⟨((‖f‖⁻¹ : ℝ) : ℂ) • f, ?_, ?_, fun Φ a b => ?_⟩
  · rw [map_smul, f1, smul_comm]
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr n0), inv_mul_cancel₀ n0.ne']
  · have e1 : e * ‖Φ‖ ^ 2 ≤ (⟪Φ, h Φ⟫_ℂ).re := sp Φ a
    rw [b, one_pow, mul_one] at e1
    refine le_trans (le_of_eq ?_) e1
    rw [map_smul, f3, inner_smul_left, inner_smul_right, inner_smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, re_self]
    field_simp
end

section
variable (he : Electrons c vac)
include he

theorem basis_norm (σ : Bd L) : ‖PX c (pic σ) vac‖ = 1 := by
  have h := congrArg Complex.re (basis_inner he σ σ)
  rw [if_pos rfl, re_self, Complex.one_re] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

/-- **`hop` is not zero.** On the bond `(v, j)`: a normalised state with a hole at `v` and none at `v + step j` goes to a normalised state. -/
theorem hop_state (hL : 3 ≤ L) (v : Site L) (j : Fin 3) : ∃ σ : Bd L, ‖PX c (pic σ) vac‖ = 1 ∧ hop c v j (PX c (pic σ) vac) = PX c (pic (σ + bd v j)) vac ∧
    ‖PX c (pic (σ + bd v j)) vac‖ = 1 := by
  have hv := ne_step hL v j
  have hw : v + step j + step j ≠ v := fun e => by
    rw [add_assoc] at e
    exact step_add_ne hL j j (left_eq_add.mp e.symm)
  obtain ⟨σ, hσ⟩ := exists_bdr (fun u => (if u = v then (1 : ZMod 2) else 0) + if u = v + step j + step j then 1 else 0) (by
    rw [sum_add_distrib, sum_ite_eq' univ v, sum_ite_eq' univ (v + step j + step j)]; simp; decide)
  refine ⟨σ, basis_norm he σ, ?_, basis_norm he _⟩
  rw [← ContinuousLinearMap.mul_apply, hop_pic he hL, if_pos]
  rw [hσ, hσ, if_pos rfl, if_neg hw.symm, if_neg hv.symm, if_neg (ne_step hL (v + step j) j)]; decide

/-- `pairOut` empties the site orbital at `v` and acts only if it was full. -/
theorem num_pairOut (v : Site L) (j : Fin 3) : num c (v, site) * pairOut c v j = 0 ∧ pairOut c v j * num c (v, site) = pairOut c v j := by
  have s1 : ∀ A' ∈ evens, ∀ A, num c (v, site) * swap c v A' A = if site ∈ A' then swap c v A' A else 0 := fun A' hA' A => by
    rw [swap_eq he, ← mul_assoc, num_X he v hA']; split_ifs <;> simp
  constructor
  · simp only [pairOut, mul_sum]
    refine sum_eq_zero fun A hA => sum_eq_zero fun B hB => ?_
    split_ifs with h
    · rw [← mul_assoc, s1 _ (toggle_even A hA site (fwd j) (by simp)), if_neg, zero_mul]
      rw [toggle_mem]; simp [h.1]
    · exact mul_zero _
  · simp only [pairOut, sum_mul]
    refine sum_congr rfl fun A hA => sum_congr rfl fun B hB => ?_
    split_ifs with h
    · by_cases hv : v = v + step j
      · -- not used for `L ≥ 3`; on a torus of side one both factors stand at the same site
        have h2 := congrArg star (s1 B hB (B ∆ {site, bwd j}))
        have e : star (swap c v B (B ∆ {site, bwd j})) = swap c v (B ∆ {site, bwd j}) B := by rw [swap_eq he, swap_eq he, star_mul, star_star]
        rw [star_mul, star_num, e, if_pos h.2.1, e] at h2
        rw [← hv, mul_assoc, h2]
      · have h2 := congrArg star (s1 A hA (A ∆ {site, fwd j}))
        have e : star (swap c v A (A ∆ {site, fwd j})) = swap c v (A ∆ {site, fwd j}) A := by rw [swap_eq he, swap_eq he, star_mul, star_star]
        rw [star_mul, star_num, e, if_pos h.1, e] at h2
        have cm : Commute (num c (v, site)) (swap c (v + step j) (B ∆ {site, bwd j}) B) := (on_num he (T := at' v) rfl).comm (on_swap he _ _ _) (at_disj hv)
        rw [mul_assoc, ← cm.eq, ← mul_assoc, h2]
    · exact zero_mul _

/-- If the site orbital at `v'` is surely full or surely empty, the correlation of two disjoint bonds is zero. -/
theorem corr_zero {Ψ : H} {v v' : Site L} {j j' : Fin 3} (h1 : v' ≠ v) (h2 : v' ≠ v + step j) (h : num c (v', site) Ψ = Ψ ∨ num c (v', site) Ψ = 0) :
    ⟪Ψ, star (pairOut c v j) (pairOut c v' j' Ψ)⟫_ℂ = 0 := by
  obtain ⟨n1, n2⟩ := num_pairOut he v' j'
  rcases h with h | h
  · have cm : Commute (num c (v', site)) (pairOut c v j) := (on_num he (T := at' v') rfl).comm
      (On.sum _ fun A _ => On.sum _ fun B _ => by
        split_ifs
        exacts [((on_swap he v _ _).mono Set.subset_union_left).mul ((on_swap he (v + step j) _ _).mono Set.subset_union_right), On.zero] :
        On c (at' v ∪ at' (v + step j)) (pairOut c v j)) (Set.disjoint_union_right.mpr ⟨at_disj h1, at_disj h2⟩)
    have e : pairOut c v j Ψ = num c (v', site) (pairOut c v j Ψ) := by rw [← ContinuousLinearMap.mul_apply, cm.eq, ContinuousLinearMap.mul_apply, h]
    rw [inner_star, e]
    nth_rewrite 1 [← star_num (c := c)]
    rw [star_inner, ← ContinuousLinearMap.mul_apply, n1]; simp
  · rw [← n2, ContinuousLinearMap.mul_apply, h, map_zero, map_zero, inner_zero_right]

theorem col_zero_of (v : Site L) (k : Fin 3) {x : H} (h : ∀ κ : Site L → Fin 3, κ v = k → Q c κ x = 0) : col c v k x = 0 := by
  have h1 : col c v k (∑ κ, Q c κ x) = 0 := by
    rw [map_sum]
    refine sum_eq_zero fun κ _ => ?_
    rw [col_Q_ap he]
    by_cases e : κ v = k
    · rw [if_pos e, h κ e]
    · rw [if_neg e]
  rwa [sum_Q he x] at h1

/-- **Without doping there is no pair order**, in any ground state. -/
theorem undoped_zero (hL : 3 ≤ L) {J U K t : ℝ} (ht : 0 < t) (hJ : 6 * t < J) (hU : 6 * t < U) (hK : 0 ≤ K) {Ψ : H}
    (hΨ : IsGround c (ham c J U K t) (4 * Fintype.card (Site L)) Ψ) (v : Site L) (j : Fin 3) (v' : Site L) (j' : Fin 3)
    (hd : Disjoint ({v, v + step j} : Finset (Site L)) {v', v' + step j'}) : ⟪Ψ, star (pairOut c v j) (pairOut c v' j' Ψ)⟫_ℂ = 0 := by
  obtain ⟨-, -, h1, h2, -⟩ := ground_good he hL ht hJ hU hK (Nh := 0) (Nat.zero_add _) (Nat.zero_le _) (by decide) hΨ
  simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton, not_or] at hd
  refine corr_zero he (Ne.symm hd.1.1) (Ne.symm hd.2.1) (Or.inl ?_)
  have c1 : col c v' 1 Ψ = 0 := col_zero_of he v' 1 fun κ h => h2 κ fun h3 => by
    have h4 : v' ∈ Cl κ 1 := mem_Cl.mpr h
    rw [card_eq_zero.mp h3] at h4
    exact absurd h4 (notMem_empty _)
  have c0 : col c v' 0 Ψ = 0 := col_zero_of he v' 0 fun κ h => h1 κ ⟨v', h⟩
  have c2 : col c v' 2 Ψ = Ψ := by
    have h5 : ∑ k, col c v' k Ψ = Ψ := by
      have := congrArg (fun Z : H →L[ℂ] H => Z Ψ) (col_sum he v')
      beta_reduce at this
      rwa [ContinuousLinearMap.sum_apply, ContinuousLinearMap.one_apply] at this
    rwa [Fin.sum_univ_three, c0, c1, zero_add, zero_add] at h5
  have h6 := congrArg (fun Z : H →L[ℂ] H => Z Ψ) (num_col he v').2
  beta_reduce at h6
  rwa [ContinuousLinearMap.mul_apply, c2] at h6

/-- **Without hopping there is no pair order**: at every even number of holes there is a ground state whose correlations vanish. -/
theorem no_hopping_zero (hL : 3 ≤ L) {J U K : ℝ} (hJ : 0 ≤ J) (hU : 0 ≤ U) (hK : 0 ≤ K) {Nh Ne : ℕ} (hN : Nh + Ne = 4 * Fintype.card (Site L))
    (hNh : Nh ≤ Fintype.card (Site L)) (hev : Even Nh) : ∃ Ψ, IsGround c (ham c J U K 0) Ne Ψ ∧ ∀ (v : Site L) (j : Fin 3) (v' : Site L) (j' : Fin 3),
      Disjoint ({v, v + step j} : Finset (Site L)) {v', v' + step j'} → ⟪Ψ, star (pairOut c v j) (pairOut c v' j' Ψ)⟫_ℂ = 0 := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Site L))) (n := Nh) (by simpa using hNh)
  set u : Finset (Site L) → ℝ := fun T => if T = S then 1 else 0 with hu
  have hs : ∀ T, #T ≠ Nh → u T = 0 := fun T hT => if_neg fun e => hT (by rw [e, hS])
  set Φ := Ph c vac u with hΦ
  have n0 : 0 < ‖Φ‖ := by
    refine norm_pos_iff.mpr fun h0 => ?_
    have h1 := Ph_norm he (c := c) (vac := vac) u
    rw [← hΦ, h0, norm_zero] at h1
    obtain ⟨σ, hσ⟩ := exists_bdr (fun v => if v ∈ S then (1 : ZMod 2) else 0) (by
      rw [sum_ite_mem, univ_inter, sum_const, hS, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff]; exact hev.two_dvd)
    have h2 : holes σ = S := by ext v; rw [mem_holes, hσ]; by_cases h : v ∈ S <;> simp [h]
    have h3 : u (holes σ) ^ 2 = 0 := (sum_eq_zero_iff_of_nonneg fun τ _ => sq_nonneg (u (holes τ))).mp (by rw [← h1]; norm_num) σ (mem_univ _)
    rw [h2, hu] at h3; simp at h3
  have nS : ∀ v, num c (v, site) Φ = Φ ∨ num c (v, site) Φ = 0 := fun v => by
    have e : num c (v, site) Φ = (if v ∈ S then (0 : ℂ) else 1) • Φ := by
      rw [hΦ, Ph, map_sum, smul_sum]
      refine sum_congr rfl fun σ _ => ?_
      by_cases h : holes σ = S
      · rw [map_smul, ← ContinuousLinearMap.mul_apply, num_PX he (pic_even σ), smul_comm]
        congr 1
        simp only [mem_site, ← h, mem_holes]
        rcases zm (bdr σ v) with a | a <;> simp [a]
      · have : u (holes σ) = 0 := if_neg h
        rw [this]; simp
    rw [e]; split_ifs
    · right; exact zero_smul _ _
    · left; exact one_smul _ _
  have hz : ham c J U K 0 Φ = 0 := by
    have g1 : ∀ v, (1 - good c v) Φ = 0 := fun v => by
      rw [ContinuousLinearMap.sub_apply, hΦ, Ph_fix he (fun σ => good_PX he (pic_even σ) v)]; simp
    have g2 : ∀ v j, ((bond c v j - 1) ^ 2 : H →L[ℂ] H) Φ = 0 := fun v j => by
      have h2 : (bond c v j - 1) Φ = 0 := by
        rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hΦ, Ph_fix he (fun σ => bond_pic he hL σ v j), sub_self]
      rw [sq, ContinuousLinearMap.mul_apply, h2, map_zero]
    have g3 : ∀ v i j, (if i < j then faceOne c v i j - faceTurn c v i j else 0) Φ = 0 := fun v i j => by
      split_ifs with h
      · rw [ContinuousLinearMap.sub_apply, hΦ, Ph_fix he (fun σ => faceOne_pic he hL σ v h.ne), Ph_face he hL v h.ne u, sub_self]
      · rfl
    simp only [ham, ContinuousLinearMap.sub_apply _ (_ • _), ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, g1, g2, g3]
    simp
  refine ⟨((‖Φ‖⁻¹ : ℝ) : ℂ) • Φ, ⟨?_, ?_, fun Θ _ _ => ?_⟩, fun v j v' j' hd => ?_⟩
  · rw [map_smul, hΦ, Ph_number he hL hN hs, smul_comm]
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr n0), inv_mul_cancel₀ n0.ne']
  · rw [map_smul, hz, smul_zero, inner_zero_right, ham_re he]
    have g0 : 0 ≤ ∑ v, (⟪Θ, (1 - good c v) Θ⟫_ℂ).re := sum_nonneg fun v _ => by rw [good_cost he]; positivity
    have b0 : 0 ≤ ∑ v, ∑ j, (⟪Θ, ((bond c v j - 1) ^ 2 : H →L[ℂ] H) Θ⟫_ℂ).re := sum_nonneg fun v _ => sum_nonneg fun j _ => bond_nonneg he v j Θ
    have w0 : 0 ≤ ∑ v, ∑ i, ∑ j, (if i < j then (⟪Θ, (faceOne c v i j - faceTurn c v i j) Θ⟫_ℂ).re else 0) :=
      sum_nonneg fun v _ => sum_nonneg fun i _ => sum_nonneg fun j _ => by
        split_ifs with h
        exacts [face_nonneg hL he v h.ne Θ, le_rfl]
    have k0 : 0 ≤ K / 2 := by linarith
    rw [Complex.zero_re]
    have := mul_nonneg hJ g0
    have := mul_nonneg hU b0
    have := mul_nonneg k0 w0
    linarith
  · simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton, not_or] at hd
    refine corr_zero he (fun e => hd.1.1 e.symm) (fun e => hd.2.1 e.symm) ?_
    rcases nS v' with h | h
    · left; rw [map_smul, h]
    · right; rw [map_smul, h, smul_zero]
end

end Doped
