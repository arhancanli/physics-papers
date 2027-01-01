import Doped.Controls

/-!
# The controls on the Fock space

* `fock_ground`: on the Fock space a normalised ground state exists for every number of electrons up to the number of modes, for all couplings.
* `premises_met`: all premises of the theorem hold together for an explicit choice: `J = U = 7`, `K = 0`, `t = 1`, doping `1/2`, sides `2 m`.
* `zero_doping_false`: the statement at doping `0` is false.  `zero_hopping_false`: the statement with `t = 0` is false.
-/

open Finset
open scoped ComplexConjugate InnerProductSpace
open PairOrder (Electrons)

namespace Doped
open Slot

section Fock
variable (L : ℕ) [NeZero L]

/-- The Fock space of all modes, and its annihilation operators. -/
abbrev FockSp := EuclideanSpace ℂ (Finset (Orb L × Bool))
noncomputable def rk (i : Orb L × Bool) : ℕ := (Fintype.equivFin (Orb L × Bool) i : ℕ)
noncomputable def fock (i : Orb L × Bool) : FockSp L →L[ℂ] FockSp L := PairOrder.ann (rk L) i
theorem rk_inj : Function.Injective (rk L) := fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)
theorem fock_electrons : Electrons (fock L) (EuclideanSpace.single ∅ 1) := PairOrder.electrons_fock (rk_inj L)

theorem occ_fock (i : Orb L × Bool) (ψ : FockSp L) (S : Finset (Orb L × Bool)) : PairOrder.occ (fock L) i ψ S = if i ∈ S then ψ S else 0 := by
  rw [PairOrder.occ, ContinuousLinearMap.mul_apply, fock, PairOrder.star_ann, PairOrder.cre_apply]
  by_cases h : i ∈ S
  · rw [if_pos h, if_pos h, PairOrder.ann_apply, if_neg (notMem_erase i S), insert_erase h]
    have h1 : PairOrder.sgn (rk L) i S = PairOrder.sgn (rk L) i (S.erase i) := by
      conv_lhs => rw [← insert_erase h]
      rw [PairOrder.sgn_insert (rk L) (notMem_erase i S)]; simp
    rw [h1, ← mul_assoc, PairOrder.sgn_mul_self, one_mul]
  · rw [if_neg h, if_neg h]

/-- The value of a state at one configuration. -/
def apS (S : Finset (Orb L × Bool)) : FockSp L →ₗ[ℂ] ℂ := { toFun := fun g => g S, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem total_fock (ψ : FockSp L) (S : Finset (Orb L × Bool)) : total (fock L) ψ S = (#S : ℂ) * ψ S := by
  have h : total (fock L) = ∑ i : Orb L × Bool, PairOrder.occ (fock L) i := by
    rw [total, Fintype.sum_prod_type (f := fun i : Orb L × Bool => PairOrder.occ (fock L) i)]; exact sum_congr rfl fun a _ => by rw [Fintype.sum_bool]; rfl
  have h1 : apS L S (total (fock L) ψ) = ∑ i : Orb L × Bool, apS L S (PairOrder.occ (fock L) i ψ) := by rw [h, ContinuousLinearMap.sum_apply, map_sum]
  have h2 : ∀ i, apS L S (PairOrder.occ (fock L) i ψ) = if i ∈ S then ψ S else 0 := fun i => occ_fock L i ψ S
  rw [sum_congr rfl fun i _ => h2 i, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul] at h1
  exact h1

/-- There are states of `Ne` electrons for every `Ne` up to the number of modes. -/
theorem fock_sec {Ne : ℕ} (hNe : Ne ≤ Fintype.card (Orb L × Bool)) : ∃ f ∈ sec (fock L) Ne, f ≠ 0 := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Orb L × Bool))) (n := Ne) (by simpa using hNe)
  refine ⟨EuclideanSpace.single S 1, ?_, by simp⟩
  show total (fock L) (EuclideanSpace.single S 1) = (Ne : ℂ) • EuclideanSpace.single S (1 : ℂ)
  refine PiLp.ext fun T => ?_
  rw [total_fock]
  show _ = (Ne : ℂ) * (EuclideanSpace.single S (1 : ℂ) : FockSp L) T
  by_cases hT : T = S
  · rw [hT, hS]
  · simp [hT]

/-- **A normalised ground state exists for every number of electrons up to the number of modes, `14 L³`.** -/
theorem fock_ground (hL : 3 ≤ L) (J U K t : ℝ) {Ne : ℕ} (hNe : Ne ≤ 14 * L ^ 3) : ∃ Ψ, IsGround (fock L) (ham (fock L) J U K t) Ne Ψ := by
  refine exists_ground (fock_electrons L) hL J U K t (fock_sec L ?_)
  have h1 : Fintype.card Slot = 7 := by decide
  have h2 : Fintype.card (Site L) = L ^ 3 := by simp [ZMod.card]
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, h1, h2]; omega
end Fock

/-- Two disjoint bonds. -/
theorem two_bonds {L : ℕ} [NeZero L] (hL : 3 ≤ L) : Disjoint ({(0 : Site L), 0 + step 0} : Finset (Site L)) {(0 : Site L) + step 1, 0 + step 1 + step 0} := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := corners hL (show (0 : Fin 3) ≠ 1 by decide) (0 : Site L)
  rw [add_right_comm] at h2 h3 h6
  simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton, not_or]
  exact ⟨⟨h4, h2⟩, h5, h3⟩

/-- **All premises of the theorem can be met together**, for arbitrarily large lattices. -/
theorem premises_met (L₀ : ℕ) : ∃ (L : ℕ) (_ : NeZero L), L₀ ≤ L ∧ ∃ Ne : ℕ, Even Ne ∧ doping L Ne = 1 / 2 ∧
    (0 : ℝ) < 1 ∧ 6 * (1 : ℝ) < 7 ∧ (0 : ℝ) ≤ 0 ∧ Electrons (fock L) (EuclideanSpace.single ∅ 1) ∧ ∃ Ψ, IsGround (fock L) (ham (fock L) 7 7 0 1) Ne Ψ := by
  refine ⟨2 * (L₀ + 2), ⟨by omega⟩, by omega, 28 * (L₀ + 2) ^ 3, Even.mul_right (by decide) _, ?_, by norm_num, by norm_num, le_rfl, ?_, ?_⟩
  · rw [doping]; push_cast
    have : (0 : ℝ) < L₀ + 2 := by positivity
    field_simp; norm_num
  · haveI : NeZero (2 * (L₀ + 2)) := ⟨by omega⟩
    exact fock_electrons _
  · haveI : NeZero (2 * (L₀ + 2)) := ⟨by omega⟩
    refine fock_ground _ (by omega) 7 7 0 1 ?_
    have : (2 * (L₀ + 2)) ^ 3 = 8 * (L₀ + 2) ^ 3 := by ring
    rw [this]; omega

/-- **The statement at doping zero is false.** -/
theorem zero_doping_false : ¬ ∃ κ : ℝ, 0 < κ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∀ J U K t : ℝ, 0 < t → 6 * t < J → 6 * t < U → 0 ≤ K → ∀ (c : Orb L × Bool → FockSp L →L[ℂ] FockSp L) (vac : FockSp L),
      Electrons c vac → ∀ Ne : ℕ, Even Ne → doping L Ne = 0 → ∀ Ψ, IsGround c (ham c J U K t) Ne Ψ →
        ∀ (v : Site L) (j : Fin 3) (v' : Site L) (j' : Fin 3), Disjoint ({v, v + step j} : Finset (Site L)) {v', v' + step j'} →
        κ ≤ (⟪Ψ, star (pairOut c v j) (pairOut c v' j' Ψ)⟫_ℂ).re := by
  rintro ⟨κ, κ0, L₀, h⟩
  haveI : NeZero (L₀ + 3) := ⟨by omega⟩
  have hL : 3 ≤ L₀ + 3 := by omega
  have hc : Fintype.card (Site (L₀ + 3)) = (L₀ + 3) ^ 3 := by simp [ZMod.card]
  obtain ⟨Ψ, hΨ⟩ := fock_ground (L₀ + 3) hL 7 7 0 1 (Ne := 4 * Fintype.card (Site (L₀ + 3))) (by rw [hc]; omega)
  have hd := two_bonds hL
  have := h (L₀ + 3) (by omega) 7 7 0 1 (by norm_num) (by norm_num) (by norm_num) le_rfl (fock (L₀ + 3)) _ (fock_electrons _) _ (Even.mul_right (by decide) _)
    (by rw [doping, hc]; push_cast; simp) Ψ hΨ 0 0 (0 + step 1) 0 hd
  rw [undoped_zero (fock_electrons _) hL (by norm_num) (by norm_num) (by norm_num) le_rfl hΨ _ _ _ _ hd, Complex.zero_re] at this
  linarith

/-- **The statement without hopping, `t = 0`, is false**, already at doping `1/2`. -/
theorem zero_hopping_false : ¬ ∃ κ : ℝ, 0 < κ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∀ J U K : ℝ, 0 < J → 0 < U → 0 ≤ K → ∀ (c : Orb L × Bool → FockSp L →L[ℂ] FockSp L) (vac : FockSp L),
      Electrons c vac → ∀ Ne : ℕ, Even Ne → doping L Ne = 1 / 2 → ∀ Ψ, IsGround c (ham c J U K 0) Ne Ψ →
        ∀ (v : Site L) (j : Fin 3) (v' : Site L) (j' : Fin 3), Disjoint ({v, v + step j} : Finset (Site L)) {v', v' + step j'} →
        κ ≤ (⟪Ψ, star (pairOut c v j) (pairOut c v' j' Ψ)⟫_ℂ).re := by
  rintro ⟨κ, κ0, L₀, h⟩
  haveI : NeZero (2 * (L₀ + 2)) := ⟨by omega⟩
  have hL : 3 ≤ 2 * (L₀ + 2) := by omega
  have hc : Fintype.card (Site (2 * (L₀ + 2))) = 8 * (L₀ + 2) ^ 3 := by simp [ZMod.card]; ring
  obtain ⟨Ψ, hΨ, h0⟩ := no_hopping_zero (fock_electrons (2 * (L₀ + 2))) hL (J := 1) (U := 1) (K := 0) zero_le_one zero_le_one le_rfl
    (Nh := 4 * (L₀ + 2) ^ 3) (Ne := 28 * (L₀ + 2) ^ 3) (by rw [hc]; ring) (by rw [hc]; omega) (Even.mul_right (by decide) _)
  have hd := two_bonds hL
  have := h (2 * (L₀ + 2)) (by omega) 1 1 0 one_pos one_pos le_rfl (fock (2 * (L₀ + 2))) _ (fock_electrons _) (28 * (L₀ + 2) ^ 3) (Even.mul_right (by decide) _)
    (by
      rw [doping]; push_cast
      have : (0 : ℝ) < L₀ + 2 := by positivity
      field_simp; norm_num) Ψ hΨ 0 0 (0 + step 1) 0 hd
  rw [h0 _ _ _ _ hd, Complex.zero_re] at this
  linarith

end Doped
