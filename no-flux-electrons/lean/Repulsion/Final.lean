/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Repulsion.Five
import Measurement.LocalExplicit
import Final.Plain
import Pairs.HalfFilling

/-!
# Lattice electrons with the same repulsion on every site, and with site energies: no magnetic flux below `H₁`
The general theorem `EM.electrons_local_ex` applied to the five-site block (`RB.five`), then the same steps as for block (II): `noFluxBelow`, `noFluxBelowHalf`, `fluxAbove`.
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder Real

attribute [-instance] instDecidableEqLex

noncomputable section

namespace RB
open ElectronFlux (Ee kf om H_eq lowest_shift min_shift)
open NoFlux (Bond Plaq IsMinimiser H₁)

/-- The lowest energy of one block. -/
def EV : ℝ := five.choose
/-- The block operator with the lowest energy subtracted, and its structure. -/
def κE : FreeAlgebra ℝ (Orb5 × Orb5) := κV EV
def PBV : EF.PB κE ωV := five.choose_spec.choose
theorem PBV_num : 13 ≤ PBV.J0 ∧ 0 ≤ PBV.an ∧ PBV.an ≤ 1 / 4 := five.choose_spec.choose_spec
theorem blk_two {m : Type} [Fintype m] [DecidableEq m] (c : Orb5 → Matrix m m ℂ) : EF.blk c κE = EF.blk c (kf blockV) + (-EV : ℝ) • 1 := blk_κV EV c
theorem om_two : om blockV = ωV := rfl

theorem HA_two {L : Fin d → ℕ} [∀ μ, NeZero (L μ)] (Js : Bool → ℝ) (A : GD.Bnd L → ℝ) :
    EF.HA κE ωV Js A = EF.HA (kf blockV) (om blockV) Js A + (((Fintype.card (GD.Blk L) * (-EV) : ℝ)) : ℂ) • 1 := by
  unfold EF.HA
  rw [om_two, sum_congr rfl fun x _ => blk_two (EF.cB x), sum_add_distrib, sum_const, card_univ, add_sub_right_comm]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Complex.coe_smul]

variable {n : ℕ} [NeZero n]
/-- The energy of the statement and the energy of the proof differ by a constant. -/
theorem Ee_two (lam : ℝ) (A : NoFlux.Bond (2 * n) → ℝ) :
    EF.Eel (n := n) κE ωV lam A = Ee (n := n) blockV lam A + Fintype.card (GD.Blk fun _ : Fin 3 => n) * (-EV) := by
  have h1 := EF.Eel_spec (n := n) PBV.herm ωV lam A
  rw [HA_two] at h1
  have h2 := lowest_shift h1
  have h3 : Ee (n := n) blockV lam A = EF.Eel (n := n) κE ωV lam A - Fintype.card (GD.Blk fun _ : Fin 3 => n) * (-EV) := by
    unfold Ee OpIneq.E
    rw [H_eq]
    exact h2.csInf_eq
  rw [h3]; ring

/-- **No magnetic flux below `H₁`** for the five-site block with repulsion, `1/H₁ = 1/π + 10⁵ π/(g² lam²)`. -/
def NoFluxBelow : Prop := ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ g h : ℝ, 0 < g → |h| < H₁ g (lam ^ 2 / 100000) →
  ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n → IsMinimiser 2 (Ee (n := n) blockV lam) g h 0 0 ∧
    ∀ (A : Bond (2 * n) → ℝ) (B : Plaq (2 * n) → ℝ), IsMinimiser 2 (Ee (n := n) blockV lam) g h A B →
      (∀ p, B p = 0) ∧ Ee (n := n) blockV lam A = Ee (n := n) blockV lam 0

/-- **A field above `2π`.**  For the same electrons, every `lam ≥ 0` and every torus: if `|h| > 2π`, every state of least energy has `B ≠ 0` on some plaquette. -/
def FluxAbove : Prop := ∀ (lam g h : ℝ) (n : ℕ) [NeZero n], 0 ≤ lam → 0 < g → 2 * π < |h| →
  ∀ (A : Bond (2 * n) → ℝ) (B : Plaq (2 * n) → ℝ), IsMinimiser 2 (Ee (n := n) blockV lam) g h A B → ∃ p, B p ≠ 0

/-- The hypothesis: the local inequality for the block with repulsion, with `a = lam²/10⁵`. -/
def LocalII : Prop := ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n], 10000000000 ≤ 2 * n →
  NoFlux.LocalMatter (EF.Eel (n := n) κE ωV lam) (lam ^ 2 / 100000) C
theorem core {lam C g h : ℝ} (l0 : 0 < lam) (hg : 0 < g) (hh : |h| < NoFlux.H₁ g (lam ^ 2 / 100000))
    (hloc : ∀ (n : ℕ) [NeZero n], 10000000000 ≤ 2 * n → NoFlux.LocalMatter (EF.Eel (n := n) κE ωV lam) (lam ^ 2 / 100000) C) :
    ∃ n₀ : ℕ, 5000000000 ≤ n₀ ∧ ∀ (n : ℕ) [NeZero n], n₀ ≤ n → NoFlux.IsMinimiser 2 (Ee (n := n) blockV lam) g h 0 0 ∧
      ∀ (A : NoFlux.Bond (2 * n) → ℝ) (B : NoFlux.Plaq (2 * n) → ℝ), NoFlux.IsMinimiser 2 (Ee (n := n) blockV lam) g h A B →
        (∀ p, B p = 0) ∧ EF.Eel (n := n) κE ωV lam A = EF.Eel (n := n) κE ωV lam 0 := by
  refine ⟨max 5000000000 (⌈C * g ^ 2 / (2 * Real.pi * (NoFlux.H₁ g (lam ^ 2 / 100000) - |h|))⌉₊ + 1), le_max_left _ _, fun n _ hn => ?_⟩
  have n1 : 5000000000 ≤ n := (le_max_left _ _).trans hn
  have n2 : ⌈C * g ^ 2 / (2 * Real.pi * (NoFlux.H₁ g (lam ^ 2 / 100000) - |h|))⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
  have h2 := hloc n (by omega)
  obtain ⟨k1, k2⟩ := EF.electrons_no_flux PBV.herm PBV.orth PBV.ph PBV.fix l0.le (by positivity) hg h2.2 hh (lt_of_le_of_lt (Nat.le_ceil _) (by
    have h3 : ((⌈C * g ^ 2 / (2 * Real.pi * (NoFlux.H₁ g (lam ^ 2 / 100000) - |h|))⌉₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast n2
    have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith))
  exact ⟨(min_shift (Ee_two lam)).1 k1, fun A B hm => k2 A B ((min_shift (Ee_two lam)).2 hm)⟩

/-- **The plain statement follows from the local inequality** for the block with repulsion. -/
theorem plain_of_local (H : LocalII) : NoFluxBelow := by
  obtain ⟨lam₀, h0, H⟩ := H
  refine ⟨lam₀, h0, fun lam l0 l1 g h hg hh => ?_⟩
  obtain ⟨C, -, hloc⟩ := H lam l0 l1
  obtain ⟨n₀, -, h1⟩ := core l0 hg hh hloc
  refine ⟨n₀, fun n _ hn => ⟨(h1 n hn).1, fun A B hm => ?_⟩⟩
  obtain ⟨k3, k4⟩ := (h1 n hn).2 A B hm
  rw [Ee_two, Ee_two] at k4
  exact ⟨k3, add_right_cancel k4⟩
/-- **Above `2π` every minimiser has a field** (no hypothesis). -/
theorem fluxAbove : FluxAbove := fun _ _ _ _ _ hlam hg hh A B hm =>
  EF.electrons_flux_above PBV.herm PBV.orth PBV.ph PBV.fix hlam hg hh A B ((min_shift (Ee_two _)).2 hm)
/-- The lowest energy of the electrons in the gauge field `A` with exactly `5 (2n)³` electrons: half filling. -/
def Ehalf (B : OpIneq.Block 5) (lam : ℝ) {n : ℕ} [NeZero n] (A : Bond (2 * n) → ℝ) : ℝ :=
  sInf {e : ℝ | ∃ ψ : Finset (OpIneq.Mode (fun _ : Fin 3 => n) 5) → ℂ, ψ ≠ 0 ∧ (∀ ξ, ψ ξ ≠ 0 → ξ.card = 5 * (2 * n) ^ 3) ∧
    OpIneq.H (L := fun _ : Fin 3 => n) B lam (fun b => A (b.1, b.2)) *ᵥ ψ = (e : ℂ) • ψ}
/-- **No magnetic flux below `H₁`, at exactly half filling.** -/
def NoFluxBelowHalf : Prop := ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ g h : ℝ, 0 < g → |h| < H₁ g (lam ^ 2 / 100000) →
  ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n → IsMinimiser 2 (Ehalf (n := n) blockV lam) g h 0 0 ∧
    ∀ (A : Bond (2 * n) → ℝ) (B : Plaq (2 * n) → ℝ), IsMinimiser 2 (Ehalf (n := n) blockV lam) g h A B → ∀ p, B p = 0

theorem eig_shift {m : Type} [Fintype m] [DecidableEq m] (K : Matrix m m ℂ) (w : m → ℂ) (x c : ℝ) : (K + (c : ℂ) • 1) *ᵥ w = ((x + c : ℝ) : ℂ) • w ↔ K *ᵥ w = (x : ℂ) • w := by
  rw [add_mulVec, smul_mulVec, one_mulVec, Complex.ofReal_add, add_smul]; exact add_left_inj _

variable {n : ℕ} [NeZero n]
theorem card_two (ξ : Finset (GD.Blk (fun _ : Fin 3 => n) ×ₗ Orb5)) : 2 * ξ.card = Fintype.card (GD.Blk (fun _ : Fin 3 => n) ×ₗ Orb5) ↔ ξ.card = 5 * (2 * n) ^ 3 := by
  have h0 : Fintype.card (Fin 3 → ZMod (2 * n)) = (2 * n) ^ 3 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have e0 : GD.Blk (fun _ : Fin 3 => n) ≃ (Fin 3 → ZMod (2 * n)) := Equiv.refl _
  have h1 : Fintype.card (GD.Blk fun _ : Fin 3 => n) = (2 * n) ^ 3 := (Fintype.card_congr e0).trans h0
  have h2 : Fintype.card Orb5 = 10 := (Fintype.card_congr (ofLex : Fin 5 ×ₗ Bool ≃ Fin 5 × Bool)).trans (by simp)
  rw [EF.card_modes, h1, h2]
  generalize (2 * n) ^ 3 = N
  constructor <;> intro h <;> omega

theorem Ehalf_two {lam : ℝ} (hlam : 0 ≤ lam) (A : Bond (2 * n) → ℝ) :
    EF.Eh (n := n) κE ωV lam A = Ehalf (n := n) blockV lam A + Fintype.card (GD.Blk fun _ : Fin 3 => n) * (-EV) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Fintype.card (GD.Blk fun _ : Fin 3 => n) * (-EV) := ⟨_, rfl⟩
  obtain ⟨S₁, hS₁⟩ : ∃ S : Set ℝ, S = {e : ℝ | ∃ v : Finset (GD.Blk (fun _ : Fin 3 => n) ×ₗ Orb5) → ℂ, v ≠ 0 ∧ (∀ S, v S ≠ 0 → 2 * S.card = Fintype.card (GD.Blk (fun _ : Fin 3 => n) ×ₗ Orb5)) ∧
    EF.HA (L := fun _ : Fin 3 => n) κE ωV (fun _ => lam) (EF.toBnd A) *ᵥ v = (e : ℂ) • v} := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S : Set ℝ, S = {e : ℝ | ∃ ψ : Finset (OpIneq.Mode (fun _ : Fin 3 => n) 5) → ℂ, ψ ≠ 0 ∧ (∀ ξ, ψ ξ ≠ 0 → ξ.card = 5 * (2 * n) ^ 3) ∧
    OpIneq.H (L := fun _ : Fin 3 => n) blockV lam (fun b => A (b.1, b.2)) *ᵥ ψ = (e : ℂ) • ψ} := ⟨_, rfl⟩
  have hS : S₁ = (OrderIso.addRight c) '' S₂ := by
    rw [hS₁, hS₂]; ext e; constructor
    · rintro ⟨v, hv, h1, h2⟩
      refine ⟨e - c, ⟨v, hv, fun ξ h => (card_two ξ).1 (h1 ξ h), ?_⟩, sub_add_cancel e c⟩
      rw [HA_two, ← hc] at h2
      rw [H_eq]
      exact (eig_shift _ v (e - c) c).1 (by rw [sub_add_cancel]; exact h2)
    · rintro ⟨x, ⟨v, hv, h1, h2⟩, rfl⟩
      refine ⟨v, hv, fun ξ h => (card_two ξ).2 (h1 ξ h), ?_⟩
      rw [H_eq] at h2
      rw [HA_two, ← hc]
      exact (eig_shift _ v x c).2 h2
  have n1 : S₁.Nonempty := by
    obtain ⟨v, hv, h1, -⟩ := EF.half_zero (n := n) PBV.herm PBV.orth PBV.ph PBV.fix hlam
    obtain ⟨S, hS⟩ : ∃ S, v S ≠ 0 := by by_contra hc; push_neg at hc; exact hv (funext hc)
    have hN : EF.Num 0 (EF.HA (L := fun _ : Fin 3 => n) κE ωV (fun _ => lam) (EF.toBnd A)) := by rw [← EF.Hb_eq]; exact EF.Num_Hb _ _ _ _
    obtain ⟨e, u, hu, h2, h3⟩ := EF.sector_exists (EF.HA_herm (L := fun _ : Fin 3 => n) PBV.herm ωV (fun _ => lam) (EF.toBnd A)) hN ⟨S, h1 S hS⟩
    rw [hS₁]; exact ⟨e, u, hu, h2, h3⟩
  have b2 : BddBelow S₂ := ⟨EF.Eel (n := n) κE ωV lam A - c, fun x hx => by
    have h1 : x + c ∈ S₁ := by rw [hS]; exact ⟨x, hx, rfl⟩
    rw [hS₁] at h1
    obtain ⟨v, hv, -, h2⟩ := h1
    have h3 := (EF.Eel_spec (n := n) PBV.herm ωV lam A).2 ⟨v, hv, h2⟩
    linarith⟩
  have n2 : S₂.Nonempty := by rw [hS] at n1; exact n1.of_image
  have h1 : EF.Eh (n := n) κE ωV lam A = sInf S₁ := by rw [hS₁]; rfl
  have h2 : Ehalf (n := n) blockV lam A = sInf S₂ := by rw [hS₂]; rfl
  rw [h1, h2, hS, ← (OrderIso.addRight c).map_csInf' n2 b2, ← hc]; rfl

/-- **Half filling: the plain statement follows from the local inequality.** -/
theorem half_of_local (H : LocalII) : NoFluxBelowHalf := by
  obtain ⟨lam₀, h0, H⟩ := H
  refine ⟨lam₀, h0, fun lam l0 l1 g h hg hh => ?_⟩
  obtain ⟨C, -, hloc⟩ := H lam l0 l1
  refine ⟨max 5000000000 (⌈C * g ^ 2 / (2 * Real.pi * (H₁ g (lam ^ 2 / 100000) - |h|))⌉₊ + 1), fun n _ hn => ?_⟩
  haveI : NeZero (2 * n) := ⟨by have := NeZero.ne n; omega⟩
  have n1 : 5000000000 ≤ n := (le_max_left _ _).trans hn
  have n2 : ⌈C * g ^ 2 / (2 * Real.pi * (H₁ g (lam ^ 2 / 100000) - |h|))⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
  have h2 := EF.half_local (n := n) PBV.herm PBV.orth PBV.ph PBV.fix l0.le (hloc n (by omega))
  have h3 : ((⌈C * g ^ 2 / (2 * Real.pi * (H₁ g (lam ^ 2 / 100000) - |h|))⌉₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast n2
  have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h5 := Nat.le_ceil (C * g ^ 2 / (2 * Real.pi * (H₁ g (lam ^ 2 / 100000) - |h|)))
  obtain ⟨k1, k2⟩ := NoFlux.noFluxBelow 2 (2 * n) (EF.Eh (n := n) κE ωV lam) (lam ^ 2 / 100000) C g h (by positivity) hg h2 hh (by push_cast; linarith)
  exact ⟨(min_shift (Ehalf_two l0.le)).1 k1, fun A B hm => (k2 A B ((min_shift (Ehalf_two l0.le)).2 hm)).1⟩

/-- `13 (1 - 0.5063 √3.75)²/228 ≥ 10⁻⁵`. -/
theorem num {J an : ℝ} (hJ : 13 ≤ J) (h : an ≤ 1 / 4) : 1 / 100000 ≤ J * ((1 - Real.sqrt (an + 7 / 2) * (5063 / 10000)) ^ 2 / 228) := by
  have h1 : Real.sqrt (an + 7 / 2) ≤ 19365 / 10000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num; linarith⟩
  have h2 : 195 / 10000 ≤ 1 - Real.sqrt (an + 7 / 2) * (5063 / 10000) := by linarith
  have h3 : (195 / 10000 : ℝ) ^ 2 ≤ (1 - Real.sqrt (an + 7 / 2) * (5063 / 10000)) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
  have h4 : 13 * ((1 - Real.sqrt (an + 7 / 2) * (5063 / 10000)) ^ 2 / 228) ≤ J * ((1 - Real.sqrt (an + 7 / 2) * (5063 / 10000)) ^ 2 / 228) := mul_le_mul_of_nonneg_right hJ (by positivity)
  have h5 : (195 / 10000 : ℝ) ^ 2 = 38025 / 100000000 := by norm_num
  rw [h5] at h3; linarith
/-- **The local inequality for the block with repulsion.** -/
theorem localII : LocalII := by
  obtain ⟨p1, p2, p3⟩ := PBV_num
  obtain ⟨lam₀, h0, H⟩ := EM.electrons_local_ex PBV (lt_of_lt_of_le (by norm_num) p1) p2 (p3.trans (by norm_num))
  refine ⟨lam₀, h0, fun lam l0 l1 => ?_⟩
  obtain ⟨a, -, ha, C, C0, h1⟩ := H lam l0 l1
  have h2 : lam ^ 2 / 100000 ≤ a := by
    have h3 := mul_le_mul_of_nonneg_left (num p1 p3) (sq_nonneg lam)
    rw [← mul_assoc] at h3; linarith
  refine ⟨C, C0, fun n _ hn => ?_⟩
  haveI : NeZero (2 * n) := ⟨by have := NeZero.ne n; omega⟩
  have h4 := h1 n hn
  exact ⟨h4.1, fun A => by have h5 := h4.2 A; have h6 := mul_le_mul_of_nonneg_right h2 (NoFlux.M_nonneg A); linarith⟩
theorem noFluxBelow : NoFluxBelow := plain_of_local localII
theorem noFluxBelowHalf : NoFluxBelowHalf := half_of_local localII
end RB
#print axioms RB.noFluxBelow
#print axioms RB.noFluxBelowHalf
#print axioms RB.fluxAbove
