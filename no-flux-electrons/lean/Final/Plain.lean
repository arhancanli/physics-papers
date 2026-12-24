/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Final.Statement
import Field.Electrons
import BlockTwo.Coupling
import Field.Phases

/-!
# Block (II) in plain words: the definitions of `Final/Statement.lean` agree with those of the proof

`plain_of_local`, `phases_of_local`: the local inequality `LocalII` (`LocalMatter` for the block operator `κT`, shifted by its lowest energy `-6/7`) implies `ElectronFlux.NoFluxBelow` and `OnlySmallPhases`.  `fluxAbove` needs no hypothesis.
The first part is taken from `OperatorInequality.lean`, unchanged.
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder

attribute [-instance] instDecidableEqLex

noncomputable section

namespace ElectronFlux
open OpIneq (Block Point Op Mode ann blockII sgn)

theorem ann_eq {I : Type} [Fintype I] [LinearOrder I] (p : I) : ann p = EF.a p := by
  ext ξ η
  have h := EF.a_act p (Pi.single η 1) ξ
  rw [mulVec_single_one] at h
  change EF.a p ξ η = _ at h
  rw [h]
  unfold ann
  rw [of_apply]
  by_cases h1 : p ∈ ξ
  · rw [if_neg fun h2 => h2.1 h1, if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : η = insert p ξ
    · rw [if_pos ⟨h1, h2⟩, h2, Pi.single_eq_same, mul_one]
    · rw [if_neg fun h3 => h2 h3.2, Pi.single_eq_of_ne fun h3 => h2 h3.symm, mul_zero]

variable {d k : ℕ}
/-- The block as an element of the free algebra used in the proof. -/
def kf (B : Block k) : FreeAlgebra ℝ ((Fin k ×ₗ Bool) × (Fin k ×ₗ Bool)) :=
  (∑ s, ∑ i, ∑ j, B.t i j • FreeAlgebra.ι ℝ ((toLex (i, s), toLex (j, s)) : (Fin k ×ₗ Bool) × (Fin k ×ₗ Bool)))
    + B.u • ∑ i, (FreeAlgebra.ι ℝ ((toLex (i, true), toLex (i, true)) : (Fin k ×ₗ Bool) × (Fin k ×ₗ Bool)) - (1 / 2 : ℝ) • 1)
        * (FreeAlgebra.ι ℝ ((toLex (i, false), toLex (i, false)) : (Fin k ×ₗ Bool) × (Fin k ×ₗ Bool)) - (1 / 2 : ℝ) • 1)
theorem blk_kf {m : Type} [Fintype m] [DecidableEq m] (B : Block k) (c : Fin k ×ₗ Bool → Matrix m m ℂ) : EF.blk c (kf B)
    = (∑ s, ∑ i, ∑ j, B.t i j • ((c (toLex (i, s)))ᴴ * c (toLex (j, s))))
      + B.u • ∑ i, ((c (toLex (i, true)))ᴴ * c (toLex (i, true)) - (1 / 2 : ℝ) • 1) * ((c (toLex (i, false)))ᴴ * c (toLex (i, false)) - (1 / 2 : ℝ) • 1) := by
  unfold kf EF.blk
  simp only [map_add, map_sub, map_smul, map_sum, map_mul, map_one, FreeAlgebra.lift_ι_apply]
/-- The contact orbital in the modes of the block. -/
def om (B : Block k) (τ : Bool) (α : Fin k ×ₗ Bool) : ℝ := if (ofLex α).2 = τ then B.v (ofLex α).1 else 0

section torus
variable {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
def bondE : GD.Bnd L ≃ OpIneq.Bond L := ⟨fun β => (β.1, β.2), fun b => ⟨b.1, b.2⟩, fun _ => rfl, fun _ => rfl⟩
theorem c_eq (x : Point L) (i : Fin k) (s : Bool) : OpIneq.c x i s = EF.cB (Λ := GD.Blk L) (A := Fin k ×ₗ Bool) x (toLex (i, s)) := ann_eq (I := Mode L k) _
theorem a_eq (B : Block k) (x : Point L) (s : Bool) : OpIneq.a B x s = EF.orb (Λ := GD.Blk L) (om B) x s := by
  unfold OpIneq.a EF.orb
  rw [← Equiv.sum_comp (toLex : Fin k × Bool ≃ Fin k ×ₗ Bool), Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single s (fun s' _ h => ?_) fun h => absurd (mem_univ _) h, c_eq]
  · show _ = ((if s = s then B.v i else 0 : ℝ) : ℂ) • _
    rw [if_pos rfl]; rfl
  · show ((if s' = s then B.v i else 0 : ℝ) : ℂ) • _ = _
    rw [if_neg h, Complex.ofReal_zero, zero_smul]
theorem blockH_eq (B : Block k) (x : Point L) : OpIneq.blockH B x = EF.blk (EF.cB (Λ := GD.Blk L) (A := Fin k ×ₗ Bool) x) (kf B) := by
  rw [blk_kf]
  unfold OpIneq.blockH
  simp only [c_eq, ← Complex.coe_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rfl
theorem H_eq (B : Block k) (lam : ℝ) (A : OpIneq.Bond L → ℝ) : OpIneq.H B lam A = EF.HA (L := L) (kf B) (om B) (fun _ => lam) fun β => A (bondE β) := by
  unfold OpIneq.H EF.HA
  congr 1
  · exact sum_congr rfl fun x _ => blockH_eq B x
  · rw [smul_sum, ← Equiv.sum_comp bondE]
    refine sum_congr rfl fun β _ => ?_
    rw [smul_comm]
    show (sgn (bondE β) : ℂ) • _ = (GD.sT β : ℂ) • _
    rw [smul_sum]
    refine congrArg₂ _ rfl (sum_congr rfl fun s _ => ?_)
    rw [a_eq, a_eq]
    rfl
end torus

/-! ### Block (II) at `t = 31/224`, `U = 1` -/
/-- The block operator of the proof is the block of the statement plus `6/7`. -/
theorem blk_two {m : Type} [Fintype m] [DecidableEq m] (c : EF.Orb3 → Matrix m m ℂ) : EF.blk c EF.κT = EF.blk c (kf (blockII (31 / 224) 1)) + (6 / 7 : ℝ) • 1 := by
  have t00 : (blockII (31 / 224) 1).t 0 0 = 0 := by simp [blockII]
  have t01 : (blockII (31 / 224) 1).t 0 1 = -(31 / 224) := by simp [blockII]
  have t02 : (blockII (31 / 224) 1).t 0 2 = 31 / 224 := by simp [blockII]
  have t10 : (blockII (31 / 224) 1).t 1 0 = -(31 / 224) := by simp [blockII]
  have t11 : (blockII (31 / 224) 1).t 1 1 = 0 := by simp [blockII]
  have t12 : (blockII (31 / 224) 1).t 1 2 = 0 := by simp [blockII]
  have t20 : (blockII (31 / 224) 1).t 2 0 = 31 / 224 := by simp [blockII]
  have t21 : (blockII (31 / 224) 1).t 2 1 = 0 := by simp [blockII]
  have t22 : (blockII (31 / 224) 1).t 2 2 = 0 := by simp [blockII]
  have hu : (blockII (31 / 224) 1).u = -1 := rfl
  rw [EF.blk_κT, blk_kf, hu]
  unfold EF.oT
  simp only [Fin.sum_univ_three, Fintype.sum_bool, t00, t01, t02, t10, t11, t12, t20, t21, t22]
  module
theorem om_two : om (blockII (31 / 224) 1) = EF.ωT := by
  funext τ α
  unfold om EF.ωT
  generalize (ofLex α).1 = i
  have hv : (blockII (31 / 224) 1).v i = if i = 0 then 2 else 1 := by fin_cases i <;> simp [blockII]
  rw [hv]

theorem HA_two {L : Fin d → ℕ} [∀ μ, NeZero (L μ)] (Js : Bool → ℝ) (A : GD.Bnd L → ℝ) :
    EF.HA EF.κT EF.ωT Js A = EF.HA (kf (blockII (31 / 224) 1)) (om (blockII (31 / 224) 1)) Js A + (((Fintype.card (GD.Blk L) * (6 / 7) : ℝ)) : ℂ) • 1 := by
  unfold EF.HA
  rw [om_two, sum_congr rfl fun x _ => blk_two (EF.cB x), sum_add_distrib, sum_const, card_univ, add_sub_right_comm]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Complex.coe_smul]

theorem lowest_shift {m : Type} [Fintype m] [DecidableEq m] {K : Matrix m m ℂ} {E c : ℝ} (h : XYT.IsLowest (K + (c : ℂ) • 1) E) : XYT.IsLowest K (E - c) := by
  obtain ⟨⟨v, hv, h1⟩, h2⟩ := h
  have e : ∀ (w : m → ℂ) (x : ℝ), (K + (c : ℂ) • 1) *ᵥ w = ((x + c : ℝ) : ℂ) • w ↔ K *ᵥ w = (x : ℂ) • w := fun w x => by
    rw [add_mulVec, smul_mulVec, one_mulVec, Complex.ofReal_add, add_smul]; exact add_left_inj _
  refine ⟨⟨v, hv, (e v (E - c)).1 (by rw [sub_add_cancel]; exact h1)⟩, ?_⟩
  rintro x ⟨w, hw, hw'⟩
  have h3 := h2 ⟨w, hw, (e w x).2 hw'⟩
  linarith

variable {n : ℕ} [NeZero n]
/-- The energy of the statement and the energy of the proof differ by a constant. -/
theorem Ee_two (lam : ℝ) (A : NoFlux.Bond (2 * n) → ℝ) :
    EF.Eel (n := n) EF.κT EF.ωT lam A = Ee (n := n) (blockII (31 / 224) 1) lam A + Fintype.card (GD.Blk fun _ : Fin 3 => n) * (6 / 7) := by
  have h1 := EF.Eel_spec (n := n) EF.κT_herm EF.ωT lam A
  rw [HA_two] at h1
  have h2 := lowest_shift h1
  have h3 : Ee (n := n) (blockII (31 / 224) 1) lam A = EF.Eel (n := n) EF.κT EF.ωT lam A - Fintype.card (GD.Blk fun _ : Fin 3 => n) * (6 / 7) := by
    unfold Ee OpIneq.E
    rw [H_eq]
    exact h2.csInf_eq
  rw [h3]; ring

theorem min_shift {N q : ℕ} [NeZero N] {E₁ E₂ : (NoFlux.Bond N → ℝ) → ℝ} {c g h : ℝ} (hE : ∀ A, E₁ A = E₂ A + c) {A : NoFlux.Bond N → ℝ} {B : NoFlux.Plaq N → ℝ} :
    NoFlux.IsMinimiser q E₁ g h A B ↔ NoFlux.IsMinimiser q E₂ g h A B := by
  unfold NoFlux.IsMinimiser NoFlux.G
  simp only [hE]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun A' B' h3 => by have := h2 A' B' h3; linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun A' B' h3 => by have := h2 A' B' h3; linarith⟩

/-- The hypothesis: the local inequality for block (II), with `a = lam²/10⁴`. -/
def LocalII : Prop := ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n], 10000000000 ≤ 2 * n →
  NoFlux.LocalMatter (EF.Eel (n := n) EF.κT EF.ωT lam) (lam ^ 2 / 10000) C
theorem core {lam C g h : ℝ} (l0 : 0 < lam) (hg : 0 < g) (hh : |h| < NoFlux.H₁ g (lam ^ 2 / 10000))
    (hloc : ∀ (n : ℕ) [NeZero n], 10000000000 ≤ 2 * n → NoFlux.LocalMatter (EF.Eel (n := n) EF.κT EF.ωT lam) (lam ^ 2 / 10000) C) :
    ∃ n₀ : ℕ, 5000000000 ≤ n₀ ∧ ∀ (n : ℕ) [NeZero n], n₀ ≤ n → NoFlux.IsMinimiser 2 (Ee (n := n) (blockII (31 / 224) 1) lam) g h 0 0 ∧
      ∀ (A : NoFlux.Bond (2 * n) → ℝ) (B : NoFlux.Plaq (2 * n) → ℝ), NoFlux.IsMinimiser 2 (Ee (n := n) (blockII (31 / 224) 1) lam) g h A B →
        (∀ p, B p = 0) ∧ EF.Eel (n := n) EF.κT EF.ωT lam A = EF.Eel (n := n) EF.κT EF.ωT lam 0 := by
  refine ⟨max 5000000000 (⌈C * g ^ 2 / (2 * Real.pi * (NoFlux.H₁ g (lam ^ 2 / 10000) - |h|))⌉₊ + 1), le_max_left _ _, fun n _ hn => ?_⟩
  have n1 : 5000000000 ≤ n := (le_max_left _ _).trans hn
  have n2 : ⌈C * g ^ 2 / (2 * Real.pi * (NoFlux.H₁ g (lam ^ 2 / 10000) - |h|))⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
  have h2 := hloc n (by omega)
  obtain ⟨k1, k2⟩ := EF.electrons_no_flux EF.tri.herm EF.tri.orth EF.tri.ph EF.tri.fix l0.le (by positivity) hg h2.2 hh (lt_of_le_of_lt (Nat.le_ceil _) (by
    have h3 : ((⌈C * g ^ 2 / (2 * Real.pi * (NoFlux.H₁ g (lam ^ 2 / 10000) - |h|))⌉₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast n2
    have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith))
  exact ⟨(min_shift (Ee_two lam)).1 k1, fun A B hm => k2 A B ((min_shift (Ee_two lam)).2 hm)⟩

/-- **The plain statement follows from the local inequality** for block (II). -/
theorem plain_of_local (H : LocalII) : NoFluxBelow := by
  obtain ⟨lam₀, h0, H⟩ := H
  refine ⟨lam₀, h0, fun lam l0 l1 g h hg hh => ?_⟩
  obtain ⟨C, -, hloc⟩ := H lam l0 l1
  obtain ⟨n₀, -, h1⟩ := core l0 hg hh hloc
  refine ⟨n₀, fun n _ hn => ⟨(h1 n hn).1, fun A B hm => ?_⟩⟩
  obtain ⟨k3, k4⟩ := (h1 n hn).2 A B hm
  rw [Ee_two, Ee_two] at k4
  exact ⟨k3, add_right_cancel k4⟩
theorem phases_of_local (H : LocalII) : OnlySmallPhases := by
  obtain ⟨lam₀, h0, H⟩ := H
  refine ⟨lam₀, h0, fun lam l0 l1 => ?_⟩
  obtain ⟨C, C0, hloc⟩ := H lam l0 l1
  refine ⟨C / (lam ^ 2 / 10000 * 2), by positivity, fun g h hg hh => ?_⟩
  obtain ⟨n₀, hn₀, h1⟩ := core l0 hg hh hloc
  refine ⟨n₀, fun n _ hn A B hm μ x => ?_⟩
  haveI : NeZero (2 * n) := ⟨by have := NeZero.ne n; omega⟩
  obtain ⟨k3, k4⟩ := (h1 n hn).2 A B hm
  have k5 := NoFlux.phases_small (by positivity) (hloc n (by omega)) hm.1 k3 k4 μ x
  refine le_trans k5 (le_of_eq ?_)
  rw [div_div]; push_cast; ring

/-- **Above `2π` every minimiser has a field** (no hypothesis). -/
theorem fluxAbove : FluxAbove := fun _ _ _ _ _ hlam hg hh A B hm =>
  EF.electrons_flux_above EF.tri.herm EF.tri.orth EF.tri.ph EF.tri.fix hlam hg hh A B ((min_shift (Ee_two _)).2 hm)
end ElectronFlux

#print axioms ElectronFlux.plain_of_local
#print axioms ElectronFlux.phases_of_local
#print axioms ElectronFlux.fluxAbove
