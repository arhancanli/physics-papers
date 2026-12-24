/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoFluxElectronsStatement
import Final.NoFluxHalf

/-!
# The one page `NoFluxElectronsStatement.lean` is proved

`statement : Statement`, `comparison : Comparison`.  The definitions of the page are translated into those of the proof (`E_eq`, `Ehalf_eq`, `min_iff`), and the theorems `ElectronFlux.noFluxBelow`, `noFluxBelowHalf`, `fluxAbove` are applied.
`car`: anticommutation relations; `E_isLeast`, `Ehalf_isLeast`: the numbers `E`, `Ehalf` are eigenvalues, the lowest ones.  `flux_enters_alone`: the energy of the field alone always prefers flux.
-/

open Matrix Finset
open scoped Real ComplexConjugate

attribute [-instance] instDecidableEqLex

noncomputable section

namespace NoFluxElectrons
open OpIneq (blockII)

/-! ### The cluster and its contact orbital, written out -/
section block
variable {L : Fin 3 → ℕ} [∀ μ, NeZero (L μ)]
theorem block_own (x : OpIneq.Point L) : OpIneq.blockH (blockII (31 / 224) 1) x
    = (31 / 224 : ℂ) • ∑ s : Bool, (((OpIneq.c x 0 s)ᴴ * OpIneq.c x 2 s + (OpIneq.c x 2 s)ᴴ * OpIneq.c x 0 s) - ((OpIneq.c x 0 s)ᴴ * OpIneq.c x 1 s + (OpIneq.c x 1 s)ᴴ * OpIneq.c x 0 s))
      - ∑ i : Fin 3, ((OpIneq.c x i true)ᴴ * OpIneq.c x i true - (1 / 2 : ℂ) • 1) * ((OpIneq.c x i false)ᴴ * OpIneq.c x i false - (1 / 2 : ℂ) • 1) := by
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
  unfold OpIneq.blockH
  rw [hu]
  simp only [Fin.sum_univ_three, Fintype.sum_bool, t00, t01, t02, t10, t11, t12, t20, t21, t22]
  push_cast
  module
theorem orbital_own (x : OpIneq.Point L) (s : Bool) : OpIneq.a (blockII (31 / 224) 1) x s = (2 : ℂ) • OpIneq.c x 0 s + OpIneq.c x 1 s + OpIneq.c x 2 s := by
  have v0 : (blockII (31 / 224) 1).v 0 = 2 := by simp [blockII]
  have v1 : (blockII (31 / 224) 1).v 1 = 1 := by simp [blockII]
  have v2 : (blockII (31 / 224) 1).v 2 = 1 := by simp [blockII]
  unfold OpIneq.a
  rw [Fin.sum_univ_three, v0, v1, v2]
  push_cast
  module
end block

/-! ### The definitions of the page and those of the proof -/
section same
variable {n : ℕ} [NeZero n]
theorem car_ann {I : Type} [Fintype I] [LinearOrder I] (p q : I) : OpIneq.ann p * OpIneq.ann q + OpIneq.ann q * OpIneq.ann p = 0 ∧
    OpIneq.ann p * (OpIneq.ann q)ᴴ + (OpIneq.ann q)ᴴ * OpIneq.ann p = if p = q then 1 else 0 := by
  rw [ElectronFlux.ann_eq, ElectronFlux.ann_eq]
  exact ⟨by rw [EF.a_a p q]; exact neg_add_cancel _, by rw [EF.a_aH p q]; exact sub_add_cancel _ _⟩
/-- The canonical anticommutation relations. -/
theorem car (x y : Point n) (i j : Fin 3) (s t : Bool) : c x i s * c y j t + c y j t * c x i s = 0 ∧
    c x i s * (c y j t)ᴴ + (c y j t)ᴴ * c x i s = if (x, i, s) = (y, j, t) then 1 else 0 := by
  obtain ⟨p, hp⟩ : ∃ p : Mode n, p = toLex (x, toLex (i, s)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Mode n, q = toLex (y, toLex (j, t)) := ⟨_, rfl⟩
  have h := car_ann p q
  have e : p = q ↔ (x, i, s) = (y, j, t) := by
    rw [hp, hq]
    exact ⟨fun h => by have h1 := congrArg (fun p : Mode n => (ofLex p).1) h; have h2 := congrArg (fun p : Mode n => ofLex (ofLex p).2) h; exact Prod.ext h1 h2, fun h => by cases h; rfl⟩
  have k1 : c x i s = OpIneq.ann p := by rw [hp]; rfl
  have k2 : c y j t = OpIneq.ann q := by rw [hq]; rfl
  rw [k1, k2]
  refine ⟨h.1, h.2.trans ?_⟩
  by_cases h1 : p = q
  · rw [if_pos h1, if_pos (e.1 h1)]
  · rw [if_neg h1, if_neg fun h2 => h1 (e.2 h2)]
omit [NeZero n] in
theorem next_eq (x : Point n) (μ : Fin 3) : next x μ = OpIneq.tip (L := fun _ : Fin 3 => n) (x, μ) := by
  funext ν
  show x ν + (Pi.single μ (1 : ZMod (2 * n)) : Fin 3 → ZMod (2 * n)) ν = Function.update (β := fun _ => ZMod (2 * n)) x μ (x μ + 1) ν
  by_cases h : ν = μ
  · subst h; rw [Pi.single_eq_same, Function.update_self]
  · rw [Pi.single_eq_of_ne h, Function.update_of_ne h, add_zero]
theorem cluster_eq (x : Point n) : cluster x = OpIneq.blockH (L := fun _ : Fin 3 => n) (blockII (31 / 224) 1) x := (block_own (L := fun _ : Fin 3 => n) x).symm
theorem a_eq (x : Point n) (s : Bool) : a x s = OpIneq.a (L := fun _ : Fin 3 => n) (blockII (31 / 224) 1) x s := (orbital_own (L := fun _ : Fin 3 => n) x s).symm
theorem H_eq (lam : ℝ) (A : Bond n → ℝ) : H lam A = OpIneq.H (L := fun _ : Fin 3 => n) (blockII (31 / 224) 1) lam fun b => A (b.1, b.2) := by
  unfold H OpIneq.H
  refine congrArg₂ _ (sum_congr rfl fun x _ => cluster_eq x) (congrArg _ (sum_congr rfl fun b _ => ?_))
  refine congrArg₂ _ rfl (sum_congr rfl fun s _ => ?_)
  rw [a_eq, a_eq, next_eq]
  rfl
theorem E_eq (lam : ℝ) (A : Bond n → ℝ) : E n lam A = ElectronFlux.Ee (n := n) (blockII (31 / 224) 1) lam A := by
  unfold E ElectronFlux.Ee OpIneq.E
  rw [H_eq]
  rfl
theorem Ehalf_eq (lam : ℝ) (A : Bond n → ℝ) : Ehalf n lam A = ElectronFlux.Ehalf (n := n) (blockII (31 / 224) 1) lam A := by
  unfold Ehalf ElectronFlux.Ehalf
  rw [H_eq]
  rfl
/-- `E` is the lowest eigenvalue: it is attained. -/
theorem E_isLeast (lam : ℝ) (A : Bond n → ℝ) : IsLeast {e : ℝ | ∃ ψ : State n, ψ ≠ 0 ∧ H lam A *ᵥ ψ = (e : ℂ) • ψ} (E n lam A) := by
  have h1 := EF.Eel_spec (n := n) EF.κT_herm EF.ωT lam A
  rw [ElectronFlux.HA_two] at h1
  have h2 := ElectronFlux.lowest_shift h1
  rw [ElectronFlux.Ee_two, add_sub_cancel_right] at h2
  rw [E_eq, H_eq, ElectronFlux.H_eq]
  exact h2
/-- `Ehalf` is the lowest eigenvalue at half filling: it is attained. -/
theorem Ehalf_isLeast (lam : ℝ) (hlam : 0 ≤ lam) (A : Bond n → ℝ) :
    IsLeast {e : ℝ | ∃ ψ : State n, ψ ≠ 0 ∧ (∀ ξ, ψ ξ ≠ 0 → ξ.card = 3 * (2 * n) ^ 3) ∧ H lam A *ᵥ ψ = (e : ℂ) • ψ} (Ehalf n lam A) := by
  have hb := (E_isLeast lam A).2
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {e : ℝ | ∃ ψ : State n, ψ ≠ 0 ∧ (∀ ξ, ψ ξ ≠ 0 → ξ.card = 3 * (2 * n) ^ 3) ∧ H lam A *ᵥ ψ = (e : ℂ) • ψ} := ⟨_, rfl⟩
  have h0 : BddBelow S := ⟨E n lam A, by rw [hS]; rintro e ⟨ψ, h1, -, h2⟩; exact hb ⟨ψ, h1, h2⟩⟩
  have h1 : S.Nonempty := by
    obtain ⟨v, hv, h1, -⟩ := EF.half_zero (n := n) EF.tri.herm EF.tri.orth EF.tri.ph EF.tri.fix hlam
    obtain ⟨T, hT⟩ : ∃ T, v T ≠ 0 := by by_contra hc; push_neg at hc; exact hv (funext hc)
    have hN : EF.Num 0 (EF.HA (L := fun _ : Fin 3 => n) EF.κT EF.ωT (fun _ => lam) (EF.toBnd A)) := by rw [← EF.Hb_eq]; exact EF.Num_Hb _ _ _ _
    obtain ⟨e, u, hu, h2, h3⟩ := EF.sector_exists (EF.HA_herm (L := fun _ : Fin 3 => n) EF.κT_herm EF.ωT (fun _ => lam) (EF.toBnd A)) hN ⟨T, h1 T hT⟩
    rw [ElectronFlux.HA_two] at h3
    refine ⟨e - Fintype.card (GD.Blk fun _ : Fin 3 => n) * (6 / 7), ?_⟩
    rw [hS]
    refine ⟨u, hu, fun ξ h => (ElectronFlux.card_two ξ).1 (h2 ξ h), ?_⟩
    rw [H_eq, ElectronFlux.H_eq]
    exact (ElectronFlux.eig_shift _ u _ _).1 (by rw [sub_add_cancel]; exact h3)
  have h2 : S.Finite := by
    refine ((Matrix.finite_spectrum (H lam A)).preimage Complex.ofReal_injective.injOn).subset ?_
    rw [hS]
    rintro e ⟨ψ, k1, -, k2⟩
    rw [Set.mem_preimage, ← Matrix.spectrum_toLin']
    exact Module.End.HasEigenvalue.mem_spectrum (Module.End.hasEigenvalue_of_hasEigenvector (x := ψ) ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply]; exact k2), k1⟩)
  have h3 : Ehalf n lam A = sInf S := by rw [hS]; rfl
  rw [h3, ← hS]
  exact ⟨h1.csInf_mem h2, fun e he => csInf_le h0 he⟩
theorem field_iff (A B : Bond n → ℝ) : IsField A B ↔ NoFlux.IsField 2 A B := by
  refine and_congr ⟨fun h p => ?_, fun h x ρ => ?_⟩ Iff.rfl
  · obtain ⟨k, hk⟩ := h p.1 p.2
    exact ⟨k, by rw [show B p = B (p.1, p.2) from rfl, hk]; unfold NoFlux.curl NoFlux.tip next; push_cast; ring⟩
  · obtain ⟨k, hk⟩ := h (x, ρ)
    exact ⟨k, by rw [hk]; unfold NoFlux.curl NoFlux.tip next; push_cast; ring⟩
theorem min_iff (W : (Bond n → ℝ) → ℝ) (g h : ℝ) (A B : Bond n → ℝ) : IsMinimiser W g h A B ↔ NoFlux.IsMinimiser 2 W g h A B := by
  unfold IsMinimiser NoFlux.IsMinimiser
  simp only [field_iff]
  exact Iff.rfl
theorem below {g h lam : ℝ} (hg : 0 < g) (hl : 0 < lam) (hh : |h| < 1 / (1 / π + 10 ^ 4 * π / (g ^ 2 * lam ^ 2))) : |h| < NoFlux.H₁ g (lam ^ 2 / 10000) := by
  have e : π / (g ^ 2 * (lam ^ 2 / 10000)) = 10 ^ 4 * π / (g ^ 2 * lam ^ 2) := by
    rw [show (10 : ℝ) ^ 4 = 10000 by norm_num]; field_simp
  unfold NoFlux.H₁
  rw [e]; exact hh
end same

/-! ### The energy of the field alone -/
section alone
open NoFlux (Plaq)
theorem val_succ {N : ℕ} [NeZero N] (x : ZMod N) : ((x + 1).val : ℝ) = x.val + 1 - if x = -1 then (N : ℝ) else 0 := by
  have h1 := ZMod.val_add_val_of_le (a := x) (b := 1)
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  split_ifs with h
  · subst h
    have h2 : ((-1 : ZMod N)).val + 1 = N := by
      obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
      rw [ZMod.val_neg_one]
    have h3 : (((-1 : ZMod N)).val : ℝ) + 1 = N := by exact_mod_cast h2
    rw [neg_add_cancel, ZMod.val_zero, h3]; simp
  · have h2 : x.val + 1 < N := by
      by_contra hc
      have h3 := ZMod.val_lt x
      have h4 : x.val + 1 = N := by omega
      refine h (eq_neg_of_add_eq_zero_left ?_)
      have h5 : ((x.val + 1 : ℕ) : ZMod N) = 0 := by rw [h4]; exact ZMod.natCast_self N
      rwa [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one] at h5
    have h6 : (x + 1).val = x.val + 1 := by
      have : x + 1 = ((x.val + 1 : ℕ) : ZMod N) := by rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [this, ZMod.val_natCast_of_lt h2]
    rw [h6]; push_cast; ring

/-- A gauge field with the uniform field `φ` in direction 3; `φ N² = 4π m`. -/
def unif (N : ℕ) [NeZero N] (φ : ℝ) (b : NoFlux.Bond N) : ℝ :=
  if b.2 = 1 then φ * (b.1 0).val else if b.2 = 0 then (if b.1 0 = -1 then -(φ * N * (b.1 1).val) else 0) else 0
theorem unif_field {N : ℕ} [NeZero N] {φ : ℝ} {m : ℤ} (h : φ * N ^ 2 = 4 * π * m) : NoFlux.IsField 2 (unif N φ) (fun p => if p.2 = 2 then φ else 0) := by
  refine ⟨?_, fun x => sum_eq_zero fun ρ _ => sub_self _⟩
  rintro ⟨x, ρ⟩
  fin_cases ρ
  · refine ⟨0, ?_⟩
    simp [NoFlux.curl, NoFlux.tip, unif]
  · refine ⟨0, ?_⟩
    simp [NoFlux.curl, NoFlux.tip, unif]
  · have e0 := val_succ (x 0)
    have e1 := val_succ (x 1)
    have c : NoFlux.curl (unif N φ) (x, 2) = (if x 0 = -1 then -(φ * N * (x 1).val) else 0) + φ * (x 0 + 1).val - (if x 0 = -1 then -(φ * N * (x 1 + 1).val) else 0) - φ * (x 0).val := by
      simp [NoFlux.curl, NoFlux.tip, unif]
    show ∃ k : ℤ, φ = NoFlux.curl (unif N φ) (x, 2) + 2 * π * (2 : ℕ) * k
    rw [c, e0, e1]
    by_cases h0 : x 0 = -1
    · by_cases h1 : x 1 = -1
      · refine ⟨m, ?_⟩
        simp only [h0, h1, if_true]
        push_cast
        linear_combination h
      · refine ⟨0, ?_⟩
        simp only [h0, h1, if_true, if_false]
        push_cast; ring
    · refine ⟨0, ?_⟩
      simp only [h0, if_false]
      push_cast; ring

/-- **Flux enters if the matter does not feel it**: for every `h ≠ 0` and every large torus the state without field is NOT a minimiser. -/
theorem flux_enters_alone {h : ℝ} (hh : h ≠ 0) : ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ (E : (NoFlux.Bond N → ℝ) → ℝ), (∀ A, E A = E 0) → ∀ g : ℝ, 0 < g → ¬ NoFlux.IsMinimiser 2 E g h 0 0 := by
  have pp := Real.pi_pos
  have ha : 0 < |h| := abs_pos.2 hh
  refine ⟨⌈2 * π / |h|⌉₊ + 1, fun N _ hN E hE g hg hm => ?_⟩
  have hN1 : 2 * π / |h| < N := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hN)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN1
  have hN2 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℤ, (m : ℝ) * h = |h| ∧ (m : ℝ) ^ 2 = 1 := by
    rcases lt_or_gt_of_ne hh with h1 | h1
    · exact ⟨-1, by push_cast; rw [abs_of_neg h1]; ring, by push_cast; ring⟩
    · exact ⟨1, by push_cast; rw [abs_of_pos h1]; ring, by push_cast; ring⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = 4 * π * m / N ^ 2 := ⟨_, rfl⟩
  have h1 : φ * N ^ 2 = 4 * π * m := by rw [hφ]; field_simp
  have h2 := hm.2 _ _ (unif_field h1)
  unfold NoFlux.G at h2
  rw [hE (unif N φ)] at h2
  have h3 : φ ^ 2 < 2 * (φ * h) := by
    have k1 : φ * h = 4 * π / N ^ 2 * |h| := by rw [hφ, ← hm1]; ring
    have k2 : φ ^ 2 = 4 * π / N ^ 2 * (4 * π / N ^ 2) := by rw [hφ]; linear_combination (4 * π / N ^ 2) ^ 2 * hm2
    have k3 : 4 * π / N ^ 2 < 2 * |h| := by
      rw [div_lt_iff₀ ha] at hN1
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hN2 hN0.le, mul_pos ha hN0]
    rw [k1, k2]
    have k4 : 0 < 4 * π / (N : ℝ) ^ 2 := by positivity
    nlinarith
  have h4 : ∑ p : Plaq N, ((if p.2 = 2 then φ else 0) - if p.2 = 2 then h else 0) ^ 2 < ∑ p : Plaq N, ((0 : Plaq N → ℝ) p - if p.2 = 2 then h else 0) ^ 2 := by
    refine sum_lt_sum (fun p _ => ?_) ⟨(0, 2), mem_univ _, ?_⟩
    · by_cases hp : p.2 = 2
      · simp only [hp, if_true, Pi.zero_apply]; nlinarith
      · simp [hp]
    · simp only [if_true, Pi.zero_apply]; nlinarith
  have h5 : 0 < 1 / (2 * g ^ 2) := by positivity
  have h6 := mul_lt_mul_of_pos_left h4 h5
  exact absurd h2 (not_le.2 (by linarith))
end alone

/-! ### The theorems -/
/-- **No magnetic flux below `H₁`**: the electrons of the page, for all numbers of electrons together and at exactly half filling. -/
theorem statement : Statement := by
  constructor
  · obtain ⟨l0, h0, K⟩ := ElectronFlux.noFluxBelow
    refine ⟨l0, h0, fun lam g h l1 l2 hg hh => ?_⟩
    obtain ⟨n0, K⟩ := K lam l1 l2 g h hg (below hg l1 hh)
    refine ⟨n0, fun n _ hn => ?_⟩
    obtain ⟨h1, h2⟩ := K n hn
    rw [show E n lam = ElectronFlux.Ee (n := n) (blockII (31 / 224) 1) lam from funext (E_eq lam)]
    exact ⟨(min_iff _ g h 0 0).2 h1, fun A B hm => (h2 A B ((min_iff _ g h A B).1 hm)).1⟩
  · obtain ⟨l0, h0, K⟩ := ElectronFlux.noFluxBelowHalf
    refine ⟨l0, h0, fun lam g h l1 l2 hg hh => ?_⟩
    obtain ⟨n0, K⟩ := K lam l1 l2 g h hg (below hg l1 hh)
    refine ⟨n0, fun n _ hn => ?_⟩
    obtain ⟨h1, h2⟩ := K n hn
    rw [show Ehalf n lam = ElectronFlux.Ehalf (n := n) (blockII (31 / 224) 1) lam from funext (Ehalf_eq lam)]
    exact ⟨(min_iff _ g h 0 0).2 h1, fun A B hm => h2 A B ((min_iff _ g h A B).1 hm)⟩
/-- **Above `2π` there is flux; and without hopping between the clusters flux enters in every field.** -/
theorem comparison : Comparison := by
  constructor
  · intro n _ lam g h hl hg hh A B hm
    rw [show E n lam = ElectronFlux.Ee (n := n) (blockII (31 / 224) 1) lam from funext (E_eq lam)] at hm
    exact ElectronFlux.fluxAbove lam g h n hl hg hh A B ((min_iff _ g h A B).1 hm)
  · intro h hh
    obtain ⟨N0, K⟩ := flux_enters_alone hh
    refine ⟨N0, fun n _ hn g hg hm => ?_⟩
    haveI : NeZero (2 * n) := ⟨by have := NeZero.ne n; omega⟩
    refine K (2 * n) (by omega) (E n 0) (fun A => ?_) g hg ((min_iff _ g h 0 0).1 hm)
    unfold E H
    simp only [Complex.ofReal_zero, zero_smul]
end NoFluxElectrons

#print axioms NoFluxElectrons.statement
#print axioms NoFluxElectrons.comparison
#print axioms NoFluxElectrons.car
#print axioms NoFluxElectrons.E_isLeast
#print axioms NoFluxElectrons.Ehalf_isLeast
