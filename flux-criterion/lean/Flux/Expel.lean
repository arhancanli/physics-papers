/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Flux.Slice

/-!
# No magnetic flux below `H₀`: charged hard-core bosons (spin-1/2 XY model) in three dimensions, ground state

The matter is the Hamiltonian `XYT.H A = -∑_b (e^{iA_b} S⁺_x S⁻_y + h.c.)` of `XYTwist/Torus.lean` in a classical static gauge field `A`.
The magnetic field `B` costs the energy `(1/2g²) ∑_p (B_p - H_p)²`; the applied field `h` points in direction 3.
The local inequality of the matter energy enters here as a hypothesis, `LocalBound`; it is proved in `Flux/Final.lean`.
-/

open scoped Real

namespace QFlux
open XYT (Bond tip)

variable {L : ℕ} [NeZero L]

/-- The lowest energy `E(A)` of the hard-core bosons in the gauge field `A`. -/
noncomputable def groundEnergy (A : Bond 3 L → ℝ) : ℝ := Classical.choose (XYT.lowest_exists A)

/-- `E(A)` is the lowest eigenvalue of the Hamiltonian. -/
lemma groundEnergy_spec (A : Bond 3 L → ℝ) : XYT.IsLowest (XYT.H A) (groundEnergy A) :=
  Classical.choose_spec (XYT.lowest_exists A)

lemma groundEnergy_unique {A : Bond 3 L → ℝ} {E : ℝ} (h : XYT.IsLowest (XYT.H A) E) : E = groundEnergy A :=
  IsLeast.unique h (groundEnergy_spec A)

/-- The applied field: `h` on the plaquettes orthogonal to direction 3, zero on the others. -/
def applied (h : ℝ) (p : Plaq L) : ℝ := if p.2 = 2 then h else 0

/-- The energy of matter and field, `E(A) + (1/2g²) ∑_p (B_p - H_p)²`. -/
noncomputable def total (g h : ℝ) (A : Bond 3 L → ℝ) (B : Plaq L → ℝ) : ℝ :=
  groundEnergy A + 1 / (2 * g ^ 2) * ∑ p, (B p - applied h p) ^ 2

/-- `(A, B)` has the least total energy among all gauge fields with their magnetic fields. -/
def IsMinimiser (g h : ℝ) (A : Bond 3 L → ℝ) (B : Plaq L → ℝ) : Prop :=
  IsField3 A B ∧ ∀ (A' : Bond 3 L → ℝ) (B' : Plaq L → ℝ), IsField3 A' B' → total g h A B ≤ total g h A' B'

/-- **The interface.**  The local inequality with the constants `a` and `C` on the torus of side `L`:
`E(A) - E(0) ≥ a ∑ W - C` for all gauge fields `A` and all multiplication operators `0 ≤ W ≤ Δ_A`. -/
def LocalBound (L : ℕ) [NeZero L] (a C : ℝ) : Prop :=
  ∀ (A : Bond 3 L → ℝ) (W : XYT.Site 3 L → ℝ), IsWeight3 A W →
    a * ∑ x, W x - C ≤ groundEnergy A - groundEnergy (0 : Bond 3 L → ℝ)

/-- The critical field: `1/H₀ = 1/π + π/(g² a)`. -/
noncomputable def H₀ (g a : ℝ) : ℝ := 1 / (1 / π + π / (g ^ 2 * a))

/-- The side of the torus from which on the theorem holds. -/
noncomputable def L₀ (g a C h : ℝ) : ℝ := C * g ^ 2 / (2 * π * (H₀ g a - |h|))

omit [NeZero L] in
lemma isField_zero : IsField3 (0 : Bond 3 L → ℝ) (0 : Plaq L → ℝ) :=
  ⟨fun p => ⟨0, by simp [curl3]⟩, fun x => by simp⟩

lemma sum_plaq (f : Plaq L → ℝ) : ∑ p, f p = ∑ x, f (x, 0) + ∑ x, f (x, 1) + ∑ x, f (x, 2) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Finset.sum_add_distrib]

lemma sum_third (B : Plaq L → ℝ) : ∑ x, B (x, 2) = ∑ z, flux B z := sum_planes fun y => B (y, 2)

/-- The energy difference to the state without field. -/
lemma total_sub (g h : ℝ) (A : Bond 3 L → ℝ) (B : Plaq L → ℝ) : total g h A B - total g h (0 : Bond 3 L → ℝ) (0 : Plaq L → ℝ)
    = groundEnergy A - groundEnergy (0 : Bond 3 L → ℝ) + 1 / (2 * g ^ 2) * ∑ p, B p ^ 2
      - h / g ^ 2 * ∑ x, B (x, 2) := by
  have e : ∑ p, (B p - applied h p) ^ 2 - ∑ p, ((0 : Plaq L → ℝ) p - applied h p) ^ 2
      = ∑ p, B p ^ 2 - 2 * h * ∑ x, B (x, 2) := by
    rw [sum_plaq, sum_plaq, sum_plaq]
    have a0 : ∀ x : XYT.Site 3 L, applied h (x, 0) = 0 := fun x => ite_eq_right (show ¬(0 : Fin 3) = 2 by decide)
    have a1 : ∀ x : XYT.Site 3 L, applied h (x, 1) = 0 := fun x => ite_eq_right (show ¬(1 : Fin 3) = 2 by decide)
    have a2 : ∀ x : XYT.Site 3 L, applied h (x, 2) = h := fun x => ite_eq_left rfl
    simp only [a0, a1, a2, Pi.zero_apply]
    rw [Finset.mul_sum]
    have : ∑ x : XYT.Site 3 L, (B (x, 2) - h) ^ 2 = ∑ x, B (x, 2) ^ 2 - ∑ x, 2 * h * B (x, 2)
        + ∑ _x : XYT.Site 3 L, (0 - h) ^ 2 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [this]
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    ring
  unfold total
  linear_combination (1 / (2 * g ^ 2)) * e

lemma H₀_pos {g a : ℝ} (hg : 0 < g) (ha : 0 < a) : 0 < H₀ g a := by
  have := Real.pi_pos; unfold H₀; positivity

/-- **The cost of flux.**  Under the local inequality every configuration with flux `2πk` through the planes
orthogonal to direction 3 lies above the state without field by at least `(2π/g²)(H₀ - |h|) |k| L - C`. -/
theorem flux_cost {g a C : ℝ} (hg : 0 < g) (ha : 0 < a) (hloc : LocalBound L a C) (h : ℝ)
    {A : Bond 3 L → ℝ} {B : Plaq L → ℝ} (hB : IsField3 A B) {k : ℤ} (hk : ∀ z, flux B z = 2 * π * k) :
    2 * π / g ^ 2 * (H₀ g a - |h|) * |(k : ℝ)| * L - C ≤ total g h A B - total g h (0 : Bond 3 L → ℝ) (0 : Plaq L → ℝ) := by
  have hπ := Real.pi_pos
  obtain ⟨W, hW, hs⟩ := flux_weight_three hB hk (κ := 1 / (2 * g ^ 2)) ha (by positivity)
  have h1 := hloc A W hW
  have h2 : ∑ x, B (x, 2) ^ 2 ≤ ∑ p, B p ^ 2 := by
    rw [sum_plaq fun p => B p ^ 2]
    have := Finset.sum_nonneg fun (x : XYT.Site 3 L) (_ : x ∈ Finset.univ) => sq_nonneg (B (x, 0))
    have := Finset.sum_nonneg fun (x : XYT.Site 3 L) (_ : x ∈ Finset.univ) => sq_nonneg (B (x, 1))
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / (2 * g ^ 2) by positivity)
  have h4 : ∑ x, B (x, 2) = L * (2 * π * k) := by
    rw [sum_third, Finset.sum_congr rfl fun z _ => hk z, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
  have h5 : (L : ℝ) * (|(k : ℝ)| / (1 / (2 * a) + 1 / (4 * π ^ 2 * (1 / (2 * g ^ 2)))))
      = 2 * π / g ^ 2 * H₀ g a * |(k : ℝ)| * L := by
    have d1 : 1 / (2 * a) + 1 / (4 * π ^ 2 * (1 / (2 * g ^ 2))) = g ^ 2 / (2 * π) * (1 / π + π / (g ^ 2 * a)) := by
      field_simp <;> ring
    have hS : 0 < 1 / π + π / (g ^ 2 * a) := by positivity
    rw [d1]; unfold H₀
    generalize 1 / π + π / (g ^ 2 * a) = S at hS
    field_simp
  rw [h5] at hs
  have h6 : h / g ^ 2 * (L * (2 * π * k)) ≤ 2 * π / g ^ 2 * |h| * |(k : ℝ)| * L := by
    have h7 : h * k ≤ |h| * |(k : ℝ)| := by rw [← abs_mul]; exact le_abs_self _
    have h8 : (0 : ℝ) ≤ 2 * π / g ^ 2 * L := by positivity
    calc h / g ^ 2 * (L * (2 * π * k)) = 2 * π / g ^ 2 * L * (h * k) := by ring
      _ ≤ 2 * π / g ^ 2 * L * (|h| * |(k : ℝ)|) := mul_le_mul_of_nonneg_left h7 h8
      _ = _ := by ring
  rw [total_sub, h4]
  linarith [show 2 * π / g ^ 2 * (H₀ g a - |h|) * |(k : ℝ)| * L = 2 * π / g ^ 2 * H₀ g a * |(k : ℝ)| * L
      - 2 * π / g ^ 2 * |h| * |(k : ℝ)| * L by ring]

/-- **No flux below `H₀`.**  Let `L` be even and let the local inequality hold with constants
`a > 0` and `C`.  If `|h| < H₀`, `1/H₀ = 1/π + π/(g² a)`, and `L > L₀`, then the state without field is a minimiser, and
every minimiser has `B = 0` on every plaquette and the matter energy `E(0)`. -/
theorem expulsion (hL : Even L) {g a C h : ℝ} (hg : 0 < g) (ha : 0 < a) (hloc : LocalBound L a C)
    (hh : |h| < H₀ g a) (hLL : L₀ g a C h < L) :
    IsMinimiser g h (0 : Bond 3 L → ℝ) (0 : Plaq L → ℝ) ∧
    ∀ (A : Bond 3 L → ℝ) (B : Plaq L → ℝ), IsMinimiser g h A B →
      (∀ p, B p = 0) ∧ groundEnergy A = groundEnergy (0 : Bond 3 L → ℝ) := by
  have hπ := Real.pi_pos
  have hδ : 0 < H₀ g a - |h| := by linarith
  have key : ∀ (A : Bond 3 L → ℝ) (B : Plaq L → ℝ), IsField3 A B → total g h (0 : Bond 3 L → ℝ) (0 : Plaq L → ℝ) ≤ total g h A B ∧
      (total g h A B ≤ total g h (0 : Bond 3 L → ℝ) (0 : Plaq L → ℝ) → (∀ p, B p = 0) ∧ groundEnergy A = groundEnergy (0 : Bond 3 L → ℝ)) := by
    intro A B hB
    obtain ⟨k, hk⟩ := flux_three hB
    rcases eq_or_ne k 0 with rfl | hk0
    · have h1 := total_sub g h A B
      have h2 : ∑ x, B (x, 2) = 0 := by
        rw [sum_third]; exact Finset.sum_eq_zero fun z _ => by rw [hk]; simp
      have h3 : groundEnergy (0 : Bond 3 L → ℝ) ≤ groundEnergy A :=
        XYT.diamagnetic hL (groundEnergy_spec 0) A (groundEnergy_spec A)
      have h4 : 0 ≤ ∑ p, B p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
      have h5 : 0 < 1 / (2 * g ^ 2) := by positivity
      have h6 := mul_nonneg h5.le h4
      rw [h2, mul_zero, sub_zero] at h1
      refine ⟨by linarith, fun h7 => ?_⟩
      have h8 : 1 / (2 * g ^ 2) * ∑ p, B p ^ 2 = 0 := by linarith
      have h9 : ∑ p, B p ^ 2 = 0 := (mul_eq_zero.1 h8).resolve_left h5.ne'
      refine ⟨fun p => ?_, by linarith⟩
      have := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg (B p)).1 h9 p (Finset.mem_univ p)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    · have h1 := flux_cost hg ha hloc h hB hk
      have h2 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have h3 : C < 2 * π / g ^ 2 * (H₀ g a - |h|) * L := by
        unfold L₀ at hLL
        rw [div_lt_iff₀ (by positivity)] at hLL
        rw [show 2 * π / g ^ 2 * (H₀ g a - |h|) * L = L * (2 * π * (H₀ g a - |h|)) / g ^ 2 by ring,
          lt_div_iff₀ (by positivity)]
        exact hLL
      have h4 : 2 * π / g ^ 2 * (H₀ g a - |h|) * L ≤ 2 * π / g ^ 2 * (H₀ g a - |h|) * |(k : ℝ)| * L := by
        have h5 : 0 ≤ 2 * π / g ^ 2 * (H₀ g a - |h|) * L := by positivity
        calc _ ≤ 2 * π / g ^ 2 * (H₀ g a - |h|) * L * |(k : ℝ)| := le_mul_of_one_le_right h5 h2
          _ = _ := by ring
      exact ⟨by linarith, fun h7 => absurd h7 (by linarith)⟩
  refine ⟨⟨isField_zero, fun A B hB => (key A B hB).1⟩, fun A B hm => (key A B hm.1).2 (hm.2 0 0 isField_zero)⟩

/-- **Flux enters above `π`.**  For `|h| > π`, every even `L` and every `g > 0` no minimiser has `B = 0`
(no hypothesis on the matter). -/
theorem flux_enters (hL : Even L) {g h : ℝ} (hg : 0 < g) (hh : π < |h|) (A : Bond 3 L → ℝ) :
    ¬ IsMinimiser g h A (0 : Plaq L → ℝ) := by
  intro hm
  have hπ := Real.pi_pos
  obtain ⟨s, hs, hsh⟩ : ∃ s : ℤ, s ^ 2 = 1 ∧ (s : ℝ) * h = |h| := by
    rcases abs_choice h with e | e
    · exact ⟨1, by norm_num, by rw [e]; simp⟩
    · exact ⟨-1, by norm_num, by rw [e]; simp⟩
  let B : Plaq L → ℝ := fun p => if p.2 = 2 ∧ p.1 0 = 0 ∧ p.1 1 = 0 then 2 * π * s else 0
  have hB : IsField3 (0 : Bond 3 L → ℝ) B := by
    refine ⟨fun p => ?_, fun x => ?_⟩
    · by_cases hp : p.2 = 2 ∧ p.1 0 = 0 ∧ p.1 1 = 0
      · exact ⟨s, by simp only [B, ite_eq_left hp, curl3, Pi.zero_apply]; ring⟩
      · exact ⟨0, by simp only [B, ite_eq_right hp, curl3, Pi.zero_apply]; simp⟩
    · rw [Fin.sum_univ_three]
      have e0 : ∀ y : XYT.Site 3 L, B (y, 0) = 0 := fun y => ite_eq_right fun hc => absurd (show (0 : Fin 3) = 2 from hc.1) (by decide)
      have e1 : ∀ y : XYT.Site 3 L, B (y, 1) = 0 := fun y => ite_eq_right fun hc => absurd (show (1 : Fin 3) = 2 from hc.1) (by decide)
      have e2 : B (tip (x, 2), 2) = B (x, 2) := by
        have t0 : tip (x, (2 : Fin 3)) 0 = x 0 := by simp [tip]
        have t1 : tip (x, (2 : Fin 3)) 1 = x 1 := by simp [tip]
        simp only [B, t0, t1]
      rw [e0, e0, e1, e1, e2]; ring
  have hfl : ∀ z, flux B z = 2 * π * s := by
    intro z
    unfold flux
    rw [Finset.sum_eq_single (0 : Site L)]
    · exact ite_eq_left ⟨rfl, rfl, rfl⟩
    · intro x _ hx
      refine ite_eq_right fun hc => hx ?_
      exact Prod.ext hc.2.1 hc.2.2
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hsq : ∑ p, B p ^ 2 = 2 * π * s * ∑ x, B (x, 2) := by
    rw [sum_plaq fun p => B p ^ 2, Finset.mul_sum]
    have e0 : ∀ y : XYT.Site 3 L, B (y, 0) = 0 := fun y => ite_eq_right fun hc => absurd (show (0 : Fin 3) = 2 from hc.1) (by decide)
    have e1 : ∀ y : XYT.Site 3 L, B (y, 1) = 0 := fun y => ite_eq_right fun hc => absurd (show (1 : Fin 3) = 2 from hc.1) (by decide)
    simp only [e0, e1]
    have e2 : ∀ y : XYT.Site 3 L, B (y, 2) ^ 2 = 2 * π * s * B (y, 2) := by
      intro y; simp only [B]; split_ifs <;> ring
    simp [e2]
  have hsum : ∑ x, B (x, 2) = L * (2 * π * s) := by
    rw [sum_third, Finset.sum_congr rfl fun z _ => hfl z, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have h1 := total_sub g h (0 : Bond 3 L → ℝ) B
  have h2 := total_sub g h A (0 : Plaq L → ℝ)
  have h3 := hm.2 _ _ hB
  have h4 : groundEnergy (0 : Bond 3 L → ℝ) ≤ groundEnergy A :=
    XYT.diamagnetic hL (groundEnergy_spec 0) A (groundEnergy_spec A)
  simp only [Pi.zero_apply] at h2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, add_zero,
    sub_zero] at h2
  rw [hsq, hsum] at h1
  have hs' : (s : ℝ) ^ 2 = 1 := by exact_mod_cast hs
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have h5 : 1 / (2 * g ^ 2) * (2 * π * s * (L * (2 * π * s))) - h / g ^ 2 * (L * (2 * π * s))
      = 2 * π * L / g ^ 2 * (π - |h|) := by
    rw [← hsh]; linear_combination (2 * π ^ 2 * L / g ^ 2) * hs'
  have h6 : 2 * π * L / g ^ 2 * (π - |h|) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
  linarith

/-- `H₀ < π`: the two theorems do not overlap. -/
theorem H₀_lt_pi {g a : ℝ} (hg : 0 < g) (ha : 0 < a) : H₀ g a < π := by
  have hπ := Real.pi_pos
  unfold H₀
  rw [div_lt_iff₀ (by positivity), mul_add]
  have : 0 < π * (π / (g ^ 2 * a)) := by positivity
  rw [mul_one_div_cancel hπ.ne']; linarith

end QFlux
