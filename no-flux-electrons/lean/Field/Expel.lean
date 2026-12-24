/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Field.Statement
import Flux.Slice

/-!
# No magnetic flux below `H₁` for any matter energy with a local inequality: the proofs

The argument of the proof for hard-core bosons (`hard-core-critical-field/lean` of the same author) with the energy of the matter as a variable, and with `B = curl A` modulo `2πq`.
The flux inequality (`QFlux.flux_weight_three`) speaks of `A` and `B` only and is used unchanged.
-/

open scoped Real

namespace NoFlux

variable {L : ℕ} [NeZero L]

/-! ### The torus of this file is the torus of `FluxSlice` -/
lemma adm_iff (A : Bond L → ℝ) (W : Site L → ℝ) : Admissible A W ↔ QFlux.IsWeight3 A W := Iff.rfl
omit [NeZero L] in
lemma IsField.three {q : ℕ} {A : Bond L → ℝ} {B : Plaq L → ℝ} (h : IsField q A B) : QFlux.IsField3 A B :=
  ⟨fun p => by obtain ⟨n, hn⟩ := h.1 p; exact ⟨q * n, by rw [hn]; push_cast; show _ = curl A p + _; ring⟩, h.2⟩
lemma flux_eq (B : Plaq L → ℝ) (z : ZMod L) : flux B z = QFlux.flux B z := by
  unfold flux QFlux.flux
  rw [Fintype.sum_prod_type]
  rfl
omit [NeZero L] in
lemma isField_zero (q : ℕ) : IsField q (0 : Bond L → ℝ) (0 : Plaq L → ℝ) := ⟨fun p => ⟨0, by simp [curl]⟩, fun x => by simp⟩

/-! ### The number `M(A)` -/
lemma adm_sum_le {A : Bond L → ℝ} {W : Site L → ℝ} (h : Admissible A W) : ∑ x, W x ≤ ∑ b : Bond L, ‖1 - Complex.exp (Complex.I * A b)‖ ^ 2 := by
  have := h.2 fun _ => 1
  simpa using this
lemma M_bdd (A : Bond L → ℝ) : BddAbove {m : ℝ | ∃ W, Admissible A W ∧ m = ∑ x, W x} :=
  ⟨_, by rintro m ⟨W, hW, rfl⟩; exact adm_sum_le hW⟩
lemma adm_zero (A : Bond L → ℝ) : Admissible A 0 :=
  ⟨fun _ => le_rfl, fun f => by simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]; exact Finset.sum_nonneg fun b _ => sq_nonneg _⟩
lemma le_M {A : Bond L → ℝ} {W : Site L → ℝ} (h : Admissible A W) : ∑ x, W x ≤ M A := le_csSup (M_bdd A) ⟨W, h, rfl⟩
lemma M_nonneg (A : Bond L → ℝ) : 0 ≤ M A := by simpa using le_M (adm_zero A)
/-- `M(A) ≤ ∑_b |1 - e^{iA_b}|²`; in particular `M(0) = 0`. -/
lemma M_le (A : Bond L → ℝ) : M A ≤ ∑ b : Bond L, ‖1 - Complex.exp (Complex.I * A b)‖ ^ 2 :=
  csSup_le ⟨0, 0, adm_zero A, by simp⟩ (by rintro m ⟨W, hW, rfl⟩; exact adm_sum_le hW)
lemma M_zero : M (0 : Bond L → ℝ) = 0 := le_antisymm ((M_le 0).trans (by simp)) (M_nonneg 0)
/-- The local inequality for `M` is the same as the local inequality for every admissible `W`. -/
lemma local_iff {E : (Bond L → ℝ) → ℝ} {a C : ℝ} (ha : 0 < a) (A : Bond L → ℝ) :
    a * M A - C ≤ E A - E 0 ↔ ∀ W, Admissible A W → a * ∑ x, W x - C ≤ E A - E 0 := by
  refine ⟨fun h W hW => ?_, fun h => ?_⟩
  · have := mul_le_mul_of_nonneg_left (le_M hW) ha.le; linarith
  · have h1 : M A ≤ (E A - E 0 + C) / a := csSup_le ⟨0, 0, adm_zero A, by simp⟩ (by
      rintro m ⟨W, hW, rfl⟩; rw [le_div_iff₀ ha]; have := h W hW; linarith)
    rw [le_div_iff₀ ha] at h1; linarith

/-! ### The energy -/
lemma sum_plaq (f : Plaq L → ℝ) : ∑ p, f p = ∑ x, f (x, 0) + ∑ x, f (x, 1) + ∑ x, f (x, 2) := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Finset.sum_add_distrib]
lemma sum_third (B : Plaq L → ℝ) : ∑ x, B (x, 2) = ∑ z, flux B z := by
  simp only [flux_eq]; exact QFlux.sum_planes fun y => B (y, 2)

variable (E : (Bond L → ℝ) → ℝ)
/-- The energy difference to the state without field. -/
lemma G_sub (g h : ℝ) (A : Bond L → ℝ) (B : Plaq L → ℝ) :
    G E g h A B - G E g h 0 0 = E A - E 0 + 1 / (2 * g ^ 2) * ∑ p, B p ^ 2 - h / g ^ 2 * ∑ x, B (x, 2) := by
  have e : ∑ p : Plaq L, (B p - if p.2 = 2 then h else 0) ^ 2 - ∑ p : Plaq L, ((0 : Plaq L → ℝ) p - if p.2 = 2 then h else 0) ^ 2
      = ∑ p, B p ^ 2 - 2 * h * ∑ x, B (x, 2) := by
    rw [sum_plaq, sum_plaq, sum_plaq]
    have a0 : ∀ x : Site L, (if ((x, 0) : Plaq L).2 = 2 then h else 0) = 0 := fun x => ite_eq_right (show ¬(0 : Fin 3) = 2 by decide)
    have a1 : ∀ x : Site L, (if ((x, 1) : Plaq L).2 = 2 then h else 0) = 0 := fun x => ite_eq_right (show ¬(1 : Fin 3) = 2 by decide)
    have a2 : ∀ x : Site L, (if ((x, 2) : Plaq L).2 = 2 then h else 0) = h := fun x => ite_eq_left rfl
    simp only [a0, a1, a2, Pi.zero_apply, ↓reduceIte]
    rw [Finset.mul_sum]
    have : ∑ x : Site L, (B (x, 2) - h) ^ 2 = ∑ x, B (x, 2) ^ 2 - ∑ x, 2 * h * B (x, 2) + ∑ _x : Site L, (0 - h) ^ 2 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [this]
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    ring
  unfold G
  linear_combination (1 / (2 * g ^ 2)) * e

lemma H₁_pos {g a : ℝ} (hg : 0 < g) (ha : 0 < a) : 0 < H₁ g a := by
  have := Real.pi_pos; unfold H₁; positivity
/-- `H₁ < π`: the theorem below `H₁` and the theorem above `πq` do not overlap. -/
theorem H₁_lt_pi {g a : ℝ} (hg : 0 < g) (ha : 0 < a) : H₁ g a < π := by
  have hπ := Real.pi_pos
  unfold H₁
  rw [div_lt_iff₀ (by positivity), mul_add]
  have : 0 < π * (π / (g ^ 2 * a)) := by positivity
  rw [mul_one_div_cancel hπ.ne']; linarith

variable {E}
/-- The flux is `2πqm` with an integer `m`. -/
lemma flux_quant {q : ℕ} {A : Bond L → ℝ} {B : Plaq L → ℝ} (hB : IsField q A B) : ∃ m : ℤ, ∀ z, flux B z = 2 * π * (q * m) := by
  obtain ⟨k, hk⟩ := QFlux.flux_three hB.three
  choose n hn using hB.1
  refine ⟨∑ x : QFlux.Site L, n (QFlux.pt x 0, 2), fun z => ?_⟩
  have h0 : flux B z = flux B 0 := by rw [flux_eq, flux_eq, hk, hk]
  rw [h0, flux_eq]; unfold QFlux.flux
  have hc : ∑ x : QFlux.Site L, curl A (QFlux.pt x 0, 2) = 0 := by
    have e : ∀ x, curl A (QFlux.pt x 0, 2) = QFlux.curl (QFlux.slice A 0) x := fun x => (QFlux.curl_slice A x 0).symm
    simp only [e, QFlux.curl, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [QFlux.sum_right fun x => (QFlux.slice A 0).v x, QFlux.sum_up fun x => (QFlux.slice A 0).h x]; ring
  rw [Finset.sum_congr rfl fun x _ => hn _, Finset.sum_add_distrib, hc, zero_add, ← Finset.mul_sum]
  push_cast; ring

/-- **The cost of flux** `2πk` through the planes orthogonal to direction 3. -/
theorem flux_cost {q : ℕ} {g a C : ℝ} (hg : 0 < g) (ha : 0 < a) (hloc : LocalMatter E a C) (h : ℝ) {A : Bond L → ℝ} {B : Plaq L → ℝ}
    (hB : IsField q A B) {m : ℤ} (hk : ∀ z, flux B z = 2 * π * (q * m)) :
    2 * π / g ^ 2 * (H₁ g a - |h|) * |(q * m : ℝ)| * L - C ≤ G E g h A B - G E g h 0 0 := by
  have hπ := Real.pi_pos
  obtain ⟨k, hkk⟩ : ∃ k : ℤ, (q * m : ℝ) = k := ⟨q * m, by push_cast; ring⟩
  rw [hkk] at hk ⊢
  obtain ⟨W, hW, hs⟩ := QFlux.flux_weight_three hB.three (fun z => (flux_eq B z).symm.trans (hk z)) (κ := 1 / (2 * g ^ 2)) ha (by positivity)
  have h1 := (local_iff ha A).1 (hloc.2 A) W hW
  have h2 : ∑ x, B (x, 2) ^ 2 ≤ ∑ p, B p ^ 2 := by
    rw [sum_plaq fun p => B p ^ 2]
    have := Finset.sum_nonneg fun (x : Site L) (_ : x ∈ Finset.univ) => sq_nonneg (B (x, 0))
    have := Finset.sum_nonneg fun (x : Site L) (_ : x ∈ Finset.univ) => sq_nonneg (B (x, 1))
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / (2 * g ^ 2) by positivity)
  have h4 : ∑ x, B (x, 2) = L * (2 * π * k) := by
    rw [sum_third, Finset.sum_congr rfl fun z _ => hk z, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have h5 : (L : ℝ) * (|(k : ℝ)| / (1 / (2 * a) + 1 / (4 * π ^ 2 * (1 / (2 * g ^ 2))))) = 2 * π / g ^ 2 * H₁ g a * |(k : ℝ)| * L := by
    have d1 : 1 / (2 * a) + 1 / (4 * π ^ 2 * (1 / (2 * g ^ 2))) = g ^ 2 / (2 * π) * (1 / π + π / (g ^ 2 * a)) := by
      field_simp <;> ring
    have hS : 0 < 1 / π + π / (g ^ 2 * a) := by positivity
    rw [d1]; unfold H₁
    generalize 1 / π + π / (g ^ 2 * a) = S at hS
    field_simp
  rw [h5] at hs
  have h6 : h / g ^ 2 * (L * (2 * π * k)) ≤ 2 * π / g ^ 2 * |h| * |(k : ℝ)| * L := by
    have h7 : h * k ≤ |h| * |(k : ℝ)| := by rw [← abs_mul]; exact le_abs_self _
    have h8 : (0 : ℝ) ≤ 2 * π / g ^ 2 * L := by positivity
    calc h / g ^ 2 * (L * (2 * π * k)) = 2 * π / g ^ 2 * L * (h * k) := by ring
      _ ≤ 2 * π / g ^ 2 * L * (|h| * |(k : ℝ)|) := mul_le_mul_of_nonneg_left h7 h8
      _ = _ := by ring
  rw [G_sub, h4]
  linarith [show 2 * π / g ^ 2 * (H₁ g a - |h|) * |(k : ℝ)| * L = 2 * π / g ^ 2 * H₁ g a * |(k : ℝ)| * L - 2 * π / g ^ 2 * |h| * |(k : ℝ)| * L by ring]

/-! ### The theorems -/
theorem fluxCosts : FluxCosts := fun _ _ _ _ _ _ _ h ha hg hloc _ _ hB => by
  obtain ⟨m, hm⟩ := flux_quant hB
  exact ⟨m, hm, flux_cost hg ha hloc h hB hm⟩

theorem noFluxBelow : NoFluxBelow := by
  intro q L _ E a C g h ha hg hloc hh hLL
  have hπ := Real.pi_pos
  have hδ : 0 < H₁ g a - |h| := by linarith
  have key : ∀ (A : Bond L → ℝ) (B : Plaq L → ℝ), IsField q A B → G E g h 0 0 ≤ G E g h A B ∧
      (G E g h A B ≤ G E g h 0 0 → (∀ p, B p = 0) ∧ E A = E 0) := by
    intro A B hB
    obtain ⟨m, hk⟩ := flux_quant hB
    by_cases hk0 : (q : ℝ) * m = 0
    · have h1 := G_sub E g h A B
      have h2 : ∑ x, B (x, 2) = 0 := by
        rw [sum_third]; exact Finset.sum_eq_zero fun z _ => by rw [hk, hk0, mul_zero]
      have h3 := hloc.1 A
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
      have h2 : (1 : ℝ) ≤ |(q * m : ℝ)| := by
        have e : (q * m : ℝ) = ((q * m : ℤ) : ℝ) := by push_cast; ring
        rw [e] at hk0 ⊢
        exact_mod_cast Int.one_le_abs (show (q * m : ℤ) ≠ 0 from fun e0 => hk0 (by rw [e0]; simp))
      have h3 : C < 2 * π / g ^ 2 * (H₁ g a - |h|) * L := by
        rw [div_lt_iff₀ (by positivity)] at hLL
        rw [show 2 * π / g ^ 2 * (H₁ g a - |h|) * L = L * (2 * π * (H₁ g a - |h|)) / g ^ 2 by ring, lt_div_iff₀ (by positivity)]
        exact hLL
      have h4 : 2 * π / g ^ 2 * (H₁ g a - |h|) * L ≤ 2 * π / g ^ 2 * (H₁ g a - |h|) * |(q * m : ℝ)| * L := by
        have h5 : 0 ≤ 2 * π / g ^ 2 * (H₁ g a - |h|) * L := by positivity
        calc _ ≤ 2 * π / g ^ 2 * (H₁ g a - |h|) * L * |(q * m : ℝ)| := le_mul_of_one_le_right h5 h2
          _ = _ := by ring
      exact ⟨by linarith, fun h7 => absurd h7 (by linarith)⟩
  exact ⟨⟨isField_zero q, fun A B hB => (key A B hB).1⟩, fun A B hm => (key A B hm.1).2 (hm.2 0 0 (isField_zero q))⟩

theorem noFluxLarge : NoFluxLarge := by
  intro q E a C g h L₁ ha hg hloc hh
  obtain ⟨n, hn⟩ := exists_nat_gt (C * g ^ 2 / (2 * π * (H₁ g a - |h|)))
  refine ⟨max L₁ n, fun L _ hL hLn => ?_⟩
  have h1 : (n : ℝ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hLn
  obtain ⟨h2, h3⟩ := noFluxBelow q L (E L) a C g h ha hg (hloc L hL ((le_max_left _ _).trans hLn)) hh (hn.trans_le h1)
  exact ⟨h2, fun A B hm => (h3 A B hm).1⟩

theorem fluxAbove : FluxAbove := by
  intro q L _ E g h hq hg hE hh A B₀ hm₀
  by_contra hc
  have hB0 : B₀ = 0 := funext fun p => by_contra fun hp => hc ⟨p, hp⟩
  subst hB0
  have hπ := Real.pi_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨s, hs, hsh⟩ : ∃ s : ℤ, s ^ 2 = 1 ∧ (s : ℝ) * h = |h| := by
    rcases abs_choice h with e | e
    · exact ⟨1, by norm_num, by rw [e]; simp⟩
    · exact ⟨-1, by norm_num, by rw [e]; simp⟩
  let B : Plaq L → ℝ := fun p => if p.2 = 2 ∧ p.1 0 = 0 ∧ p.1 1 = 0 then 2 * π * q * s else 0
  have e0 : ∀ y : Site L, B (y, 0) = 0 := fun y => ite_eq_right fun hc => absurd (show (0 : Fin 3) = 2 from hc.1) (by decide)
  have e1 : ∀ y : Site L, B (y, 1) = 0 := fun y => ite_eq_right fun hc => absurd (show (1 : Fin 3) = 2 from hc.1) (by decide)
  have hB : IsField q (0 : Bond L → ℝ) B := by
    refine ⟨fun p => ?_, fun x => ?_⟩
    · by_cases hp : p.2 = 2 ∧ p.1 0 = 0 ∧ p.1 1 = 0
      · exact ⟨s, by simp only [B, ite_eq_left hp, curl, Pi.zero_apply]; ring⟩
      · exact ⟨0, by simp only [B, ite_eq_right hp, curl, Pi.zero_apply]; simp⟩
    · rw [Fin.sum_univ_three]
      have e2 : B (tip (x, 2), 2) = B (x, 2) := by
        have t0 : tip (x, (2 : Fin 3)) 0 = x 0 := by simp [tip]
        have t1 : tip (x, (2 : Fin 3)) 1 = x 1 := by simp [tip]
        simp only [B, t0, t1]
      rw [e0, e0, e1, e1, e2]; ring
  have hfl : ∀ z, flux B z = 2 * π * q * s := by
    intro z
    rw [flux_eq]; unfold QFlux.flux
    rw [Finset.sum_eq_single (0 : QFlux.Site L)]
    · exact ite_eq_left ⟨rfl, rfl, rfl⟩
    · intro x _ hx
      refine ite_eq_right fun hc => hx ?_
      exact Prod.ext hc.2.1 hc.2.2
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hsq : ∑ p, B p ^ 2 = 2 * π * q * s * ∑ x, B (x, 2) := by
    rw [sum_plaq fun p => B p ^ 2, Finset.mul_sum]
    simp only [e0, e1]
    have e2 : ∀ y : Site L, B (y, 2) ^ 2 = 2 * π * q * s * B (y, 2) := by
      intro y; simp only [B]; split_ifs <;> ring
    simp [e2]
  have hsum : ∑ x, B (x, 2) = L * (2 * π * q * s) := by
    rw [sum_third, Finset.sum_congr rfl fun z _ => hfl z, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have h1 := G_sub E g h (0 : Bond L → ℝ) B
  have h2 := G_sub E g h A (0 : Plaq L → ℝ)
  have h3 := hm₀.2 _ _ hB
  have h4 := hE A
  simp only [Pi.zero_apply] at h2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, add_zero, sub_zero] at h2
  rw [hsq, hsum] at h1
  have hs' : (s : ℝ) ^ 2 = 1 := by exact_mod_cast hs
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have h5 : 1 / (2 * g ^ 2) * (2 * π * q * s * (L * (2 * π * q * s))) - h / g ^ 2 * (L * (2 * π * q * s))
      = 2 * π * q * L / g ^ 2 * (π * q - |h|) := by
    rw [← hsh]; linear_combination (2 * π ^ 2 * q ^ 2 * L / g ^ 2) * hs'
  have h6 : 2 * π * q * L / g ^ 2 * (π * q - |h|) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
  linarith

end NoFlux

#print axioms NoFlux.noFluxBelow
#print axioms NoFlux.noFluxLarge
#print axioms NoFlux.fluxCosts
#print axioms NoFlux.fluxAbove
