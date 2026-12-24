/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Field.Expel

/-!
# No magnetic flux below `H₀` from the WEAKER local inequality (with the term `∑ B²`)

For blocks with a large anisotropy (repulsion only) the paper proves only `E(A) - E(0) ≥ a M(A) - C ∑_p B_p² - δ L`, for every `δ > 0` when the side `L` is large.  This file shows that this is enough:
the field energy `(1/2g²) ∑ B²` pays for the part `τ C ∑ B²` of a fraction `τ ≤ 1` of the inequality.
`Hτ g a C τ = (g²/2π) / (1/(2τa) + 1/(4π²(1/(2g²) - τC)))`, and `H₀` is the supremum over `τ` and over all pairs `(a, C)` for which the inequality holds: equation (H0) of the paper.
-/

open scoped Real

namespace NoFlux
variable {L : ℕ} [NeZero L]

/-- The weaker hypothesis on the matter, on one torus: no field lowers its energy, and `E(A) - E(0) ≥ a M(A) - C ∑_p B_p² - D` for every gauge field with every magnetic field `B` of it. -/
def WeakMatter (q : ℕ) (E : (Bond L → ℝ) → ℝ) (a C D : ℝ) : Prop :=
  (∀ A, E 0 ≤ E A) ∧ ∀ (A : Bond L → ℝ) (B : Plaq L → ℝ), IsField q A B → a * M A - C * ∑ p, B p ^ 2 - D ≤ E A - E 0
/-- The field for one choice of `a`, `C` and of the fraction `τ` of the local inequality that is used. -/
noncomputable def Hτ (g a C τ : ℝ) : ℝ := g ^ 2 / (2 * π) * (1 / (1 / (2 * (τ * a)) + 1 / (4 * π ^ 2 * (1 / (2 * g ^ 2) - τ * C))))
/-- The weaker inequality for a family of energies on all large even tori: the last term is `δ L` with any `δ > 0`; `a` and `C` do not depend on `L` or `δ`. -/
def Weak (q : ℕ) (E : ∀ L : ℕ, (Bond L → ℝ) → ℝ) (a C : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ L₁ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₁ ≤ L → WeakMatter q (E L) a C (δ * L)
/-- **The field `H₀`** (equation (H0) of the paper). -/
noncomputable def H₀ (q : ℕ) (E : ∀ L : ℕ, (Bond L → ℝ) → ℝ) (g : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ a C τ : ℝ, 0 < a ∧ 0 ≤ C ∧ 0 < τ ∧ τ ≤ 1 ∧ τ * C < 1 / (2 * g ^ 2) ∧ Weak q E a C ∧ x = Hτ g a C τ}

theorem Hτ_pos {g a C τ : ℝ} (hg : 0 < g) (ha : 0 < a) (hτ : 0 < τ) (hC : τ * C < 1 / (2 * g ^ 2)) : 0 < Hτ g a C τ := by
  have hπ := Real.pi_pos
  have hκ : 0 < 1 / (2 * g ^ 2) - τ * C := by linarith
  unfold Hτ; positivity
/-- With `C = 0` and `τ = 1` this is `H₁`. -/
theorem Hτ_one {g a : ℝ} (hg : 0 < g) (ha : 0 < a) : Hτ g a 0 1 = H₁ g a := by
  have hπ := Real.pi_pos
  have hS : 0 < 1 / π + π / (g ^ 2 * a) := by positivity
  have d1 : 1 / (2 * (1 * a)) + 1 / (4 * π ^ 2 * (1 / (2 * g ^ 2) - 1 * 0)) = g ^ 2 / (2 * π) * (1 / π + π / (g ^ 2 * a)) := by
    rw [mul_zero, sub_zero, one_mul]; field_simp <;> ring
  unfold Hτ H₁; rw [d1]
  generalize 1 / π + π / (g ^ 2 * a) = S at hS
  field_simp
/-- `Hτ < π`: below the field above which every minimiser has a field. -/
theorem Hτ_lt_pi {g a C τ : ℝ} (hg : 0 < g) (ha : 0 < a) (hC : 0 ≤ C) (hτ : 0 < τ) (hc : τ * C < 1 / (2 * g ^ 2)) : Hτ g a C τ < π := by
  have hπ := Real.pi_pos
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 1 / (2 * g ^ 2) - τ * C := ⟨_, rfl⟩
  have k0 : 0 < κ := by linarith
  have k1 : κ ≤ 1 / (2 * g ^ 2) := by rw [hκ]; have := mul_nonneg hτ.le hC; linarith
  have h1 : g ^ 2 / (2 * π ^ 2) ≤ 1 / (4 * π ^ 2 * κ) := by
    rw [le_div_iff₀ (by positivity)]
    calc g ^ 2 / (2 * π ^ 2) * (4 * π ^ 2 * κ) ≤ g ^ 2 / (2 * π ^ 2) * (4 * π ^ 2 * (1 / (2 * g ^ 2))) := by gcongr
      _ = 1 := by field_simp <;> ring
  have h2 : 0 < 1 / (2 * (τ * a)) := by positivity
  unfold Hτ; rw [← hκ, ← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity)]
  calc g ^ 2 / (2 * π) = π * (g ^ 2 / (2 * π ^ 2)) := by field_simp
    _ < π * (1 / (2 * (τ * a)) + 1 / (4 * π ^ 2 * κ)) := mul_lt_mul_of_pos_left (by linarith) hπ
/-- `τ = 1`, small charge: `Hτ = (g² a/π) / (1 + g² a/(π² (1 - 2 g² C)))`; the first factor is the leading term of the paper (Theorem main (ii)). -/
theorem Hτ_small {g a C : ℝ} (hg : 0 < g) (ha : 0 < a) (hc : C < 1 / (2 * g ^ 2)) :
    Hτ g a C 1 = g ^ 2 * a / π / (1 + g ^ 2 * a / (π ^ 2 * (1 - 2 * g ^ 2 * C))) := by
  have hπ := Real.pi_pos
  rw [lt_div_iff₀ (by positivity)] at hc
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - 2 * g ^ 2 * C := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; linarith
  have e : 1 / (2 * g ^ 2) - 1 * C = u / (2 * g ^ 2) := by rw [hu]; field_simp
  unfold Hτ; rw [e, ← hu, one_mul]
  field_simp <;> ring

variable {E : (Bond L → ℝ) → ℝ}
/-- **The cost of flux** `2πk` through the planes orthogonal to direction 3, from the weaker inequality. -/
theorem flux_cost_weak {q : ℕ} {g a C D τ : ℝ} (hg : 0 < g) (ha : 0 < a) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hC : τ * C < 1 / (2 * g ^ 2)) (hloc : WeakMatter q E a C D) (h : ℝ) {A : Bond L → ℝ}
    {B : Plaq L → ℝ} (hB : IsField q A B) {m : ℤ} (hk : ∀ z, flux B z = 2 * π * (q * m)) :
    2 * π / g ^ 2 * (Hτ g a C τ - |h|) * |(q * m : ℝ)| * L - τ * D ≤ G E g h A B - G E g h 0 0 := by
  have hπ := Real.pi_pos
  obtain ⟨k, hkk⟩ : ∃ k : ℤ, (q * m : ℝ) = k := ⟨q * m, by push_cast; ring⟩
  rw [hkk] at hk ⊢
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 1 / (2 * g ^ 2) - τ * C := ⟨_, rfl⟩
  have k0 : 0 < κ := by linarith
  obtain ⟨W, hW, hs⟩ := QFlux.flux_weight_three hB.three (fun z => (flux_eq B z).symm.trans (hk z)) (κ := κ) (mul_pos hτ ha) k0
  have h1 : τ * (a * ∑ x, W x - C * ∑ p, B p ^ 2 - D) ≤ E A - E 0 := by
    have e1 := hloc.2 A B hB
    have e2 := mul_le_mul_of_nonneg_left (le_M (show Admissible A W from hW)) ha.le
    have e3 : 0 ≤ E A - E 0 := sub_nonneg.2 (hloc.1 A)
    calc τ * (a * ∑ x, W x - C * ∑ p, B p ^ 2 - D) ≤ τ * (E A - E 0) := mul_le_mul_of_nonneg_left (by linarith) hτ.le
      _ ≤ 1 * (E A - E 0) := mul_le_mul_of_nonneg_right hτ1 e3
      _ = _ := one_mul _
  have h2 : ∑ x, B (x, 2) ^ 2 ≤ ∑ p, B p ^ 2 := by
    rw [sum_plaq fun p => B p ^ 2]
    have := Finset.sum_nonneg fun (x : Site L) (_ : x ∈ Finset.univ) => sq_nonneg (B (x, 0))
    have := Finset.sum_nonneg fun (x : Site L) (_ : x ∈ Finset.univ) => sq_nonneg (B (x, 1))
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 k0.le
  have h4 : ∑ x, B (x, 2) = L * (2 * π * k) := by
    rw [sum_third, Finset.sum_congr rfl fun z _ => hk z, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have h5 : (L : ℝ) * (|(k : ℝ)| / (1 / (2 * (τ * a)) + 1 / (4 * π ^ 2 * κ))) = 2 * π / g ^ 2 * Hτ g a C τ * |(k : ℝ)| * L := by
    have hS : 0 < 1 / (2 * (τ * a)) + 1 / (4 * π ^ 2 * κ) := by positivity
    unfold Hτ; rw [← hκ]
    generalize 1 / (2 * (τ * a)) + 1 / (4 * π ^ 2 * κ) = S at hS
    field_simp
  rw [h5] at hs
  have h6 : h / g ^ 2 * (L * (2 * π * k)) ≤ 2 * π / g ^ 2 * |h| * |(k : ℝ)| * L := by
    have h7 : h * k ≤ |h| * |(k : ℝ)| := by rw [← abs_mul]; exact le_abs_self _
    have h8 : (0 : ℝ) ≤ 2 * π / g ^ 2 * L := by positivity
    calc h / g ^ 2 * (L * (2 * π * k)) = 2 * π / g ^ 2 * L * (h * k) := by ring
      _ ≤ 2 * π / g ^ 2 * L * (|h| * |(k : ℝ)|) := mul_le_mul_of_nonneg_left h7 h8
      _ = _ := by ring
  rw [G_sub, h4]
  have h9 : κ * ∑ p, B p ^ 2 = 1 / (2 * g ^ 2) * ∑ p, B p ^ 2 - τ * (C * ∑ p, B p ^ 2) := by rw [hκ]; ring
  have h10 : τ * (a * ∑ x, W x - C * ∑ p, B p ^ 2 - D) = τ * a * ∑ x, W x - τ * (C * ∑ p, B p ^ 2) - τ * D := by ring
  have h11 : 2 * π / g ^ 2 * (Hτ g a C τ - |h|) * |(k : ℝ)| * L = 2 * π / g ^ 2 * Hτ g a C τ * |(k : ℝ)| * L - 2 * π / g ^ 2 * |h| * |(k : ℝ)| * L := by ring
  rw [h9] at h3; rw [h10] at h1; rw [h11]
  linarith

/-- **No flux below `Hτ`, on one torus.**  Also: a minimiser has `a M(A) ≤ D`. -/
theorem noFlux_weak {q : ℕ} {g a C D τ h : ℝ} (hg : 0 < g) (ha : 0 < a) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hC : τ * C < 1 / (2 * g ^ 2)) (hloc : WeakMatter q E a C D) (hh : |h| < Hτ g a C τ)
    (hL : τ * D < 2 * π / g ^ 2 * (Hτ g a C τ - |h|) * L) :
    IsMinimiser q E g h 0 0 ∧ ∀ (A : Bond L → ℝ) (B : Plaq L → ℝ), IsMinimiser q E g h A B → (∀ p, B p = 0) ∧ E A = E 0 ∧ a * M A ≤ D := by
  have hπ := Real.pi_pos
  have hδ : 0 < Hτ g a C τ - |h| := by linarith
  have key : ∀ (A : Bond L → ℝ) (B : Plaq L → ℝ), IsField q A B → G E g h 0 0 ≤ G E g h A B ∧
      (G E g h A B ≤ G E g h 0 0 → (∀ p, B p = 0) ∧ E A = E 0 ∧ a * M A ≤ D) := by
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
      have h10 := hloc.2 A B hB
      rw [h9, mul_zero, sub_zero] at h10
      refine ⟨fun p => ?_, by linarith, by linarith⟩
      have := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg (B p)).1 h9 p (Finset.mem_univ p)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    · have h1 := flux_cost_weak hg ha hτ hτ1 hC hloc h hB hk
      have h2 : (1 : ℝ) ≤ |(q * m : ℝ)| := by
        have e : (q * m : ℝ) = ((q * m : ℤ) : ℝ) := by push_cast; ring
        rw [e] at hk0 ⊢
        exact_mod_cast Int.one_le_abs (show (q * m : ℤ) ≠ 0 from fun e0 => hk0 (by rw [e0]; simp))
      have h4 : 2 * π / g ^ 2 * (Hτ g a C τ - |h|) * L ≤ 2 * π / g ^ 2 * (Hτ g a C τ - |h|) * |(q * m : ℝ)| * L := by
        have h5 : 0 ≤ 2 * π / g ^ 2 * (Hτ g a C τ - |h|) * L := by positivity
        calc _ ≤ 2 * π / g ^ 2 * (Hτ g a C τ - |h|) * L * |(q * m : ℝ)| := le_mul_of_one_le_right h5 h2
          _ = _ := by ring
      exact ⟨by linarith, fun h7 => absurd h7 (by linarith)⟩
  exact ⟨⟨isField_zero q, fun A B hB => (key A B hB).1⟩, fun A B hm => (key A B hm.1).2 (hm.2 0 0 (isField_zero q))⟩

/-- **No flux below `H₀`** (paper, Theorem main (i)), for any family of energies with the weaker inequality: for `|h| < H₀` and every large even torus the state without field is a minimiser,
and every minimiser has `B = 0` on every plaquette and the matter energy `E(0)`. -/
theorem noFlux_H₀ {q : ℕ} {E : ∀ L : ℕ, (Bond L → ℝ) → ℝ} {g h : ℝ} (hg : 0 < g) (hh : |h| < H₀ q E g) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → IsMinimiser q (E L) g h 0 0 ∧
      ∀ (A : Bond L → ℝ) (B : Plaq L → ℝ), IsMinimiser q (E L) g h A B → (∀ p, B p = 0) ∧ E L A = E L 0 := by
  have hπ := Real.pi_pos
  have hne : {x : ℝ | ∃ a C τ : ℝ, 0 < a ∧ 0 ≤ C ∧ 0 < τ ∧ τ ≤ 1 ∧ τ * C < 1 / (2 * g ^ 2) ∧ Weak q E a C ∧ x = Hτ g a C τ}.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    unfold H₀ at hh; rw [hc, Real.sSup_empty] at hh
    exact absurd hh (not_lt.2 (abs_nonneg h))
  obtain ⟨x, ⟨a, C, τ, ha, -, hτ, hτ1, hC, hw, rfl⟩, hx⟩ := exists_lt_of_lt_csSup hne hh
  have hδ : 0 < Hτ g a C τ - |h| := by linarith
  have hε : 0 < π / g ^ 2 * (Hτ g a C τ - |h|) := by positivity
  obtain ⟨L₁, h1⟩ := hw _ hε
  refine ⟨L₁, fun L _ hL hLn => ?_⟩
  have hLp : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  obtain ⟨h2, h3⟩ := noFlux_weak hg ha hτ hτ1 hC (h1 L hL hLn) hx (by
    have h4 : 0 < π / g ^ 2 * (Hτ g a C τ - |h|) * L := by positivity
    calc τ * (π / g ^ 2 * (Hτ g a C τ - |h|) * L) ≤ 1 * (π / g ^ 2 * (Hτ g a C τ - |h|) * L) := mul_le_mul_of_nonneg_right hτ1 h4.le
      _ < 2 * (π / g ^ 2 * (Hτ g a C τ - |h|) * L) := by linarith
      _ = _ := by ring)
  exact ⟨h2, fun A B hm => ⟨(h3 A B hm).1, (h3 A B hm).2.1⟩⟩

theorem H₀_bdd {q : ℕ} {E : ∀ L : ℕ, (Bond L → ℝ) → ℝ} {g : ℝ} (hg : 0 < g) :
    BddAbove {x : ℝ | ∃ a C τ : ℝ, 0 < a ∧ 0 ≤ C ∧ 0 < τ ∧ τ ≤ 1 ∧ τ * C < 1 / (2 * g ^ 2) ∧ Weak q E a C ∧ x = Hτ g a C τ} :=
  ⟨π, by rintro x ⟨a, C, τ, ha, h0, hτ, -, hC, -, rfl⟩; exact (Hτ_lt_pi hg ha h0 hτ hC).le⟩
/-- Every choice of `a`, `C`, `τ` gives a lower bound of `H₀`. -/
theorem le_H₀ {q : ℕ} {E : ∀ L : ℕ, (Bond L → ℝ) → ℝ} {g a C τ : ℝ} (hg : 0 < g) (ha : 0 < a) (h0 : 0 ≤ C) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hC : τ * C < 1 / (2 * g ^ 2)) (hw : Weak q E a C) :
    Hτ g a C τ ≤ H₀ q E g := le_csSup (H₀_bdd hg) ⟨a, C, τ, ha, h0, hτ, hτ1, hC, hw, rfl⟩
/-- `H₀ ≤ π`. -/
theorem H₀_le_pi {q : ℕ} {E : ∀ L : ℕ, (Bond L → ℝ) → ℝ} {g : ℝ} (hg : 0 < g) : H₀ q E g ≤ π :=
  Real.sSup_le (by rintro x ⟨a, C, τ, ha, h0, hτ, -, hC, -, rfl⟩; exact (Hτ_lt_pi hg ha h0 hτ hC).le) Real.pi_pos.le
/-- **`H₀ > 0` for every charge `g > 0`**, however large the constant `C` in front of `∑ B²` is. -/
theorem H₀_pos {q : ℕ} {E : ∀ L : ℕ, (Bond L → ℝ) → ℝ} {g a C : ℝ} (hg : 0 < g) (ha : 0 < a) (h0 : 0 ≤ C) (hw : Weak q E a C) : 0 < H₀ q E g := by
  have hs : 0 < 1 + 2 * g ^ 2 * C := by positivity
  have hτ : 0 < 1 / (1 + 2 * g ^ 2 * C) := by positivity
  have hτ1 : 1 / (1 + 2 * g ^ 2 * C) ≤ 1 := by rw [div_le_one hs]; have : 0 ≤ 2 * g ^ 2 * C := by positivity
                                               linarith
  have hC : 1 / (1 + 2 * g ^ 2 * C) * C < 1 / (2 * g ^ 2) := by
    rw [one_div_mul_eq_div, div_lt_div_iff₀ hs (by positivity)]; linarith
  exact (Hτ_pos hg ha hτ hC).trans_le (le_H₀ hg ha h0 hτ hτ1 hC hw)

/-- The strong local inequality (`LocalMatter`, no `∑ B²`, a constant `C`) implies the weaker one with `C = 0`; so `H₁ ≤ H₀`. -/
theorem weak_of_local {q : ℕ} {E : ∀ L : ℕ, (Bond L → ℝ) → ℝ} {a C : ℝ} {L₁ : ℕ} (h : ∀ (L : ℕ) [NeZero L], Even L → L₁ ≤ L → LocalMatter (E L) a C) : Weak q E a 0 := by
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_nat_gt (C / δ)
  refine ⟨max L₁ n, fun L _ hL hLn => ?_⟩
  have h1 := h L hL ((le_max_left _ _).trans hLn)
  have h2 : (n : ℝ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hLn
  have h3 : C ≤ δ * L := by
    rw [div_lt_iff₀ hδ] at hn
    have := mul_le_mul_of_nonneg_left h2 hδ.le; linarith
  exact ⟨h1.1, fun A B _ => by have := h1.2 A; rw [zero_mul, sub_zero]; linarith⟩
theorem H₁_le_H₀ {q : ℕ} {E : ∀ L : ℕ, (Bond L → ℝ) → ℝ} {g a C : ℝ} {L₁ : ℕ} (hg : 0 < g) (ha : 0 < a)
    (h : ∀ (L : ℕ) [NeZero L], Even L → L₁ ≤ L → LocalMatter (E L) a C) : H₁ g a ≤ H₀ q E g := by
  rw [← Hτ_one hg ha]
  exact le_H₀ hg ha le_rfl one_pos le_rfl (by rw [mul_zero]; positivity) (weak_of_local h)

end NoFlux

#print axioms NoFlux.noFlux_H₀
#print axioms NoFlux.H₀_pos
#print axioms NoFlux.H₁_le_H₀
#print axioms NoFlux.Hτ_small
