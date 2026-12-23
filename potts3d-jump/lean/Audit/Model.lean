/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PTMain
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# The theorem in other words

These definitions were written for the check of the statement, separately from the proof; they use Mathlib only: the nearest-neighbour graph on `(ℤ/L)³` as a `SimpleGraph`, the number of its edges with one colour, the expected share of the
favoured colour in the finite torus with field `ζ`. `θ(β) = lim_{ζ↓0} lim_{k→∞} share`, as an iterated limit (this is the usual definition of the spontaneous order
parameter, no derivative of a pressure occurs). `audit_main` is derived from `Potts.potts_jump`.
-/

open Finset Filter Topology

namespace Audit

/-- Nearest neighbours: `x ≠ y`, equal in all coordinates but one, and there `x_i - y_i = ± 1`. -/
def torus (L : ℕ) : SimpleGraph (Fin 3 → ZMod L) where
  Adj x y := x ≠ y ∧ ∃ i, (x i - y i = 1 ∨ y i - x i = 1) ∧ ∀ j, j ≠ i → x j = y j
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hi => ⟨hi.1.symm, fun j hj => (hi.2 j hj).symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open Classical in
/-- Number of edges whose two ends have one colour. -/
noncomputable def mono {q L : ℕ} [NeZero L] (s : (Fin 3 → ZMod L) → Fin q) : ℕ :=
  #((univ : Finset (Sym2 (Fin 3 → ZMod L))).filter fun e => e ∈ (torus L).edgeSet ∧ ∀ x ∈ e, ∀ y ∈ e, s x = s y)

/-- Number of sites with colour number 0. -/
def num {q L : ℕ} [NeZero L] (s : (Fin 3 → ZMod L) → Fin q) : ℕ := #(univ.filter fun x => (s x : ℕ) = 0)

/-- Boltzmann weight with field. -/
noncomputable def wt {q L : ℕ} [NeZero L] (β ζ : ℝ) (s : (Fin 3 → ZMod L) → Fin q) : ℝ := Real.exp (β * mono s + ζ * num s)

/-- Expected share of colour 0 in the torus of side `L`. -/
noncomputable def share (q L : ℕ) [NeZero L] (β ζ : ℝ) : ℝ :=
  (∑ s : (Fin 3 → ZMod L) → Fin q, wt β ζ s * ((num s : ℝ) / (L : ℝ) ^ 3)) / ∑ s : (Fin 3 → ZMod L) → Fin q, wt β ζ s

/-! ### The bonds of the statement are the edges of the graph, each counted once, for side at least 3 -/

theorem one_ne {L : ℕ} (hL : 3 ≤ L) : (1 : ZMod L) ≠ 0 := by
  intro h
  have : ((1 : ℕ) : ZMod L) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 L).1 this)
  omega

theorem two_ne {L : ℕ} (hL : 3 ≤ L) : (1 : ZMod L) + 1 ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod L) = 0 := by push_cast; rw [← h]; norm_num
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 L).1 this)
  omega

theorem mono_eq {q L : ℕ} [NeZero L] (hL : 3 ≤ L) (s : (Fin 3 → ZMod L) → Fin q) : mono s = Potts.equalBonds s := by
  classical
  have h1 : Potts.equalBonds s = #((univ : Finset ((Fin 3 → ZMod L) × Fin 3)).filter fun p => s p.1 = s (p.1 + Pi.single p.2 1)) := by
    rw [card_filter, Fintype.sum_prod_type]; rfl
  have o := one_ne hL
  have t := two_ne hL
  rw [h1, mono]
  symm
  refine card_bij (fun p _ => s(p.1, p.1 + Pi.single p.2 1)) ?_ ?_ ?_
  · rintro ⟨x, i⟩ hp
    have hp' : s x = s (x + Pi.single i 1) := by simpa using hp
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.mem_edgeSet]
    refine ⟨⟨fun h => o ?_, i, Or.inr (by simp), fun j hj => by simp [Pi.single_eq_of_ne hj]⟩, ?_⟩
    · have := congrFun h i
      simpa using this.symm
    · intro a ha b hb
      rcases Sym2.mem_iff.1 ha with rfl | rfl <;> rcases Sym2.mem_iff.1 hb with rfl | rfl
      · rfl
      · exact hp'
      · exact hp'.symm
      · rfl
  · rintro ⟨x, i⟩ _ ⟨y, j⟩ _ h
    have h' := Sym2.eq_iff.1 h
    rcases h' with ⟨rfl, h2⟩ | ⟨h2, h3⟩
    · have h4 : (Pi.single i 1 : Fin 3 → ZMod L) = Pi.single j 1 := add_left_cancel h2
      by_cases hij : i = j
      · rw [hij]
      · exfalso; have := congrFun h4 i; rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at this; exact o this
    · exfalso
      simp only at h2 h3
      rw [h2, add_assoc] at h3
      have h4 : (Pi.single j 1 + Pi.single i 1 : Fin 3 → ZMod L) = 0 := by simpa using h3
      have h5 := congrFun h4 i
      by_cases hij : i = j
      · subst hij; simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at h5; exact t h5
      · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.zero_apply, zero_add] at h5; exact o h5
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_filter, mem_univ, true_and, SimpleGraph.mem_edgeSet] at he
      obtain ⟨⟨_, i, hi, hj⟩, hs⟩ := he
      have hxy : s x = s y := hs x (Sym2.mem_mk_left x y) y (Sym2.mem_mk_right x y)
      rcases hi with h | h
      · have e1 : x = y + Pi.single i 1 := by
          funext j
          by_cases hji : j = i
          · subst hji; rw [Pi.add_apply, Pi.single_eq_same, ← h]; ring
          · rw [Pi.add_apply, Pi.single_eq_of_ne hji, add_zero, hj j hji]
        refine ⟨(y, i), by simp only [mem_filter, mem_univ, true_and]; rw [← e1, hxy], ?_⟩
        simp only; rw [← e1]; exact Sym2.eq_swap
      · have e1 : y = x + Pi.single i 1 := by
          funext j
          by_cases hji : j = i
          · subst hji; rw [Pi.add_apply, Pi.single_eq_same, ← h]; ring
          · rw [Pi.add_apply, Pi.single_eq_of_ne hji, add_zero, hj j hji]
        refine ⟨(x, i), by simp only [mem_filter, mem_univ, true_and]; rw [← e1, hxy], ?_⟩
        simp only; rw [← e1]

/-- The torus graph has `3 L³` edges. -/
theorem edges {L : ℕ} [NeZero L] (hL : 3 ≤ L) : mono (fun _ : Fin 3 → ZMod L => (0 : Fin 1)) = 3 * L ^ 3 := by
  rw [mono_eq hL]; simp [Potts.equalBonds, ZMod.card, mul_comm]

theorem num_eq {q L : ℕ} [NeZero L] (s : (Fin 3 → ZMod L) → Fin q) : num s = Potts.favoured s := by
  rw [num, card_filter]; rfl

theorem Z_eq {q L : ℕ} [NeZero L] (hL : 3 ≤ L) (β ζ : ℝ) : ∑ s : (Fin 3 → ZMod L) → Fin q, wt β ζ s = Potts.Z q L β ζ :=
  sum_congr rfl fun s _ => by rw [wt, mono_eq hL, num_eq]

/-! ### The density is the iterated limit of the share -/

section var
variable {A : Type*} [Fintype A] [Nonempty A] (a F : A → ℝ)

theorem var_nonneg (ha : ∀ s, 0 < a s) (ζ : ℝ) : 0 ≤ Potts.eM a F (fun s => F s ^ 2) ζ - Potts.eM a F F ζ ^ 2 := by
  have hZ := Potts.eZ_pos a F ha ζ
  have h : (∑ s, a s * Real.exp (ζ * F s) * F s) ^ 2 ≤ (∑ s, a s * Real.exp (ζ * F s)) * ∑ s, a s * Real.exp (ζ * F s) * F s ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_eq_mul univ (fun s _ => (mul_pos (ha s) (Real.exp_pos _)).le)
      (fun s _ => mul_nonneg (mul_pos (ha s) (Real.exp_pos _)).le (sq_nonneg _)) (fun s _ => by ring)
  change (∑ s, a s * Real.exp (ζ * F s) * F s) ^ 2 ≤ Potts.eZ a F ζ * _ at h
  rw [Potts.eM, Potts.eM, div_pow, sub_nonneg, div_le_div_iff₀ (by positivity) hZ]
  nlinarith [mul_le_mul_of_nonneg_right h hZ.le]
end var

section share
variable {q L : ℕ} [NeZero L]

theorem share_eq (hL : 3 ≤ L) (β ζ : ℝ) : share q L β ζ
    = ((L : ℝ) ^ 3)⁻¹ * Potts.eM (fun s : (Fin 3 → ZMod L) → Fin q => Real.exp (β * Potts.equalBonds s)) (fun s => (Potts.favoured s : ℝ))
        (fun s => (Potts.favoured s : ℝ)) ζ := by
  have h : ∀ s : (Fin 3 → ZMod L) → Fin q, wt β ζ s = Real.exp (β * Potts.equalBonds s) * Real.exp (ζ * (Potts.favoured s : ℝ)) := fun s => by
    rw [wt, mono_eq hL, num_eq, Real.exp_add]
  rw [share, Potts.eM, Potts.eZ, ← mul_div_assoc, mul_sum]
  simp only [h, num_eq]
  congr 1
  exact sum_congr rfl fun s _ => by ring

theorem press_eq (β : ℝ) : Potts.press q L β = fun ζ => ((L : ℝ) ^ 3)⁻¹ *
    Real.log (Potts.eZ (fun s : (Fin 3 → ZMod L) → Fin q => Real.exp (β * Potts.equalBonds s)) (fun s => (Potts.favoured s : ℝ)) ζ) := by
  funext ζ
  rw [Potts.press, div_eq_inv_mul, Potts.Z, Potts.eZ]
  congr 2
  exact sum_congr rfl fun s _ => Real.exp_add _ _

/-- The derivative of the pressure of a finite torus in the field is the expected share. -/
theorem press_deriv (hq : 1 ≤ q) (hL : 3 ≤ L) (β ζ : ℝ) : HasDerivAt (Potts.press q L β) (share q L β ζ) ζ := by
  haveI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  rw [press_eq, share_eq hL]
  exact (Potts.expfam_deriv _ _ (fun _ => Real.exp_pos _) ζ).const_mul _

/-- The share does not decrease in the field. -/
theorem share_mono (hq : 1 ≤ q) (hL : 3 ≤ L) (β : ℝ) : Monotone (share q L β) := by
  haveI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have h : share q L β = fun ζ => ((L : ℝ) ^ 3)⁻¹ * Potts.eM (fun s : (Fin 3 → ZMod L) → Fin q => Real.exp (β * Potts.equalBonds s))
      (fun s => (Potts.favoured s : ℝ)) (fun s => (Potts.favoured s : ℝ)) ζ := funext fun ζ => share_eq hL β ζ
  rw [h]
  exact monotone_of_hasDerivAt_nonneg (fun ζ => (Potts.expfam_deriv2 _ _ (fun _ => Real.exp_pos _) ζ).const_mul _)
    fun ζ => mul_nonneg (by positivity) (var_nonneg _ _ (fun _ => Real.exp_pos _) ζ)
end share

/-- **The density of the statement is the usual order parameter**: first the torus grows, then the field tends to 0. -/
theorem order_parameter {q : ℕ} (hq : 1 ≤ q) {p : ℝ → ℝ → ℝ} {θ : ℝ → ℝ} (hp : Potts.IsPressure q p) (hθ : Potts.IsDensity p θ) {β : ℝ} (hβ : 0 < β)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ ζ, 0 < ζ → ζ < δ → ∀ᶠ k : ℕ in atTop, |share q (2 ^ k) β ζ - θ β| < ε := by
  have h1 : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), θ β - ε / 4 < (p β ζ - p β 0) / ζ ∧ (p β ζ - p β 0) / ζ < θ β + ε / 4 :=
    ((hθ β hβ).eventually (lt_mem_nhds (by linarith))).and ((hθ β hβ).eventually (gt_mem_nhds (by linarith)))
  obtain ⟨r, hr, hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h1
  have hr0 : (0 : ℝ) < r := hr
  refine ⟨r / 2, by linarith, fun ζ hζ hζr => ?_⟩
  have a1 := (hb ⟨hζ, by linarith⟩ : θ β - ε / 4 < (p β ζ - p β 0) / ζ ∧ (p β ζ - p β 0) / ζ < θ β + ε / 4)
  have a2 := (hb ⟨by linarith, by linarith⟩ : θ β - ε / 4 < (p β (2 * ζ) - p β 0) / (2 * ζ) ∧ (p β (2 * ζ) - p β 0) / (2 * ζ) < θ β + ε / 4)
  have b1 : θ β - ε < (p β ζ - p β 0) / ζ := by linarith [a1.1]
  have b2 : (p β (2 * ζ) - p β ζ) / ζ < θ β + ε := by
    have c1 := a1.1
    have c2 := a2.2
    rw [lt_div_iff₀ hζ] at c1
    rw [div_lt_iff₀ (by linarith)] at c2
    rw [div_lt_iff₀ hζ]; nlinarith
  have t1 : Tendsto (fun k : ℕ => (Potts.press q (2 ^ k) β ζ - Potts.press q (2 ^ k) β 0) / ζ) atTop (𝓝 ((p β ζ - p β 0) / ζ)) :=
    ((hp β ζ).sub (hp β 0)).div_const ζ
  have t2 : Tendsto (fun k : ℕ => (Potts.press q (2 ^ k) β (2 * ζ) - Potts.press q (2 ^ k) β ζ) / ζ) atTop (𝓝 ((p β (2 * ζ) - p β ζ) / ζ)) :=
    ((hp β _).sub (hp β ζ)).div_const ζ
  filter_upwards [t1.eventually (lt_mem_nhds b1), t2.eventually (gt_mem_nhds b2), eventually_ge_atTop 2] with k k1 k2 k3
  have hL : 3 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) k3)
  have hd := fun z => press_deriv (q := q) (L := 2 ^ k) hq hL β z
  have hm := share_mono (q := q) (L := 2 ^ k) hq hL β
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope _ _ hζ (fun z _ => (hd z).continuousAt.continuousWithinAt) fun z _ => hd z
  obtain ⟨e, he, he'⟩ := exists_hasDerivAt_eq_slope _ _ (show ζ < 2 * ζ by linarith) (fun z _ => (hd z).continuousAt.continuousWithinAt) fun z _ => hd z
  rw [sub_zero] at hc'
  rw [show 2 * ζ - ζ = ζ by ring] at he'
  rw [← hc'] at k1
  rw [← he'] at k2
  rw [abs_lt]
  constructor
  · linarith [hm hc.2.le]
  · linarith [hm he.1.le]

/-- **The theorem in other words.** For every `q ≥ 27` there is a function `θ` such that for every `β > 0` the number `θ β` is the iterated limit
(`L = 2^k → ∞`, then `ζ ↓ 0`) of the expected share of the favoured colour in the nearest-neighbour Potts model on `(ℤ/L)³`; and there is `β' > 0` with values
`θ ≤ 0.39` and values `θ ≥ 0.61` in every neighbourhood of `β'`. In particular `θ` is not continuous at `β'`. -/
theorem audit_main {q : ℕ} (hq : 27 ≤ q) : ∃ θ : ℝ → ℝ,
    (∀ β > 0, ∀ ε > 0, ∃ δ > 0, ∀ ζ, 0 < ζ → ζ < δ → ∀ᶠ k : ℕ in atTop, |share q (2 ^ k) β ζ - θ β| < ε) ∧
    ∃ β' > 0, (∀ r > 0, (∃ x > 0, |x - β'| < r ∧ θ x ≤ 39 / 100) ∧ ∃ y > 0, |y - β'| < r ∧ 61 / 100 ≤ θ y) ∧ ¬ ContinuousAt θ β' := by
  obtain ⟨p, θ, hp, hθ, β₀, β₁, h0, h01, ha, hb, hgap⟩ := Potts.potts_jump hq
  refine ⟨θ, fun β hβ ε hε => order_parameter (by omega) hp hθ hβ hε, ?_⟩
  norm_num at ha hb hgap
  set S : Set ℝ := {β | β₀ ≤ β ∧ 61 / 100 ≤ θ β} with hS
  have hne : S.Nonempty := ⟨β₁, h01.le, hb⟩
  have hbd : BddBelow S := ⟨β₀, fun β h => h.1⟩
  have hge : β₀ ≤ sInf S := le_csInf hne fun β h => h.1
  have hpos : 0 < sInf S := h0.trans_le hge
  have key : ∀ r > 0, (∃ x > 0, |x - sInf S| < r ∧ θ x ≤ 39 / 100) ∧ ∃ y > 0, |y - sInf S| < r ∧ 61 / 100 ≤ θ y := by
    intro r hr
    constructor
    · by_cases hin : sInf S ∈ S
      · have hlt : β₀ < sInf S := lt_of_le_of_ne hge fun h => by have := hin.2; rw [← h] at this; linarith
        refine ⟨max β₀ (sInf S - r / 2), lt_max_of_lt_left h0, ?_, ?_⟩
        · have h1 : max β₀ (sInf S - r / 2) < sInf S := max_lt hlt (by linarith)
          have h2 := le_max_right β₀ (sInf S - r / 2)
          rw [abs_lt]; constructor <;> linarith
        · rcases hgap _ (le_max_left β₀ (sInf S - r / 2)) with h | h
          · exact h
          · exact absurd (csInf_le hbd ⟨le_max_left _ _, h⟩) (not_le.2 (max_lt hlt (by linarith)))
      · refine ⟨sInf S, hpos, by simpa using hr, ?_⟩
        rcases hgap _ hge with h | h
        · exact h
        · exact absurd ⟨hge, h⟩ hin
    · obtain ⟨y, hy, hyr⟩ := exists_lt_of_csInf_lt hne (show sInf S < sInf S + r by linarith)
      have := csInf_le hbd hy
      exact ⟨y, h0.trans_le hy.1, by rw [abs_lt]; constructor <;> linarith, hy.2⟩
  refine ⟨sInf S, hpos, key, fun hc => ?_⟩
  obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.1 hc (1 / 10) (by norm_num)
  obtain ⟨⟨x, _, hx, hx'⟩, y, _, hy, hy'⟩ := key r hr
  have d1 := abs_lt.1 (h hx)
  have d2 := abs_lt.1 (h hy)
  linarith [d1.1, d2.2]

end Audit

#print axioms Audit.mono_eq
#print axioms Audit.order_parameter
#print axioms Audit.audit_main
