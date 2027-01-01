import Doped.Ground
import Doped.Pairs

/-!
# The theorem

`pairOrder : PairOrderAtEveryDoping`, and the form with a fixed doping `δ` and the number of electrons `2 ⌊(4 - δ) L³ / 2⌋` (`pairOrder_at`).
-/

open Finset BoseHubbard
open scoped ComplexConjugate InnerProductSpace
open PairOrder (Electrons)

namespace Doped

/-- The sites of `Statement` are the sites of the theorem on hard-core bosons that is used. -/
theorem site_eq (L : ℕ) : Site L = HardCore.Site L := rfl

theorem pairOrder.{u} : PairOrderAtEveryDoping.{u} := by
  intro δ hδ
  obtain ⟨κ, κ0, L₀, h⟩ := pairs hδ
  refine ⟨κ, κ0, max 3 L₀, ?_⟩
  intro L _ hL₀ J U K t ht hJ hU hK H _ _ _ c vac he Ne hev d1 d2 Ψ hΨ v j v' j' hd
  have hL : 3 ≤ L := (le_max_left _ _).trans hL₀
  have hV := Vol_pos (d := 3) (L := L)
  have hVe : Vol 3 L = (L : ℝ) ^ 3 := Vol_eq
  rw [doping, ← hVe] at d1 d2
  have cV : (Fintype.card (Site L) : ℝ) = Vol 3 L := rfl
  rw [le_div_iff₀ hV] at d1
  rw [div_le_iff₀ hV] at d2
  have hle : Ne ≤ 4 * Fintype.card (Site L) := by
    have : (Ne : ℝ) ≤ 4 * Fintype.card (Site L) := by rw [cV]; nlinarith [mul_pos hδ hV]
    exact_mod_cast this
  obtain ⟨Nh, hNh⟩ := Nat.exists_eq_add_of_le' hle
  have hN : (Nh : ℝ) = 4 * Vol 3 L - Ne := by
    have : (4 * Fintype.card (Site L) : ℝ) = Nh + Ne := by exact_mod_cast hNh
    rw [cV] at this; linarith
  have e1 : 1 ≤ Nh := by
    have : (0 : ℝ) < Nh := by rw [hN]; nlinarith [mul_pos hδ hV]
    exact_mod_cast this
  have e2 : Nh < Fintype.card (Site L) := by
    have : (Nh : ℝ) < Fintype.card (Site L) := by rw [hN, cV]; nlinarith [mul_pos hδ hV]
    exact_mod_cast this
  have e3 : Even Nh := by
    have h3 : Even (Nh + Ne) := by rw [← hNh]; exact Even.mul_right (by decide) _
    exact (Nat.even_add.mp h3).mpr hev
  obtain ⟨f, hf, hc⟩ := ground_corr he hL ht hJ hU hK hNh.symm e1 e2 e3 hΨ
  rw [hc v j v' j' hd]
  simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton, not_or] at hd
  have hvw := ne_step hL v j
  have hvw' := ne_step hL v' j'
  have tp : ∀ (v : Site L) (j : Fin 3), 1 ≤ (xy hL).t v (v + step j) := fun v j => by
    rw [xy_t]; exact_mod_cast tn_pos v j
  refine h L hL ((le_max_right _ _).trans hL₀) Nh e2.le (by rw [le_div_iff₀ hV, hN]; exact d1) (by rw [div_le_iff₀ hV, hN]; exact d2) f hf
    ![v', v' + step j', v, v + step j] ?_ (tp v' j') (tp v j)
  obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hd
  exact inj4 hvw' (fun e => n1 e.symm) (fun e => n3 e.symm) (fun e => n2 e.symm) (fun e => n4 e.symm) hvw

/-- The number of electrons at the doping `δ`: the largest even number that is at most `(4 - δ) L³`. -/
noncomputable def electronsAt (δ : ℝ) (L : ℕ) : ℕ := 2 * ⌊(4 - δ) * (L : ℝ) ^ 3 / 2⌋₊

/-- **Pair order at the doping `δ`**, for every `0 < δ < 1`. -/
theorem pairOrder_at.{u} {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : ∃ κ : ℝ, 0 < κ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∀ J U K t : ℝ, 0 < t → 6 * t < J → 6 * t < U → 0 ≤ K →
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (c : Orb L × Bool → H →L[ℂ] H) (vac : H), Electrons c vac →
      ∀ Ψ : H, IsGround c (ham c J U K t) (electronsAt δ L) Ψ → ∀ (v : Site L) (j : Fin 3) (v' : Site L) (j' : Fin 3),
        Disjoint ({v, v + step j} : Finset (Site L)) {v', v' + step j'} →
        κ ≤ (⟪Ψ, star (pairOut c v j) (pairOut c v' j' Ψ)⟫_ℂ).re := by
  set δ₁ := min δ ((1 - δ) / 2) with hδ₁
  have d0 : 0 < δ₁ := lt_min h0 (by linarith)
  obtain ⟨κ, κ0, L₀, h⟩ := pairOrder.{u} δ₁ d0
  refine ⟨κ, κ0, max L₀ ⌈4 / (1 - δ)⌉₊, ?_⟩
  intro L _ hL J U K t ht hJ hU hK H _ _ _ c vac he Ψ hΨ
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hV : (L : ℝ) ≤ (L : ℝ) ^ 3 := le_self_pow₀ hL1 (by norm_num)
  have hV0 : (0 : ℝ) < (L : ℝ) ^ 3 := by linarith
  have big : 4 ≤ (1 - δ) * (L : ℝ) ^ 3 := by
    have h3 : 4 / (1 - δ) ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL)
    rw [div_le_iff₀ (by linarith)] at h3; nlinarith
  have x0 : 0 ≤ (4 - δ) * (L : ℝ) ^ 3 / 2 := by have : 0 ≤ 4 - δ := by linarith
                                                positivity
  have f1 := Nat.floor_le x0
  have f2 := Nat.lt_floor_add_one ((4 - δ) * (L : ℝ) ^ 3 / 2)
  have m1 : δ₁ ≤ δ := min_le_left _ _
  have m2 : δ₁ ≤ (1 - δ) / 2 := min_le_right _ _
  refine h L ((le_max_left _ _).trans hL) J U K t ht hJ hU hK H c vac he (electronsAt δ L) ⟨_, two_mul _⟩ ?_ ?_ Ψ hΨ
  · rw [doping, le_div_iff₀ hV0, electronsAt]; push_cast
    nlinarith [mul_le_mul_of_nonneg_right m1 hV0.le]
  · rw [doping, div_le_iff₀ hV0, electronsAt]; push_cast
    nlinarith [mul_le_mul_of_nonneg_right m2 hV0.le]

end Doped
